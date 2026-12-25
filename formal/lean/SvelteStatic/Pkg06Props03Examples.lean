/-
  Annex D.5 (SvelteStatic), package 06-props-03: programs that satisfy the hypotheses of the theorems
  of the package, with the result of `check` (sec-props-rune-early-errors, sec-props-id-early-errors,
  sec-props-rune-warnings, sec-inspect-rune). The spans are positions in the source text of the
  comments; only that they are different matters.
-/
import SvelteStatic.Pkg06Props03Refs
import SvelteStatic.Pkg05DerivedEffects01Examples
import SvelteStatic.Pkg06Props01Examples

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding isFunc

section Examples

/-- The options of a component that is a custom element, or not, without a `customElement`
    attribute. (props.warn.custom-element) -/
def exOpts (ce : Bool) : XCtx := Pkg06Props01.xctx (Pkg06Props01.Examples.input ce true) Pkg06Props01.Examples.comp

/-- `check` accepts an input with a result that both can be evaluated. -/
theorem check_eq {y : XCtx} {keys : List KeyEntry} {p : Prog} {ds : List UDiag}
    (h : okInput keys p = true) (h' : diags y keys p = ds) : check y keys p = .ok ds := by
  simp only [check, h, ite_true, h']

/-- What a reference denotes, evaluated. (sec-resolvebinding) -/
theorem denotes_of {p : Prog} {s b : Span} (hw : p.ok = true)
    (h : (p.lookup s).any (fun d => decide (d.sp = b)) = true) : Denotes p s b := by
  obtain ⟨r, hr, hs, d, hd, h⟩ := (lookup_iff hw).mp h
  exact ⟨r, hr, hs, d, hd, by simpa using h⟩

/-- A statement of the instance script. -/
def exFrag (e : Es) : Frag := ⟨e, .stmt, .instanceScript, ctxOf instanceTop [instanceScope, moduleScope]⟩
/-- The program of an instance script. -/
def exScript (es : List Es) : Prog := { frags := es.map exFrag }
/-- A call `n(...args)` whose callee starts at `a`. -/
def exCall (n : String) (args : List Es) (a b : Nat) : Es :=
  .call (exI n a (a + n.length)) args false ⟨a, b⟩
/-- `let t = i;` -/
def exLet (t : Es) (i : Es) (a b : Nat) : Es := .varDecl .let_ [.declarator t [i] ⟨a + 4, b - 1⟩] ⟨a, b⟩

/-- `let { $$a: c, [1]: d, e: [f], 2: g, ...r } = $props(); r.$$x;` -/
def exPattern : Es := .objectPat [
  .property [] (exI "c" 11 12) ⟨6, 12⟩, .property [.lit (.number "1") ⟨15, 16⟩] (exI "d" 19 20) ⟨14, 20⟩,
  .property [] (.arrayPat [exI "f" 26 27] ⟨25, 28⟩) ⟨22, 28⟩, .property [] (exI "g" 33 34) ⟨30, 34⟩,
  .rest (exI "r" 39 40) ⟨36, 40⟩] ⟨4, 42⟩
/-- The keys of the pattern. (sec-propnameof) -/
def exKeys : List KeyEntry :=
  [⟨⟨6, 12⟩, .string "$$a"⟩, ⟨⟨22, 28⟩, .name "e"⟩, ⟨⟨30, 34⟩, .number "2"⟩]
/-- The program of the example. -/
def exErrors : Prog := exScript [exLet exPattern (exCall "$props" [] 45 53) 0 54,
  exStmt (.member (exI "r" 55 56) [] (.name "$$x") ⟨55, 60⟩) 55 61]

/-- The diagnostics of the example. -/
def exErrorsDiags : List UDiag := [
    ⟨.base .props_illegal_name, ⟨6, 12⟩⟩, ⟨.base .props_invalid_pattern, ⟨14, 20⟩⟩,
    ⟨.base .props_invalid_pattern, ⟨22, 28⟩⟩, ⟨.base .props_illegal_name, ⟨55, 60⟩⟩,
    ⟨.es .state_referenced_locally, ⟨55, 56⟩⟩]
theorem ex_errors : check (exOpts false) exKeys exErrors = .ok exErrorsDiags := 
  check_eq (by decide +kernel) (by decide +kernel)

/-- In a custom element, the rest property gives a warning (props.warn.custom-element). -/
theorem ex_custom_element : check (exOpts true) exKeys exErrors = .ok [
    ⟨.base .props_illegal_name, ⟨6, 12⟩⟩, ⟨.base .props_invalid_pattern, ⟨14, 20⟩⟩,
    ⟨.base .props_invalid_pattern, ⟨22, 28⟩⟩, ⟨.base .props_illegal_name, ⟨55, 60⟩⟩,
    ⟨.ext .custom_element_props_identifier, ⟨4, 42⟩⟩,
    ⟨.es .state_referenced_locally, ⟨55, 56⟩⟩] := 
  check_eq (by decide +kernel) (by decide +kernel)

theorem ex_propsInit {p : Prog} {a b : Nat} (h : p.runeAt ⟨a, a + "$props".length⟩ = true) :
    IsRuneInit p "$props" [exCall "$props" [] a b] := ⟨_, _, _, _, rfl, h⟩

/-- The hypothesis `PropsDecl` (sec-props-rune-syntax). -/
theorem ex_decl : PropsDecl exErrors (exFrag (exLet exPattern (exCall "$props" [] 45 53) 0 54)) .let_
    exPattern [] :=
  ⟨_, ⟨rfl, _, _, _, ⟨.head _, .refl _ _⟩, .head _⟩, ex_propsInit (by decide +kernel)⟩

example : ⟨.base .props_invalid_pattern, ⟨14, 20⟩⟩ ∈ exErrorsDiags :=
  computed_key ex_errors ex_decl (.tail _ (.head _)) (by simp)
example : ⟨.base .props_invalid_pattern, ⟨22, 28⟩⟩ ∈ exErrorsDiags :=
  nested_pattern ex_errors ex_decl (.tail _ (.tail _ (.head _)))
    (by rintro ⟨n, b, h | ⟨d, sp, h⟩⟩ <;> cases h)
example : ∃ key, keyAt exKeys ⟨30, 34⟩ = some key :=
  key_exists ex_errors ex_decl (.tail _ (.tail _ (.tail _ (.head _))))
example : ¬∃ r, (propNameOf (.number "2")).toList = '$' :: '$' :: r :=
  number_key_legal (s := ⟨30, 34⟩) ex_errors rfl

/-- `r` in `r.$$x` denotes the rest binding (props.early.illegal-member). -/
example : ObjectBinding exErrors ⟨39, 40⟩ ∧ Denotes exErrors ⟨55, 56⟩ ⟨39, 40⟩ :=
  ⟨⟨_, _, _, _, ex_decl, .inl ⟨_, _, "r", ⟨36, 40⟩, rfl, by simp [exI]⟩⟩,
    denotes_of (by decide +kernel) (by decide +kernel)⟩

/-- `let [a] = $props();` (props.early.identifier). -/
def exArray : Prog := exScript [exLet (.arrayPat [exI "a" 5 6] ⟨4, 7⟩) (exCall "$props" [] 10 18) 0 19]
theorem ex_array : check (exOpts false) [] exArray =
    .ok [⟨.base .props_invalid_identifier, ⟨4, 7⟩⟩] := 
  check_eq (by decide +kernel) (by decide +kernel)

/-- `k id = $props.id(); [...id] = 1;` (props.id.early.constant). -/
def exId (k : VarKind) : Prog := exScript [
  .varDecl k [.declarator (exI "id" 4 6)
    [.call (.member (exI "$props" 9 15) [] (.name "id") ⟨9, 18⟩) [] false ⟨9, 20⟩] ⟨4, 20⟩] ⟨0, 21⟩,
  exStmt (.assign "=" (.arrayPat [.rest (exI "id" 26 28) ⟨23, 28⟩] ⟨22, 29⟩) (exOne 32) ⟨22, 33⟩) 22 34]
theorem ex_id_let : check (exOpts false) [] (exId .let_) =
    .ok [⟨.base .constant_assignment, ⟨26, 28⟩⟩] := 
  check_eq (by decide +kernel) (by decide +kernel)
/-- For a constant in a rest element the error is implementation-defined (scope.assign.patterns). -/
theorem ex_id_const : check (exOpts false) [] (exId .const_) = .ok [] := 
  check_eq (by decide +kernel) (by decide +kernel)

/-- The hypotheses of `props_id_constant_iff`. -/
example : (∃ g i anc, DeclaredVar (exId .let_) g "id" ⟨4, 6⟩ .let_ i anc) ∧
    IsPropsIdInit (exId .let_) [.call (.member (exI "$props" 9 15) [] (.name "id") ⟨9, 18⟩) [] false ⟨9, 20⟩] ∧
    Denotes (exId .let_) ⟨26, 28⟩ ⟨4, 6⟩ :=
  ⟨⟨_, _, _, _, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩,
    ⟨_, _, _, _, _, rfl, by decide +kernel⟩,
    denotes_of (by decide +kernel) (by decide +kernel)⟩

/-- `let { v, w = $bindable(v) } = $props();` -/
def exProps : Es := .objectPat [.property [] (exI "v" 6 7) ⟨6, 7⟩,
  .property [] (.defaultVal (exI "w" 9 10) (exCall "$bindable" [exI "v" 23 24] 13 25) ⟨9, 25⟩) ⟨9, 25⟩]
  ⟨4, 27⟩
/-- `$inspect(v).with(v)`, with the reads of `v` at 50 and 58. -/
def exWith : Es := withForm ⟨41, 49⟩ [exI "v" 50 51] [exI "v" 58 59] false false ⟨41, 52⟩ ⟨41, 57⟩ ⟨41, 60⟩
/-- `let { v, w = $bindable(v) } = $props(); $inspect(v).with(v); f(v, w); let s = $state(1); s = 1;
    $inspect(s); f(s);` -/
def exReads : Prog := exScript [exLet exProps (exCall "$props" [] 30 38) 0 39,
  exStmt exWith 41 61, exStmt (exCall "f" [exI "v" 64 65, exI "w" 67 68] 62 69) 62 70,
  exLet (exI "s" 75 76) (exCall "$state" [exOne 86] 79 88) 71 89,
  exStmt (.assign "=" (exI "s" 90 91) (exOne 94) ⟨90, 95⟩) 90 96,
  exStmt (exCall "$inspect" [exI "s" 106 107] 97 108) 97 109,
  exStmt (exCall "f" [exI "s" 112 113] 110 114) 110 115]
/-- The keys of the pattern. -/
def exReadKeys : List KeyEntry := [⟨⟨6, 7⟩, .name "v"⟩, ⟨⟨9, 25⟩, .name "w"⟩]

/-- The diagnostics of the example. -/
def exReadsDiags : List UDiag := [
    ⟨.es .state_referenced_locally, ⟨58, 59⟩⟩, ⟨.es .state_referenced_locally, ⟨64, 65⟩⟩,
    ⟨.es .state_referenced_locally, ⟨112, 113⟩⟩]
/-- The reads of `v` in the callback of `.with` and in `f(v, w)`, and the read of `s` in `f(s)`, warn;
    the reads in the arguments of `$inspect`, in the fallback, and of the bindable prop do not
    (props.warn.referenced-locally, props.warn.referenced-locally-inspect,
    inspect.no-referenced-locally). -/
theorem ex_reads : check (exOpts false) exReadKeys exReads = .ok exReadsDiags := 
  check_eq (by decide +kernel) (by decide +kernel)

theorem ex_reads_decl : PropsDecl exReads (exFrag (exLet exProps (exCall "$props" [] 30 38) 0 39)) .let_
    exProps [] :=
  ⟨_, ⟨rfl, _, _, _, ⟨.head _, .refl _ _⟩, .head _⟩, ex_propsInit (by decide +kernel)⟩

/-- `v` is a prop and `w` is a bindable prop (sec-bindable-rune). -/
theorem ex_binds : BindsAs exReads exProps ⟨6, 7⟩ .prop ∧ BindsAs exReads exProps ⟨9, 10⟩ .bindable :=
  ⟨⟨_, _, _, _, _, "v", rfl, .head _, .inl rfl⟩,
    ⟨_, _, _, _, _, "w", rfl, .tail _ (.head _), _, _, rfl, _, _, _, _, rfl, by decide +kernel⟩⟩

/-- The hypotheses of `with_callback_warns` hold for the callback of `$inspect(v).with(v)`. -/
example : ⟨.es .state_referenced_locally, ⟨58, 59⟩⟩ ∈ exReadsDiags :=
  with_callback_warns (n := "v") ex_reads (.tail _ (.head _)) (f := exFrag (exStmt exWith 41 61)) rfl
    (.head _) ex_reads_decl ex_binds.1 (by decide)
    (denotes_of (by decide +kernel) (by decide +kernel)) (by simp) rfl

/-- The hypotheses of `inspect_with_argument` hold for the argument of the same call. -/
example : ⟨.es .state_referenced_locally, ⟨50, 51⟩⟩ ∉ exReadsDiags :=
  inspect_with_argument (n := "v") (f := exFrag (exStmt exWith 41 61)) ex_reads
    ⟨.tail _ (.head _), .kid (.head _) (.refl _ _)⟩ (by decide +kernel) (.head _) (.refl _)

/-- The hypotheses of `props_referenced_locally_iff` hold for `w` in `f(v, w)`: a bindable prop does
    not cause the warning. -/
example : ⟨.es .state_referenced_locally, ⟨67, 68⟩⟩ ∉ exReadsDiags := fun h =>
  ((props_referenced_locally_iff (n := "w") (f := exFrag (exStmt (exCall "f" [exI "v" 64 65, exI "w" 67 68] 62 69) 62 70))
    (anc := [exCall "f" [exI "v" 64 65, exI "w" 67 68] 62 69, _]) ex_reads
    ⟨.tail _ (.tail _ (.head _)), .kid (.head _) (.kid (.tail _ (.tail _ (.head _))) (.refl _ _))⟩ trivial
    (by simp [BindPos, exCall]) ex_reads_decl ex_binds.2
    (denotes_of (by decide +kernel) (by decide +kernel))).mp h).1 rfl

/-- The hypotheses of `state_referenced_locally_iff`: `s` is a reassigned state variable. -/
example : (∃ g, ScriptDecl exReads g .let_ (exI "s" 75 76) [exCall "$state" [exOne 86] 79 88] []) ∧
    IsRuneInit exReads "$state" [exCall "$state" [exOne 86] 79 88] ∧ Reassigned exReads ⟨75, 76⟩ :=
  ⟨⟨_, rfl, _, _, _, ⟨.tail _ (.tail _ (.tail _ (.head _))), .refl _ _⟩, .head _⟩,
    ⟨_, _, _, _, rfl, by decide +kernel⟩,
    (isReassigned_iff (by decide +kernel)).mp (by decide +kernel)⟩

/-- The hypotheses of `denotes_sole` hold for `v` in `f(v, w)`: the name is declared once, so the
    identifier denotes the prop without a look at what `lookup` computes. (sec-resolvebinding) -/
example : Denotes exReads ⟨64, 65⟩ ⟨6, 7⟩ :=
  denotes_sole (n := "v") (f := exFrag (exStmt (exCall "f" [exI "v" 64 65, exI "w" 67 68] 62 69) 62 70))
    (g := exFrag (exLet exProps (exCall "$props" [] 30 38) 0 39))
    (anc := [exCall "f" [exI "v" 64 65, exI "w" 67 68] 62 69, _]) (by decide +kernel)
    ⟨.tail _ (.tail _ (.head _)), .kid (.head _) (.kid (.tail _ (.head _)) (.refl _ _))⟩ trivial
    (by simp [BindPos, exCall]) (.head _) (.head _) rfl rfl rfl (.head _) (.head _)
    (by decide +kernel)

/-- `let v = $props(); export { v };` (props.warn.referenced-locally): the specifier is not a read. -/
def exExport : Prog := exScript [exLet (exI "v" 4 5) (exCall "$props" [] 8 16) 0 17,
  .exportNamed [exI "v" 27 28] ⟨18, 31⟩]
theorem ex_export : check (exOpts false) [] exExport = .ok [] :=
  check_eq (by decide +kernel) (by decide +kernel)
example : ⟨.es .state_referenced_locally, ⟨27, 28⟩⟩ ∉ ([] : List UDiag) :=
  export_specifier_silent (n := "v") (f := exFrag (.exportNamed [exI "v" 27 28] ⟨18, 31⟩)) ex_export
    (.tail _ (.head _)) rfl rfl (.head _)

end Examples

end SvelteStatic.Pkg06Props03
