/-
  Annex D.5 (SvelteStatic), package 06-props-02: the hypotheses of the theorems of the package can be
  satisfied together. `comp` is a component whose instance script is `stmts`; the examples apply the
  theorems to its calls, and `#guard` shows the whole result of the check. The spans are chosen freely.
-/
import SvelteStatic.Pkg06Props02Command
import SvelteStatic.Pkg06Props01Examples

namespace SvelteStatic.Pkg06Props02.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg06Props01
open SvelteStatic.Pkg06Props01.Examples (direct viaMember compOf inputOf opts CalledRef)

/-- An argument that is a `SpreadElement`: `...[]`. -/
def spreadArg (a : Nat) : Es := .rest (.node "ArrayExpression" [] ⟨a + 3, a + 5⟩) ⟨a, a + 5⟩

/-- An argument that is not. -/
def one (a : Nat) : Es := .lit (.number "1") ⟨a, a + 1⟩

/-- `n = init` as a `const` declaration. -/
def const_ (n : String) (a : Nat) (init : Es) : Es :=
  .varDecl .const_ [.declarator (.ident n ⟨a, a + 1⟩) [init] ⟨a, a + 90⟩] ⟨a, a + 95⟩

/-- `$n(args)` with the name at `a`. -/
def call (n : String) (a : Nat) (args : List Es) : Es :=
  .call (.ident n ⟨a, a + 8⟩) args false ⟨a, a + 80⟩

/-- `$n.p(args)` with the name at `a`. -/
def callMember (n p : String) (a : Nat) (args : List Es) : Es :=
  .call (.member (.ident n ⟨a, a + 8⟩) [] (.name p) ⟨a, a + 15⟩) args false ⟨a, a + 80⟩

/-- `$inspect(as).with(args)` with the name at `a`. -/
def callWith (a : Nat) (as args : List Es) : Es :=
  .call (.member (call "$inspect" a as) [] (.name "with") ⟨a, a + 85⟩) args false ⟨a, a + 90⟩

/-- An expression statement. -/
def stmt (a : Nat) (e : Es) : Es := .node "ExpressionStatement" [e] ⟨a, a + 95⟩

/-- `const p = $props(); const q = $props(); const r = $props(...[]); const i = $props.id(1);
    $bindable(1, 1); $host(1); $inspect().with(1, 1); $inspect(...[]).with(...[]);
    $inspect.trace(...[], 1); $inspect(1);` -/
def stmts : List (Es × List CalledRef) :=
  [(const_ "p" 0 (call "$props" 10 []), [direct "$props" ⟨10, 18⟩]),
   (const_ "q" 100 (call "$props" 110 []), [direct "$props" ⟨110, 118⟩]),
   (const_ "r" 200 (call "$props" 210 [spreadArg 220]), [direct "$props" ⟨210, 218⟩]),
   (const_ "i" 300 (callMember "$props" "id" 310 [one 330]), [viaMember "$props" "id" ⟨310, 318⟩]),
   (stmt 400 (call "$bindable" 400 [one 410, one 412]), [direct "$bindable" ⟨400, 408⟩]),
   (stmt 500 (call "$host" 500 [one 510]), [direct "$host" ⟨500, 508⟩]),
   (stmt 600 (callWith 600 [] [one 690, one 692]), [direct "$inspect" ⟨600, 608⟩]),
   (stmt 700 (callWith 700 [spreadArg 710] [spreadArg 788]), [direct "$inspect" ⟨700, 708⟩]),
   (stmt 800 (callMember "$inspect" "trace" 800 [spreadArg 820, one 830]),
      [viaMember "$inspect" "trace" ⟨800, 808⟩]),
   (stmt 900 (call "$inspect" 900 [one 910]), [direct "$inspect" ⟨900, 908⟩])]

/-- The component. -/
def comp : Component := compOf stmts

/-- Its input, in runes mode, not a custom element. -/
def input : UInput := inputOf stmts (opts false false) []

/-- The instance script. -/
def script : PlacedGroup := ⟨stmts.map (·.1), ⟨0, 1000⟩, .instanceScript⟩

theorem wf : TreesWF (toGroups input.groups) := by decide +kernel
theorem mem : script ∈ input.groups := List.mem_singleton_self _

/-- The result of the check that the executable runs. -/
def codes (u : UInput) (c : Component) : List (String × Nat) :=
  (checkCalls u c).filterMap (fun d =>
    if d.code.severity == .error then some (UCode.name d.code, d.span.start) else none)

#guard codes input comp = [("bindable_invalid_location", 400),
  ("rune_invalid_spread", 210), ("rune_invalid_arguments", 310), ("rune_invalid_arguments_length", 400),
  ("rune_invalid_arguments", 500), ("rune_invalid_arguments_length", 600),
  ("rune_invalid_arguments_length", 600), ("rune_invalid_spread", 700), ("rune_invalid_spread", 800),
  ("props_duplicate", 110)]

/-! ## The calls (`Call06`) and what the theorems give for them -/

theorem props1 : ∃ p, Call06 (compEnv input comp) script .props ⟨10, 18⟩ [] p :=
  ⟨_, _, _, _, .kid (i := 1) (.kid (i := 0) (.root (.head _)) rfl) rfl, _, .base (.props _),
    by decide +kernel⟩
theorem props2 : ∃ p, Call06 (compEnv input comp) script .props ⟨110, 118⟩ [] p :=
  ⟨_, _, _, _, .kid (i := 1) (.kid (i := 0) (.root (.tail _ (.head _))) rfl) rfl, _, .base (.props _),
    by decide +kernel⟩
theorem props3 : ∃ p, Call06 (compEnv input comp) script .props ⟨210, 218⟩ [spreadArg 220] p :=
  ⟨_, _, _, _, .kid (i := 1) (.kid (i := 0) (.root (.tail _ (.tail _ (.head _)))) rfl) rfl, _,
    .base (.props _), by decide +kernel⟩
theorem id1 : ∃ p, Call06 (compEnv input comp) script .propsId ⟨310, 318⟩ [one 330] p :=
  ⟨_, _, _, _, .kid (i := 1) (.kid (i := 0) (.root (.tail _ (.tail _ (.tail _ (.head _))))) rfl) rfl, _,
    .base (.propsId _ _), by decide +kernel⟩
theorem bindable1 : ∃ p, Call06 (compEnv input comp) script .bindable ⟨400, 408⟩ [one 410, one 412] p :=
  ⟨_, _, _, _, .kid (i := 0) (.root (List.mem_of_getElem? (i := 4) rfl)) rfl, _, .base (.bindable _),
    by decide +kernel⟩
theorem host1 : ∃ p, Call06 (compEnv input comp) script .host ⟨500, 508⟩ [one 510] p :=
  ⟨_, _, _, _, .kid (i := 0) (.root (List.mem_of_getElem? (i := 5) rfl)) rfl, _, .base (.host _),
    by decide +kernel⟩
theorem trace1 : ∃ p, Call06 (compEnv input comp) script .inspectTrace ⟨800, 808⟩
    [spreadArg 820, one 830] p :=
  ⟨_, _, _, _, .kid (i := 0) (.root (List.mem_of_getElem? (i := 8) rfl)) rfl, _,
    .base (.inspectTrace _ _), by decide +kernel⟩
theorem inspect1 : ∃ p, Call06 (compEnv input comp) script .inspect ⟨900, 908⟩ [one 910] p ∧
    ∀ as, ¬WithCall p as :=
  ⟨_, ⟨_, _, _, .kid (i := 0) (.root (List.mem_of_getElem? (i := 9) rfl)) rfl, _, .inspect _,
    by decide +kernel⟩, by rintro as ⟨_, _, _, _, _, h⟩; simp [stmt] at h⟩

theorem spread_has (a : Nat) (l : List Es) : HasSpread (spreadArg a :: l) := ⟨_, _, .head _⟩

/-- props.early.duplicate: the second call is reported. -/
example : ∃ s, UDiag.ofBase (diag .props_duplicate s) ∈ checkCalls input comp := by
  obtain ⟨_, h1⟩ := props1
  obtain ⟨_, h2⟩ := props2
  obtain ⟨s, args, he, h, -⟩ := duplicate_reported wf mem mem (.inl rfl) h1 h2 (by decide)
  refine ⟨s, h ?_⟩
  rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rintro ⟨_, _, h⟩ <;> cases h

/-- props.early.spread and props.early.spread-precedence: the third call has a spread argument, and
    `props_duplicate` is not reported for it. -/
example : UDiag.ofBase (diag .rune_invalid_spread ⟨210, 218⟩) ∈ checkCalls input comp ∧
    UDiag.ofBase (diag .props_duplicate ⟨210, 218⟩) ∉ checkCalls input comp := by
  obtain ⟨_, h⟩ := props3
  exact ⟨(props_spread wf mem h).mpr (spread_has _ _), fun hm => absurd
    ((spread_precedence wf mem (.inl rfl) h (spread_has _ _) rfl).mp hm) (by decide)⟩

/-- props.early.arguments: a call without arguments is not reported. -/
example : UDiag.ofBase (diag .rune_invalid_arguments ⟨10, 18⟩) ∉ checkCalls input comp := by
  obtain ⟨_, h⟩ := props1
  rw [props_arguments wf mem h]
  exact fun hn => hn.1 rfl

/-- props.id.early.arguments; and props.id.early.duplicate: the only call of `$props.id()` is no
    duplicate, although three calls of `$props()` are before it. -/
example : UDiag.ofBase (diag .rune_invalid_arguments ⟨310, 318⟩) ∈ checkCalls input comp ∧
    ¬∃ s₀, Before (compEnv input comp) input.groups .propsId s₀ ⟨310, 318⟩ [one 330] := by
  obtain ⟨_, h⟩ := id1
  refine ⟨(propsId_arguments wf mem h).1.mpr ⟨by simp, ?_⟩, ?_⟩
  · rintro ⟨_, _, hm⟩; simp [one] at hm
  · rintro ⟨s₀, a₀, hb⟩
    have hl : (callsOf (compEnv input comp) input.groups .propsId).length = 1 := by decide +kernel
    have := hb.length_le
    rw [hl] at this
    simp at this

/-- bindable.early.arguments. -/
example : UDiag.ofBase (diag .rune_invalid_arguments_length ⟨400, 408⟩) ∈ checkCalls input comp := by
  obtain ⟨_, h⟩ := bindable1
  refine (bindable_arguments wf mem h).1.mpr ⟨by decide, ?_⟩
  rintro ⟨_, _, hm⟩; simp [one] at hm

/-- host.early.arguments: the component is not a custom element, but the argument is reported and the
    placement is not. -/
example : UDiag.ofBase (diag .rune_invalid_arguments ⟨500, 508⟩) ∈ checkCalls input comp ∧
    UDiag.ofBase (diag .host_invalid_placement ⟨500, 508⟩) ∉ checkCalls input comp := by
  obtain ⟨_, h⟩ := host1
  have := host_arguments wf mem h
  refine ⟨this.1.mpr ⟨by simp, ?_⟩, this.2.2 (by simp)⟩
  rintro ⟨_, _, hm⟩; simp [one] at hm

/-- inspect.with.early.arguments and inspect.early.arguments: `$inspect(...[]).with(...[])` has
    `rune_invalid_spread` for the argument of `with` and no wrong number of arguments. -/
example : UDiag.ofBase (diag .rune_invalid_spread ⟨700, 708⟩) ∈ checkCalls input comp ∧
    UDiag.ofBase (diag .rune_invalid_arguments_length ⟨700, 708⟩) ∉ checkCalls input comp := by
  have := inspectWith_arguments (u := input) (c := comp) wf mem (as := [spreadArg 710])
    (args := [spreadArg 788]) (s := ⟨700, 708⟩)
    (.kid (i := 0) (.root (List.mem_of_getElem? (i := 7) rfl)) rfl) (by decide +kernel)
  exact ⟨this.2.mpr (spread_has _ _), fun h => by simpa using this.1.mp h⟩

/-- inspect.early.arguments: `$inspect(1)` as a statement has no code. -/
example : UDiag.ofBase (diag .rune_invalid_arguments_length ⟨900, 908⟩) ∉ checkCalls input comp ∧
    UDiag.ofBase (diag .rune_invalid_spread ⟨900, 908⟩) ∉ checkCalls input comp := by
  obtain ⟨_, h, hw⟩ := inspect1
  have := inspect_arguments wf mem h
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases this.1.mp hm with h | ⟨as, h, -⟩
    · simp at h
    · exact hw _ h
  · obtain ⟨as, h, -⟩ := this.2.1.mp hm
    exact hw _ h

/-- inspect.trace.early.arguments and props.early.spread-precedence: the call is not in the allowed
    position, but only the spread is reported. -/
example : UDiag.ofBase (diag .rune_invalid_spread ⟨800, 808⟩) ∈ checkCalls input comp ∧
    UDiag.ofBase (diag .inspect_trace_invalid_placement ⟨800, 808⟩) ∉ checkCalls input comp := by
  obtain ⟨_, h⟩ := trace1
  exact ⟨(trace_arguments wf mem h).2.mpr (spread_has _ _), fun hm => absurd
    ((spread_precedence wf mem (by simp [SpreadFirst]) h (spread_has _ _) rfl).mp hm)
      (by decide)⟩

/-! ## One call of each rune (props.early.duplicate) -/

/-- `const p = $props(); const i = $props.id();` -/
def pair : List (Es × List CalledRef) :=
  [(const_ "p" 0 (call "$props" 10 []), [direct "$props" ⟨10, 18⟩]),
   (const_ "i" 300 (callMember "$props" "id" 310 []), [viaMember "$props" "id" ⟨310, 318⟩])]

/-- Its input. -/
def pairInput : UInput := inputOf pair (opts false false) []

#guard codes pairInput (compOf pair) = []

/-- Two calls of a rune give two entries in the list of its calls. -/
theorem moreThanOne_length {u : UInput} {c : Component} {r : Rune} (h : MoreThanOne u c r) :
    2 ≤ (callsOf (compEnv u c) u.groups r).length := by
  obtain ⟨g₁, h₁, g₂, h₂, s₁, s₂, a₁, a₂, p₁, p₂, c₁, c₂, hne⟩ := h
  rcases pair_sublist (fun h => hne (congrArg Prod.fst h))
    ((mem_callsOf _ _ _ _ _).mpr ⟨g₁, h₁, p₁, c₁⟩) ((mem_callsOf _ _ _ _ _).mpr ⟨g₂, h₂, p₂, c₂⟩) with h | h <;>
    exact h.length_le

/-- `no_duplicate` applies: one `$props()` and one `$props.id()`. -/
example (s : Span) : UDiag.ofBase (diag .props_duplicate s) ∉ checkCalls pairInput (compOf pair) := by
  have l1 : (callsOf (compEnv pairInput (compOf pair)) pairInput.groups .props).length = 1 := by
    decide +kernel
  have l2 : (callsOf (compEnv pairInput (compOf pair)) pairInput.groups .propsId).length = 1 := by
    decide +kernel
  exact no_duplicate (by decide +kernel) (fun h => by have := moreThanOne_length h; omega)
    (fun h => by have := moreThanOne_length h; omega) s

/-- The hypothesis of `duplicate_component` holds for the two declarations. -/
example : ∀ g ∈ pairInput.groups, ∀ r s args path, r = .props ∨ r = .propsId →
    Call06 (compEnv pairInput (compOf pair)) g r s args path → ¬HasSpread args := by
  intro g hg r s args path hr h
  have hm := (mem_callsOf _ _ _ _ _).mpr ⟨g, hg, path, h⟩
  have hall : ∀ r, r = Rune.props ∨ r = Rune.propsId →
      (callsOf (compEnv pairInput (compOf pair)) pairInput.groups r).all
        (fun c => !c.2.any isSpreadArg) = true := by
    rintro r (rfl | rfl) <;> decide +kernel
  have := List.all_eq_true.mp (hall r hr) _ hm
  rw [← not_spread_iff]
  simpa using this

/-! ## A Svelte module -/

/-- `$props(...[]); $host(1); $inspect();` as a Svelte module. -/
def modInput : ModuleInput :=
  { roots := [stmt 0 (call "$props" 0 [spreadArg 10]), stmt 100 (call "$host" 100 [one 110]),
      stmt 200 (call "$inspect" 200 [])]
    span := ⟨0, 1000⟩, exports := [] }

#guard (checkModuleCalls modInput {} (.object []) []).map
  (fun d => (UCode.name d.code, d.span.start)) =
    [("rune_invalid_spread", 0), ("rune_invalid_arguments", 100), ("rune_invalid_arguments_length", 200)]

/-- props.early.spread-precedence in a module: no placement code. -/
example : UDiag.ofBase (diag .props_invalid_placement ⟨0, 8⟩) ∉
    checkModuleCalls modInput {} (.object [⟨"dev", .bool false⟩]) [] := by
  obtain ⟨_, hv⟩ := SvelteStatic.Pkg06Props01.Examples.mod_options false
  have h : ∃ p, Call06 (Pkg06Props01.moduleEnv modInput.roots {}) (moduleGroup modInput) .props ⟨0, 8⟩
      [spreadArg 10] p :=
    ⟨_, _, _, _, .kid (i := 0) (.root (.head _)) rfl, _, .base (.props _), by decide +kernel⟩
  obtain ⟨_, h⟩ := h
  exact fun hm => absurd ((spread_precedence_module hv (by decide +kernel) (.inl rfl) h (spread_has _ _)
    rfl).mp hm) (by decide)

/-- inspect.early.arguments in a module, on the trees alone: `$inspect()` is a rune call because no scope
    declares its name (`moduleCall06_iff`), and it is reported. -/
example : UDiag.ofBase (diag .rune_invalid_arguments_length ⟨200, 208⟩) ∈
    checkModuleCalls modInput {} (.object [⟨"dev", .bool false⟩]) [] := by
  obtain ⟨_, hv⟩ := SvelteStatic.Pkg06Props01.Examples.mod_options false
  have hat : ∃ p, At modInput.roots (call "$inspect" 200 []) p ∧ chainOf p = [] :=
    ⟨_, .kid (i := 0) (.root (.tail _ (.tail _ (.head _)))) rfl, rfl⟩
  obtain ⟨p, hat, hp⟩ := hat
  have h := (moduleCall06_iff (side := {}) (by decide +kernel)
    ((shaped_iff _).mp (by decide +kernel)) hat (.inspect _)).mpr (by rw [hp]; decide +kernel)
  exact (inspect_arguments_module hv (by decide +kernel) h).1.mpr (.inl rfl)

/-- `function f($inspect) { $inspect(); }` as a Svelte module. -/
def shadowInput : ModuleInput :=
  { roots := [.func .declaration [⟨"f", ⟨9, 10⟩⟩] [.ident "$inspect" ⟨11, 19⟩]
      [stmt 200 (call "$inspect" 200 [])] false ⟨0, 300⟩]
    span := ⟨0, 1000⟩, exports := [] }

#guard (checkModuleCalls shadowInput {} (.object []) []).all
  (fun d => UCode.name d.code != "rune_invalid_arguments_length")

/-- A call of a parameter named `$inspect` is no rune call (state.rune.shadowed). -/
example : ∃ p, At shadowInput.roots (call "$inspect" 200 []) p ∧
    ¬Call06 (Pkg06Props01.moduleEnv shadowInput.roots {}) (moduleGroup shadowInput) .inspect
      ⟨200, 208⟩ [] p := by
  have hat : ∃ p, At shadowInput.roots (call "$inspect" 200 []) p ∧
      resolveIn (Es.decls (analyze shadowInput.roots)) (chainOf p ++ [outerScope]) "$inspect" ≠ none :=
    ⟨_, .kid (i := 0) (.kid (i := 1) (.root (.head _)) rfl) rfl, by decide +kernel⟩
  obtain ⟨p, hat, hn⟩ := hat
  exact ⟨p, hat, fun h => hn ((moduleCall06_iff (by decide +kernel)
    ((shaped_iff _).mp (by decide +kernel)) hat (.inspect _)).mp h)⟩

end SvelteStatic.Pkg06Props02.Examples
