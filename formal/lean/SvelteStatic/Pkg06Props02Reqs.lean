/-
  Annex D.5 (SvelteStatic), package 06-props-02: the requirements on the arguments and the number of
  the calls of the runes of chapter 06, for one given call of a component (`checkCalls`) or of a
  Svelte module (`checkModuleCalls`), the functions that `check-rune-calls` runs.

  Every theorem speaks about a call that occurs in the syntax trees (`Call06`), says exactly when each
  code is reported at its name, and holds for every argument list, every position and every other
  content of the component. The theorems `…_module` are the same statements for a Svelte module.
  `TreesWF` says that the name occurrences of the trees have distinct spans, which every parse of one
  source text has and which the command evaluates on every input.
-/
import SvelteStatic.Pkg06Props02Thm

namespace SvelteStatic.Pkg06Props02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg06Props01
open scoped List

/-- An argument is a `SpreadElement` (`Es.rest` in an argument list). -/
def HasSpread (args : List Es) : Prop := ∃ a sp, Es.rest a sp ∈ args

theorem hasSpread_iff {args : List Es} : args.any isSpreadArg = true ↔ HasSpread args := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> first | exact ⟨_, _, hx⟩ | cases h
  · rintro ⟨a, sp, h⟩; exact ⟨_, h, rfl⟩

theorem not_spread_iff {args : List Es} : args.any isSpreadArg = false ↔ ¬HasSpread args := by
  rw [← hasSpread_iff, Bool.not_eq_true]

/-- The five runes of props.early.spread-precedence. -/
def SpreadFirst (r : Rune) : Prop :=
  r = .props ∨ r = .propsId ∨ r = .bindable ∨ r = .host ∨ r = .inspectTrace

/-- Every code of this file is that of a compile error. -/
theorem code_error {cd : Code} (h : isArgCode cd = true ∨ cd = .props_duplicate) (s : Span) :
    (UDiag.ofBase (diag cd s)).code.severity = .error := by
  rcases h with h | rfl
  · cases cd <;> first | rfl | exact absurd h (by decide)
  · rfl

/-! ## The codes of one argument list -/

theorem spread_mem {r : Rune} {args : List Es} :
    Code.rune_invalid_spread ∈ argCodes r args ↔ r ≠ .inspect ∧ HasSpread args := by
  rw [← hasSpread_iff]
  unfold argCodes
  cases h : args.any isSpreadArg <;> cases r <;> simp (config := { decide := true }) [Ctx.noArguments]

theorem first_spread {r : Rune} (hr : SpreadFirst r) {args : List Es} (h : HasSpread args) :
    argCodes r args = [.rune_invalid_spread] := by
  rw [← hasSpread_iff] at h
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true })
    [argCodes, h, Ctx.spreadPrecedes]

/-- The runes without arguments (props.early.arguments, props.id.early.arguments,
    host.early.arguments). -/
theorem none_mem {r : Rune} (hr : r = .props ∨ r = .propsId ∨ r = .host) {args : List Es} :
    Code.rune_invalid_arguments ∈ argCodes r args ↔ args ≠ [] ∧ ¬HasSpread args := by
  rw [← not_spread_iff]
  unfold argCodes
  cases h : args.any isSpreadArg <;> rcases hr with rfl | rfl | rfl <;>
    simp (config := { decide := true }) [Ctx.noArguments, Ctx.argsAllowed]

/-- The runes with at most one argument (bindable.early.arguments, inspect.trace.early.arguments). -/
theorem atMostOne_mem {r : Rune} (hr : r = .bindable ∨ r = .inspectTrace) {args : List Es} :
    Code.rune_invalid_arguments_length ∈ argCodes r args ↔ 1 < args.length ∧ ¬HasSpread args := by
  rw [← not_spread_iff]
  unfold argCodes
  cases h : args.any isSpreadArg <;> rcases hr with rfl | rfl <;>
    simp (config := { decide := true }) [Ctx.noArguments, Ctx.argsAllowed]

theorem inspect_mem {args : List Es} {cd : Code} :
    cd ∈ argCodes .inspect args ↔ cd = .rune_invalid_arguments_length ∧ args = [] := by
  cases args <;> simp (config := { decide := true })
    [argCodes, Ctx.spreadPrecedes, Ctx.noArguments, Ctx.argsAllowed]

theorem with_mem {args : List Es} :
    Code.rune_invalid_arguments_length ∈ argCodes .inspectWith args ↔ args.length ≠ 1 := by
  unfold argCodes
  cases h : args.any isSpreadArg <;>
    simp (config := { decide := true }) [Ctx.noArguments, Ctx.argsAllowed]

theorem with_no_arguments {args : List Es} :
    Code.rune_invalid_arguments ∉ argCodes .inspectWith args := by
  unfold argCodes
  cases h : args.any isSpreadArg <;> simp (config := { decide := true }) [Ctx.noArguments] <;> split <;> simp

/-! ## The codes at one call -/

/-- The codes that the rules on a rune call can report at it: the argument codes, the placement codes
    of every rune, the keypath codes, and `props_duplicate`. The errors of the declaration around a
    `$props()` call (`props_invalid_identifier`, `props_invalid_pattern`, `props_illegal_name`) are not
    among them. -/
def isCallCode : UCode → Bool
  | .base c => isArgCode c || isPlacementCode c || isForeignCode c || c == .props_duplicate
  | .new .inspect_trace_generator => true
  | _ => false

section
variable {D : List UDiag} {env : PEnv} {gs : List PlacedGroup} {once : List Rune}
  (hD : Checked D env gs once) (hwf : TreesWF (toGroups gs)) {g : PlacedGroup} (hg : g ∈ gs)
  {s : Span} {args : List Es} {path : List PathStep}
include hD hwf hg

/-- **The argument codes at one call** of a rune other than `$inspect` and its `with` are those of its
    own argument list, whatever else the program contains. -/
theorem call_codes {r : Rune} (hr : SpreadFirst r) (h : Call06 env g r s args path) {cd : Code}
    (hc : isArgCode cd = true) : UDiag.ofBase (diag cd s) ∈ D ↔ cd ∈ argCodes r args := by
  rw [hD.arg cd s hc (h.mem_spans hg), mem_argDiags]
  constructor
  · rintro ⟨g', hg', r', args', path', h', hm⟩
    rcases (call06_unique hwf hg hg' h h').2 with ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hm
    · simp [SpreadFirst] at hr
    · simp [SpreadFirst] at hr
  · exact fun hm => ⟨g, hg, r, args, path, h, hm⟩

/-- The argument codes at a call of `$inspect`: those of the call itself and, when it is the object of
    `.with(...)`, those of the call of `with` (its diagnostics are at the same name). -/
theorem inspect_codes (h : Call06 env g .inspect s args path) {cd : Code} (hc : isArgCode cd = true) :
    UDiag.ofBase (diag cd s) ∈ D ↔ (cd = .rune_invalid_arguments_length ∧ args = []) ∨
      ∃ as, WithCall path as ∧ cd ∈ argCodes .inspectWith as := by
  rw [hD.arg cd s hc (h.mem_spans hg), mem_argDiags]
  constructor
  · rintro ⟨g', hg', r', args', path', h', hm⟩
    rcases (call06_unique hwf hg hg' h h').2 with ⟨rfl, rfl, -⟩ | ⟨-, rfl, hw⟩ | ⟨h1, -⟩
    · exact .inl (inspect_mem.mp hm)
    · exact .inr ⟨_, hw, hm⟩
    · cases h1
  · rintro (hm | ⟨as, hw, hm⟩)
    · exact ⟨g, hg, _, args, path, h, inspect_mem.mpr hm⟩
    · obtain ⟨p, hp⟩ := with_of_inner h hw
      exact ⟨g, hg, _, as, p, hp, hm⟩

/-- No placement rule reports a call at `s` unless it is a considered call of one of the five runes. -/
theorem placement_codes {r : Rune} (h : Call06 env g r s args path) {cd : Code}
    (hc : isPlacementCode cd = true) (hn : ¬Considered r args ∨ r = .inspect ∨ r = .inspectWith) :
    UDiag.ofBase (diag cd s) ∉ D := by
  rw [hD.place cd s hc, mem_placeDiags]
  rintro ⟨g', hg', r', args', path', h', hk, -⟩
  have hr' : SpreadFirst r' := by obtain ⟨_, _, _, _, _, h2, _⟩ := h'; exact callee_rune h2
  rcases (call06_unique hwf hg hg' h (of_runeCall h')).2 with ⟨rfl, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · rcases hn with hn | rfl | rfl
    · exact hn hk
    · simp [SpreadFirst] at hr'
    · simp [SpreadFirst] at hr'
  · simp [SpreadFirst] at hr'
  · simp [SpreadFirst] at hr'

/-- props.early.spread and the same clause of the other four runes: `rune_invalid_spread` is reported
    exactly when some argument is a `SpreadElement`, at any index. -/
theorem spread_iff {r : Rune} (hr : SpreadFirst r) (h : Call06 env g r s args path) :
    UDiag.ofBase (diag .rune_invalid_spread s) ∈ D ↔ HasSpread args := by
  rw [call_codes hD hwf hg hr h rfl, spread_mem]
  refine and_iff_right ?_
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp

theorem noArgs_iff {r : Rune} (hr : r = .props ∨ r = .propsId ∨ r = .host)
    (h : Call06 env g r s args path) :
    UDiag.ofBase (diag .rune_invalid_arguments s) ∈ D ↔ args ≠ [] ∧ ¬HasSpread args := by
  rw [call_codes hD hwf hg (by rcases hr with rfl | rfl | rfl <;> simp [SpreadFirst]) h rfl, none_mem hr]

theorem atMostOne_iff {r : Rune} (hr : r = .bindable ∨ r = .inspectTrace)
    (h : Call06 env g r s args path) :
    UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ D ↔ 1 < args.length ∧ ¬HasSpread args := by
  rw [call_codes hD hwf hg (by rcases hr with rfl | rfl <;> simp [SpreadFirst]) h rfl, atMostOne_mem hr]

/-- props.early.spread-precedence, for both checks. -/
theorem spread_only {r : Rune} (hr : SpreadFirst r) (h : Call06 env g r s args path)
    (hs : HasSpread args) {uc : UCode} (hc : isCallCode uc = true) :
    (⟨uc, s⟩ : UDiag) ∈ D ↔ uc = .base .rune_invalid_spread := by
  rcases uc with cd | _ | _ | _ | cd <;> try cases hc
  case new =>
    cases cd <;> try cases hc
    exact ⟨fun h => absurd h (hD.alias s), fun h => by cases h⟩
  rw [UCode.base.injEq]
  show UDiag.ofBase (diag cd s) ∈ D ↔ _
  replace hc : isArgCode cd = true ∨ isPlacementCode cd = true ∨ isForeignCode cd = true ∨
      cd = .props_duplicate := by simpa [isCallCode, or_assoc] using hc
  rcases hc with hc | hc | hc | rfl
  · rw [call_codes hD hwf hg hr h hc, first_spread hr hs, List.mem_singleton]
  · have := placement_codes hD hwf hg h hc (.inl fun hk => not_spread_iff.mp hk.1 hs)
    exact ⟨fun h => absurd h this, by rintro rfl; cases hc⟩
  · exact ⟨fun hm => absurd hm (hD.foreign cd s hc (h.mem_spans hg)), by rintro rfl; cases hc⟩
  · refine ⟨fun hm => ?_, fun h => by cases h⟩
    obtain ⟨r', -, hm⟩ := (hD.dup s).mp hm
    obtain ⟨s₀, args', hb, hn⟩ := (mem_dupDiags _ _ _ _).mp hm
    obtain ⟨g', hg', p', h'⟩ := hb.calls.2
    rcases (call06_unique hwf hg hg' h h').2 with ⟨-, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd hs (not_spread_iff.mp hn)
    · simp [SpreadFirst] at hr
    · simp [SpreadFirst] at hr

/-- host.early.arguments, for both checks. -/
theorem host_all (h : Call06 env g .host s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments s) ∈ D ↔ args ≠ [] ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ D ↔ HasSpread args) ∧
      (args ≠ [] → UDiag.ofBase (diag .host_invalid_placement s) ∉ D) :=
  ⟨noArgs_iff hD hwf hg (by simp) h, spread_iff hD hwf hg (by simp [SpreadFirst]) h,
    fun hn => placement_codes hD hwf hg h rfl (.inl fun hk => hn (hk.2 rfl))⟩

/-- inspect.early.arguments, for both checks. -/
theorem inspect_all (h : Call06 env g .inspect s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ D ↔
        args = [] ∨ ∃ as, WithCall path as ∧ as.length ≠ 1) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ D ↔ ∃ as, WithCall path as ∧ HasSpread as) ∧
      ∀ cd, cd = .rune_invalid_arguments ∨ isPlacementCode cd = true ∨ isForeignCode cd = true →
        UDiag.ofBase (diag cd s) ∉ D := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inspect_codes hD hwf hg h rfl]; simp [with_mem]
  · rw [inspect_codes hD hwf hg h rfl]; simp [spread_mem]
  · rintro cd (rfl | hc | hc)
    · rw [inspect_codes hD hwf hg h rfl]
      rintro (⟨h, -⟩ | ⟨_, -, h⟩)
      · cases h
      · exact with_no_arguments h
    · exact placement_codes hD hwf hg h hc (.inr (.inl rfl))
    · exact hD.foreign cd s hc (h.mem_spans hg)

/-- inspect.with.early.arguments, for both checks. -/
theorem with_all {as : List Es} {o o' : Bool} {csp msp sp : Span}
    (h : At g.roots (.call (.member (.call (.ident "$inspect" s) as o csp) [] (.name "with") msp)
      args o' sp) path) (hr : env.rune "$inspect" s = true) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ D ↔ as = [] ∨ args.length ≠ 1) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ D ↔ HasSpread args) := by
  obtain ⟨p, hi, hw⟩ := inner_of_with h hr
  obtain ⟨h1, h2, -⟩ := inspect_all hD hwf hg hi
  have key : ∀ as', WithCall p as' ↔ as' = args := by
    refine fun as' => ⟨fun h' => ?_, by rintro rfl; exact hw⟩
    obtain ⟨_, _, _, _, _, h1⟩ := hw
    obtain ⟨_, _, _, _, _, h2⟩ := h'
    rw [h1] at h2
    simp_all
  exact ⟨by rw [h1]; simp [key], by rw [h2]; simp [key]⟩

end

/-! ## The requirements, for a component -/

section
variable {u : UInput} {c : Component} (hwf : TreesWF (toGroups u.groups)) {g : PlacedGroup}
  (hg : g ∈ u.groups) {s : Span} {args : List Es} {path : List PathStep}
include hwf hg

/-- **props.early.arguments**: `rune_invalid_arguments` is reported for a `$props()` call exactly when
    it has any argument, unless one is a `SpreadElement` (then `rune_invalid_spread` is, `props_spread`,
    `spread_precedence`). -/
theorem props_arguments (h : Call06 (compEnv u c) g .props s args path) :
    UDiag.ofBase (diag .rune_invalid_arguments s) ∈ checkCalls u c ↔ args ≠ [] ∧ ¬HasSpread args :=
  noArgs_iff (component_checked u c) hwf hg (by simp) h

/-- **props.early.spread**: `rune_invalid_spread` is reported for a `$props()` call exactly when an
    argument, at any index, is a `SpreadElement`. -/
theorem props_spread (h : Call06 (compEnv u c) g .props s args path) :
    UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔ HasSpread args :=
  spread_iff (component_checked u c) hwf hg (by simp [SpreadFirst]) h

/-- **props.id.early.arguments**. -/
theorem propsId_arguments (h : Call06 (compEnv u c) g .propsId s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments s) ∈ checkCalls u c ↔ args ≠ [] ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔ HasSpread args) :=
  ⟨noArgs_iff (component_checked u c) hwf hg (by simp) h,
    spread_iff (component_checked u c) hwf hg (by simp [SpreadFirst]) h⟩

/-- **bindable.early.arguments**: `rune_invalid_arguments_length` exactly for more than one argument
    (none of them a `SpreadElement`), `rune_invalid_spread` exactly with a `SpreadElement`. -/
theorem bindable_arguments (h : Call06 (compEnv u c) g .bindable s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkCalls u c ↔
        1 < args.length ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔ HasSpread args) :=
  ⟨atMostOne_iff (component_checked u c) hwf hg (by simp) h,
    spread_iff (component_checked u c) hwf hg (by simp [SpreadFirst]) h⟩

/-- **host.early.arguments**: `rune_invalid_arguments` exactly with an argument (none a
    `SpreadElement`), `rune_invalid_spread` exactly with a `SpreadElement`; and "this check precedes the
    placement check": with an argument `host_invalid_placement` is not reported, wherever the call is
    and whether or not the component is a custom element. -/
theorem host_arguments (h : Call06 (compEnv u c) g .host s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments s) ∈ checkCalls u c ↔ args ≠ [] ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔ HasSpread args) ∧
      (args ≠ [] → UDiag.ofBase (diag .host_invalid_placement s) ∉ checkCalls u c) :=
  host_all (component_checked u c) hwf hg h

/-- **inspect.trace.early.arguments**. -/
theorem trace_arguments (h : Call06 (compEnv u c) g .inspectTrace s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkCalls u c ↔
        1 < args.length ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔ HasSpread args) :=
  ⟨atMostOne_iff (component_checked u c) hwf hg (by simp) h,
    spread_iff (component_checked u c) hwf hg (by simp [SpreadFirst]) h⟩

/-- **inspect.early.arguments**: for a call of `$inspect` with the arguments `args`, anywhere:
    `rune_invalid_arguments_length` is reported when it has no argument, also when it is the object of
    `.with(...)`; with an argument only a wrong number of arguments of that `with` gives the code.
    `rune_invalid_spread` can only come from an argument of that `with`: spread arguments of `$inspect`
    are allowed. No placement code of any rune is reported (`isPlacementCode`, `isForeignCode`): the
    position does not matter. -/
theorem inspect_arguments (h : Call06 (compEnv u c) g .inspect s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkCalls u c ↔
        args = [] ∨ ∃ as, WithCall path as ∧ as.length ≠ 1) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔
        ∃ as, WithCall path as ∧ HasSpread as) ∧
      ∀ cd, cd = .rune_invalid_arguments ∨ isPlacementCode cd = true ∨ isForeignCode cd = true →
        UDiag.ofBase (diag cd s) ∉ checkCalls u c :=
  inspect_all (component_checked u c) hwf hg h

/-- **inspect.with.early.arguments**: for `$inspect(as).with(args)`, `rune_invalid_arguments_length` is
    reported exactly when `args` does not have exactly one element (or `as` is empty,
    inspect.early.arguments), and `rune_invalid_spread` exactly when `args` has a `SpreadElement`,
    whether or not `as` has one. -/
theorem inspectWith_arguments {as : List Es} {o o' : Bool} {csp msp sp : Span}
    (h : At g.roots (.call (.member (.call (.ident "$inspect" s) as o csp) [] (.name "with") msp)
      args o' sp) path) (hr : (compEnv u c).rune "$inspect" s = true) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkCalls u c ↔
        as = [] ∨ args.length ≠ 1) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c ↔ HasSpread args) :=
  with_all (component_checked u c) hwf hg h hr

/-- **props.early.spread-precedence**: when a call of `$props`, `$props.id`, `$bindable`, `$host` or
    `$inspect.trace` has a `SpreadElement` argument, `rune_invalid_spread` is reported for it, and no
    other of the codes of the rules on a rune call (`isCallCode`): not another argument code, not a
    placement code (whatever the position is and whether or not the component is a custom element),
    not `props_duplicate`. -/
theorem spread_precedence {r : Rune} (hr : SpreadFirst r) (h : Call06 (compEnv u c) g r s args path)
    (hs : HasSpread args) {cd : UCode} (hc : isCallCode cd = true) :
    (⟨cd, s⟩ : UDiag) ∈ checkCalls u c ↔ cd = .base .rune_invalid_spread :=
  spread_only (component_checked u c) hwf hg hr h hs hc

end

/-! ## The duplicates of a component -/

/-- **props.early.duplicate and props.id.early.duplicate, by span**: `props_duplicate` is reported at
    `s` exactly when a call without a spread argument is there, of `$props()` or of `$props.id()`, and
    another call of *the same* rune is before it in document order. -/
theorem duplicate_iff (u : UInput) (c : Component) (s : Span) :
    UDiag.ofBase (diag .props_duplicate s) ∈ checkCalls u c ↔
      ∃ r, (r = .props ∨ r = .propsId) ∧ ∃ s₀ args, Before (compEnv u c) u.groups r s₀ s args ∧
        ¬HasSpread args := by
  rw [(component_checked u c).dup s]
  simp only [mem_dupDiags, not_spread_iff]
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r, by simpa using hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨r, by simpa using hr, h⟩

section
variable {u : UInput} {c : Component} (hwf : TreesWF (toGroups u.groups))
include hwf

/-- For a given call of `$props()` or of `$props.id()`: `props_duplicate` is reported exactly when it
    has no spread argument and a call of the same rune is before it. A call of the other rune does not
    count. -/
theorem duplicate_call {g : PlacedGroup} (hg : g ∈ u.groups) {r : Rune} {s : Span} {args : List Es}
    {path : List PathStep} (hr : r = .props ∨ r = .propsId) (h : Call06 (compEnv u c) g r s args path) :
    UDiag.ofBase (diag .props_duplicate s) ∈ checkCalls u c ↔
      (∃ s₀, Before (compEnv u c) u.groups r s₀ s args) ∧ ¬HasSpread args := by
  rw [duplicate_iff]
  constructor
  · rintro ⟨r', -, s₀, args', hb, hn⟩
    obtain ⟨g', hg', p', h'⟩ := hb.calls.2
    rcases (call06_unique hwf hg hg' h h').2 with ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨⟨s₀, hb⟩, hn⟩
    · simp at hr
    · simp at hr
  · rintro ⟨⟨s₀, hb⟩, hn⟩; exact ⟨r, hr, s₀, args, hb, hn⟩

/-- **More than one call is a compile error** (props.early.duplicate, props.id.early.duplicate): when a
    component contains two calls of `$props()`, or two calls of `$props.id()`, anywhere in its scripts
    and its template, `props_duplicate` is reported for one of them; if that call has a spread argument,
    `rune_invalid_spread` is reported instead (props.early.spread-precedence). -/
theorem duplicate_reported {g₁ g₂ : PlacedGroup} (h₁ : g₁ ∈ u.groups) (h₂ : g₂ ∈ u.groups) {r : Rune}
    (hr : r = .props ∨ r = .propsId) {s₁ s₂ : Span} {a₁ a₂ : List Es} {p₁ p₂ : List PathStep}
    (c₁ : Call06 (compEnv u c) g₁ r s₁ a₁ p₁) (c₂ : Call06 (compEnv u c) g₂ r s₂ a₂ p₂)
    (hne : s₁ ≠ s₂) :
    ∃ s args, (s = s₁ ∧ args = a₁ ∨ s = s₂ ∧ args = a₂) ∧
      (¬HasSpread args → UDiag.ofBase (diag .props_duplicate s) ∈ checkCalls u c) ∧
      (HasSpread args → UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkCalls u c) := by
  have hf : SpreadFirst r := by rcases hr with rfl | rfl <;> simp [SpreadFirst]
  have m₁ := (mem_callsOf (compEnv u c) u.groups r s₁ a₁).mpr ⟨g₁, h₁, p₁, c₁⟩
  have m₂ := (mem_callsOf (compEnv u c) u.groups r s₂ a₂).mpr ⟨g₂, h₂, p₂, c₂⟩
  rcases pair_sublist (fun h => hne (congrArg Prod.fst h)) m₁ m₂ with h | h
  · exact ⟨s₂, a₂, .inr ⟨rfl, rfl⟩, fun hn => (duplicate_iff _ _ _).mpr ⟨r, hr, s₁, a₂, ⟨a₁, h⟩, hn⟩,
      (spread_iff (component_checked u c) hwf h₂ hf c₂).mpr⟩
  · exact ⟨s₁, a₁, .inl ⟨rfl, rfl⟩, fun hn => (duplicate_iff _ _ _).mpr ⟨r, hr, s₂, a₁, ⟨a₂, h⟩, hn⟩,
      (spread_iff (component_checked u c) hwf h₁ hf c₁).mpr⟩

/-- The component contains more than one call of the rune `r`. -/
def MoreThanOne (u : UInput) (c : Component) (r : Rune) : Prop :=
  ∃ g₁ ∈ u.groups, ∃ g₂ ∈ u.groups, ∃ s₁ s₂ a₁ a₂ p₁ p₂, Call06 (compEnv u c) g₁ r s₁ a₁ p₁ ∧
    Call06 (compEnv u c) g₂ r s₂ a₂ p₂ ∧ s₁ ≠ s₂

/-- **props.early.duplicate and props.id.early.duplicate, for the component as a whole**: when no call
    of the two runes has a spread argument, `props_duplicate` is reported exactly when the component
    contains more than one `$props()` call or more than one `$props.id()` call. The two are counted
    separately: "a `$props.id()` call does not count as a `$props()` call". -/
theorem duplicate_component (hn : ∀ g ∈ u.groups, ∀ r s args path, r = .props ∨ r = .propsId →
      Call06 (compEnv u c) g r s args path → ¬HasSpread args) :
    (∃ s, UDiag.ofBase (diag .props_duplicate s) ∈ checkCalls u c) ↔
      MoreThanOne u c .props ∨ MoreThanOne u c .propsId := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr, s₀, args, hb, -⟩ := (duplicate_iff _ _ _).mp hs
    have hne := hb.ne hwf hr
    obtain ⟨⟨g₁, h₁, a₁, p₁, c₁⟩, g₂, h₂, p₂, c₂⟩ := hb.calls
    have : MoreThanOne u c r := ⟨g₁, h₁, g₂, h₂, s₀, s, a₁, args, p₁, p₂, c₁, c₂, hne⟩
    rcases hr with rfl | rfl
    · exact .inl this
    · exact .inr this
  · have key : ∀ r, r = .props ∨ r = .propsId → MoreThanOne u c r →
        ∃ s, UDiag.ofBase (diag .props_duplicate s) ∈ checkCalls u c := by
      rintro r hr ⟨g₁, h₁, g₂, h₂, s₁, s₂, a₁, a₂, p₁, p₂, c₁, c₂, hne⟩
      obtain ⟨s, args, he, h, -⟩ := duplicate_reported hwf h₁ h₂ hr c₁ c₂ hne
      refine ⟨s, h ?_⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn g₁ h₁ r _ _ _ hr c₁
      · exact hn g₂ h₂ r _ _ _ hr c₂
    rintro (h | h)
    · exact key _ (.inl rfl) h
    · exact key _ (.inr rfl) h

/-- A component with at most one `$props()` call and at most one `$props.id()` call, in particular one
    of each, has no `props_duplicate`, whatever their arguments are. -/
theorem no_duplicate (h₁ : ¬MoreThanOne u c .props) (h₂ : ¬MoreThanOne u c .propsId) (s : Span) :
    UDiag.ofBase (diag .props_duplicate s) ∉ checkCalls u c := by
  intro hs
  obtain ⟨r, hr, s₀, args, hb, -⟩ := (duplicate_iff _ _ _).mp hs
  have hne := hb.ne hwf hr
  obtain ⟨⟨g₁, h₁', a₁, p₁, c₁⟩, g₂, h₂', p₂, c₂⟩ := hb.calls
  have : MoreThanOne u c r := ⟨g₁, h₁', g₂, h₂', s₀, s, a₁, args, p₁, p₂, c₁, c₂, hne⟩
  rcases hr with rfl | rfl
  · exact h₁ this
  · exact h₂ this

end

/-! ## The requirements, for a Svelte module -/

section
variable {m : ModuleInput} {side : SideTable} {co : OptValue} {filtered : List String}
  {ws : List AnyCode} (hv : validateModule co = .ok ws) (hwf : TreesWF [⟨m.roots, m.span⟩])
  {s : Span} {args : List Es} {path : List PathStep}
include hv hwf

/-- **props.early.arguments, props.early.spread, props.id.early.arguments**, for a Svelte module. -/
theorem props_arguments_module {r : Rune} (hr : r = .props ∨ r = .propsId)
    (h : Call06 (Pkg06Props01.moduleEnv m.roots side) (moduleGroup m) r s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments s) ∈ checkModuleCalls m side co filtered ↔
        args ≠ [] ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkModuleCalls m side co filtered ↔
        HasSpread args) :=
  ⟨noArgs_iff (module_checked m side co filtered hv) hwf (List.mem_singleton_self _)
      (by rcases hr with rfl | rfl <;> simp) h,
    spread_iff (module_checked m side co filtered hv) hwf (List.mem_singleton_self _)
      (by rcases hr with rfl | rfl <;> simp [SpreadFirst]) h⟩

/-- **bindable.early.arguments and inspect.trace.early.arguments**, for a Svelte module. -/
theorem atMostOne_module {r : Rune} (hr : r = .bindable ∨ r = .inspectTrace)
    (h : Call06 (Pkg06Props01.moduleEnv m.roots side) (moduleGroup m) r s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkModuleCalls m side co filtered ↔
        1 < args.length ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkModuleCalls m side co filtered ↔
        HasSpread args) :=
  ⟨atMostOne_iff (module_checked m side co filtered hv) hwf (List.mem_singleton_self _) hr h,
    spread_iff (module_checked m side co filtered hv) hwf (List.mem_singleton_self _)
      (by rcases hr with rfl | rfl <;> simp [SpreadFirst]) h⟩

/-- **host.early.arguments**, for a Svelte module. -/
theorem host_arguments_module
    (h : Call06 (Pkg06Props01.moduleEnv m.roots side) (moduleGroup m) .host s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments s) ∈ checkModuleCalls m side co filtered ↔
        args ≠ [] ∧ ¬HasSpread args) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkModuleCalls m side co filtered ↔
        HasSpread args) ∧
      (args ≠ [] →
        UDiag.ofBase (diag .host_invalid_placement s) ∉ checkModuleCalls m side co filtered) :=
  host_all (module_checked m side co filtered hv) hwf (List.mem_singleton_self _) h

/-- **inspect.early.arguments**, for a Svelte module. -/
theorem inspect_arguments_module
    (h : Call06 (Pkg06Props01.moduleEnv m.roots side) (moduleGroup m) .inspect s args path) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkModuleCalls m side co filtered ↔
        args = [] ∨ ∃ as, WithCall path as ∧ as.length ≠ 1) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkModuleCalls m side co filtered ↔
        ∃ as, WithCall path as ∧ HasSpread as) ∧
      ∀ cd, cd = .rune_invalid_arguments ∨ isPlacementCode cd = true ∨ isForeignCode cd = true →
        UDiag.ofBase (diag cd s) ∉ checkModuleCalls m side co filtered :=
  inspect_all (module_checked m side co filtered hv) hwf (List.mem_singleton_self _) h

/-- **inspect.with.early.arguments**, for a Svelte module. -/
theorem inspectWith_arguments_module {as : List Es} {o o' : Bool} {csp msp sp : Span}
    (h : At m.roots (.call (.member (.call (.ident "$inspect" s) as o csp) [] (.name "with") msp)
      args o' sp) path) (hr : (Pkg06Props01.moduleEnv m.roots side).rune "$inspect" s = true) :
    (UDiag.ofBase (diag .rune_invalid_arguments_length s) ∈ checkModuleCalls m side co filtered ↔
        as = [] ∨ args.length ≠ 1) ∧
      (UDiag.ofBase (diag .rune_invalid_spread s) ∈ checkModuleCalls m side co filtered ↔
        HasSpread args) :=
  with_all (module_checked m side co filtered hv) hwf (List.mem_singleton_self _) h hr

/-- **props.early.spread-precedence**, for a Svelte module: in particular `rune_invalid_spread` and not
    the placement code that every `$props()`, `$props.id()` and `$host()` call of a module has
    otherwise. -/
theorem spread_precedence_module {r : Rune} (hr : SpreadFirst r)
    (h : Call06 (Pkg06Props01.moduleEnv m.roots side) (moduleGroup m) r s args path)
    (hs : HasSpread args) {cd : UCode} (hc : isCallCode cd = true) :
    (⟨cd, s⟩ : UDiag) ∈ checkModuleCalls m side co filtered ↔ cd = .base .rune_invalid_spread :=
  spread_only (module_checked m side co filtered hv) hwf (List.mem_singleton_self _) hr h hs hc

end

end SvelteStatic.Pkg06Props02
