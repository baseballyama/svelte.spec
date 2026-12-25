/-
  Annex D.5 (SvelteStatic), package 04-state-01: the early errors of rune references and rune
  calls (sec-runes-early-errors) as conditions on the syntax.

  `RuneErr k n st` states, without the function that computes the diagnostics, when the rules of
  sec-runes-early-errors give the code `k` for a rune reference with the name `n` and the steps
  `st` outward from it (`RefStep`: the member accesses whose object, and the calls whose callee,
  is the expression reached so far). `Keypath` is the loop "While the parent of `current` is a
  `MemberExpression` whose object is `current`", and `RuneCallAt` is a rune call (GetRuneName,
  sec-getrunename) at the end of that loop.

  The two functions that `svelte-model` runs, `Es.modKeypathCodes` for a Svelte module and
  `Ctx.runeDiags` for a component, are both instances of one function `codesG` (`modKeypathCodes_eq`,
  `runeDiags_eq`), for which `mem_codesG` proves: each of the codes `rune_invalid_computed_property`,
  `rune_renamed`, `rune_removed`, `rune_invalid_name`, `rune_missing_parentheses`,
  `rune_invalid_spread`, `rune_invalid_arguments` and `rune_invalid_arguments_length` is reported
  if and only if its condition holds, for every name, every list of steps, every placement and every
  parent. The statements on the syntax tree of a module are in Pkg04State01Tree.lean, those on
  components in Pkg04State01Component.lean.
-/
import SvelteStatic.ModRunesParent

namespace SvelteStatic.Pkg04State01

open SvelteCore SvelteStatic.Es

/-! ## The conditions -/

/-- Whether a keypath is a rune name (sec-rune-names). -/
def IsRuneName (s : String) : Prop := (Rune.ofName? s).isSome = true

/-- `Keypath n st name rest`: the loop of sec-runes-early-errors, started at an expression with the
    keypath `n` and the steps `st`, can reach an expression with the keypath `name` from which the
    steps `rest` go on: each step taken is a non-computed member access whose keypath is a rune
    name (sec-rune-references: "the **rune keypath**"). -/
inductive Keypath : String → List RefStep → String → List RefStep → Prop
  | refl (n : String) (st : List RefStep) : Keypath n st n st
  | step {n p name : String} {st rest : List RefStep} :
      IsRuneName (n ++ "." ++ p) → Keypath (n ++ "." ++ p) st name rest →
      Keypath n (.member p :: st) name rest

/-- `RuneCallAt n st r spread rest`: from the reference with the name `n` and the steps `st`, the
    expression reached is the callee of a rune call of the rune `r` (GetRuneName,
    sec-getrunename) whose arguments are spread elements as `spread` says, and `rest` are the steps
    after that call. The second case is step 4 of GetRuneName: `$inspect(...).with(...)`. -/
inductive RuneCallAt (n : String) (st : List RefStep) : Rune → List Bool → List RefStep → Prop
  | direct {name : String} {r : Rune} {spread : List Bool} {o a : Bool} {rest : List RefStep} :
      Keypath n st name (.callee spread o a :: rest) → Rune.ofName? name = some r →
      RuneCallAt n st r spread rest
  | withCall {name : String} {s0 spread : List Bool} {o a o' a' : Bool} {rest : List RefStep} :
      Keypath n st name (.callee s0 o a :: .member "with" :: .callee spread o' a' :: rest) →
      Rune.ofName? name = some .inspect → RuneCallAt n st .inspectWith spread rest

/-- `Hidden r spread`: the spread check of the rune `r` precedes its other checks
    (props.early.spread-precedence) and an argument is a spread element, so that the only code
    reported for the call is `rune_invalid_spread`. No rune of chapter 04 is such a rune. -/
def Hidden (r : Rune) (spread : List Bool) : Prop := Ctx.spreadPrecedes r = true ∧ true ∈ spread

/-- The condition under which sec-runes-early-errors gives the code `k` for the rune reference with
    the name `n` and the steps `st` outward from it:
* state.rune.computed-property: a computed member access of a keypath;
* state.rune.renamed-state-frozen, state.rune.renamed-effect-active, state.rune.removed-state-is,
  state.rune.invalid-name: a member access whose keypath is not a rune name;
* state.rune.missing-parentheses, state.rune.missing-parentheses-argument: a keypath that is neither
  the object of a member access nor the callee of a call;
* state.rune.spread, state.rune.no-arguments and the table of the numbers of arguments, for every
  rune call. -/
def RuneErr (k : Code) (n : String) (st : List RefStep) : Prop :=
  match k with
  | .rune_invalid_computed_property => ∃ name rest, Keypath n st name (.computed :: rest)
  | .rune_renamed => ∃ name p rest, Keypath n st name (.member p :: rest) ∧
      (name ++ "." ++ p = "$state.frozen" ∨ name ++ "." ++ p = "$effect.active")
  | .rune_removed => ∃ name p rest, Keypath n st name (.member p :: rest) ∧
      name ++ "." ++ p = "$state.is"
  | .rune_invalid_name => ∃ name p rest, Keypath n st name (.member p :: rest) ∧
      ¬ IsRuneName (name ++ "." ++ p) ∧ name ++ "." ++ p ≠ "$state.frozen" ∧
      name ++ "." ++ p ≠ "$effect.active" ∧ name ++ "." ++ p ≠ "$state.is"
  | .rune_missing_parentheses => ∃ name, Keypath n st name []
  | .rune_invalid_spread => ∃ r spread rest, RuneCallAt n st r spread rest ∧ r ≠ .inspect ∧ true ∈ spread
  | .rune_invalid_arguments => ∃ r spread rest, RuneCallAt n st r spread rest ∧
      (r = .props ∨ r = .propsId ∨ r = .host ∨ r = .effectTracking) ∧ spread ≠ [] ∧ ¬ Hidden r spread
  | .rune_invalid_arguments_length => ∃ r spread rest, RuneCallAt n st r spread rest ∧
      Ctx.argsAllowed r spread.length = false ∧ ¬ Hidden r spread
  | _ => False

/-- The codes whose conditions `RuneErr` states (sec-runes-early-errors). -/
def runeCode : Code → Bool
  | .rune_invalid_computed_property | .rune_renamed | .rune_removed | .rune_invalid_name
  | .rune_missing_parentheses | .rune_invalid_spread | .rune_invalid_arguments
  | .rune_invalid_arguments_length => true
  | _ => false

/-! ## The function that both walks compute -/

/-- The codes of the call of the rune `r` with the arguments `s`, an `await` in them if `a`, and the
    steps `rest` after it, for the placement codes `place` and the further codes `extra` of the
    caller (sec-runes-early-errors). -/
def oneG (place : Rune → List RefStep → List Code) (extra : Rune → Bool → List Code)
    (r : Rune) (s : List Bool) (a : Bool) (rest : List RefStep) : List Code :=
  let spreadE := if r != .inspect && s.any id then [Code.rune_invalid_spread] else []
  let argsE := if Ctx.noArguments r && !s.isEmpty then [Code.rune_invalid_arguments] else []
  let lenE := if !Ctx.argsAllowed r s.length then [Code.rune_invalid_arguments_length] else []
  (if Ctx.spreadPrecedes r && !spreadE.isEmpty then spreadE
   else if r == .host && !argsE.isEmpty then spreadE ++ argsE ++ lenE
   else spreadE ++ argsE ++ lenE ++ place r rest) ++ extra r a

/-- The codes of a call whose callee has the keypath `name` (sec-runes-early-errors):
    `Es.modCallCodes` and `Ctx.callDiags` are instances. -/
def callG (place : Rune → List RefStep → List Code) (extra : Rune → Bool → List Code)
    (name : String) (s : List Bool) (a : Bool) (rest : List RefStep) : List Code :=
  match Rune.ofName? name, rest with
  | some .inspect, .member "with" :: .callee s2 _ _ :: rest' =>
    (if Ctx.argsAllowed .inspect s.length then [] else [Code.rune_invalid_arguments_length]) ++
      oneG place extra .inspectWith s2 a rest'
  | some r, _ => oneG place extra r s a rest
  | none, _ => []

theorem callG_some {place : Rune → List RefStep → List Code} {extra : Rune → Bool → List Code}
    {name : String} {s : List Bool} {a : Bool} {rest : List RefStep} {r : Rune}
    (h : Rune.ofName? name = some r)
    (hno : ∀ s2 o a t, Rune.ofName? name = some .inspect →
      rest = .member "with" :: .callee s2 o a :: t → False) :
    callG place extra name s a rest = oneG place extra r s a rest := by
  unfold callG
  split
  · rename_i hno h'; exact (hno _ _ _ _ h' rfl).elim
  · rename_i h' _; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem callG_none {place : Rune → List RefStep → List Code} {extra : Rune → Bool → List Code}
    {name : String} {s : List Bool} {a : Bool} {rest : List RefStep} (h : Rune.ofName? name = none) :
    callG place extra name s a rest = [] := by
  unfold callG
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i h' _; rw [h] at h'; cases h'
  · rfl

/-- The codes of a rune reference, for the placement codes `place` and the further codes `extra`
    (sec-runes-early-errors): `Es.modKeypathCodes` and `Ctx.runeDiags` are instances. -/
def codesG (place : Rune → List RefStep → List Code) (extra : Rune → Bool → List Code) :
    String → List RefStep → List Code
  | _, .computed :: _ => [.rune_invalid_computed_property]
  | name, .member p :: rest =>
    let n' := name ++ "." ++ p
    if (Rune.ofName? n').isSome then codesG place extra n' rest
    else if n' == "$state.frozen" || n' == "$effect.active" then [.rune_renamed]
    else if n' == "$state.is" then [.rune_removed]
    else [.rune_invalid_name]
  | name, .callee spread _ aw :: rest => callG place extra name spread aw rest
  | _, [] => [.rune_missing_parentheses]

/-- The placement codes of a rune call of a Svelte module whose outermost expression has the parent
    `par` (sec-isvalidstateruneplacement). -/
def modPlace (par : SParent) (r : Rune) (rest : List RefStep) : List Code :=
  (modPlacement r (if rest.isEmpty then par else .other)).toList

theorem modCallCodes_eq (par : SParent) (name : String) (spread : List Bool) (aw : Bool)
    (rest : List RefStep) :
    modCallCodes par name spread rest = callG (modPlace par) (fun _ _ => []) name spread aw rest := by
  unfold modCallCodes callG
  generalize Rune.ofName? name = q
  match q, rest with
  | none, _ => rfl
  | some .inspect, [] | some .inspect, .computed :: _ | some .inspect, .callee _ _ _ :: _
  | some .inspect, [.member _] | some .inspect, .member _ :: .computed :: _
  | some .inspect, .member _ :: .member _ :: _ =>
    simp [oneG, modPlace]
  | some .inspect, .member p :: .callee s2 o a :: t =>
    by_cases hp : p = "with"
    · subst hp; simp [oneG, modPlace]
    · simp [hp, oneG, modPlace]
  | some .state, _ | some .stateRaw, _ | some .stateSnapshot, _ | some .stateEager, _
  | some .derived, _ | some .derivedBy, _ | some .effect, _ | some .effectPre, _
  | some .effectRoot, _ | some .effectTracking, _ | some .effectPending, _ | some .props, _
  | some .propsId, _ | some .bindable, _ | some .host, _ | some .inspectWith, _
  | some .inspectTrace, _ =>
    simp only [oneG, modPlace, List.append_nil, List.nil_append]

/-- The function that `check-module-runes` runs for a rune reference is `codesG`
    (sec-runes-early-errors). -/
theorem modKeypathCodes_eq (par : SParent) : ∀ (st : List RefStep) (n : String),
    modKeypathCodes par n st = codesG (modPlace par) (fun _ _ => []) n st
  | [], n => by simp only [modKeypathCodes, codesG]
  | .computed :: _, n => by simp only [modKeypathCodes, codesG]
  | .callee spr o aw :: rest, n => by
    simp only [modKeypathCodes, codesG]; exact modCallCodes_eq par n spr aw rest
  | .member p :: rest, n => by
    simp only [modKeypathCodes, codesG, modKeypathCodes_eq par rest]

/-- The placement codes of a rune call of a component (sec-isvalidstateruneplacement and the
    placement rules of the other runes). -/
def compPlace (x : Ctx) (r : RefOcc) (rune : Rune) (rest : List RefStep) : List Code :=
  (x.placementCode r.occ rune
    (if rest.isEmpty then (x.st.site r.ref.span).parent else .other)).toList

/-- The code of an `await` in the argument of `$derived` (async.enable.required-derived). -/
def compExtra (x : Ctx) (rune : Rune) (aw : Bool) : List Code :=
  if (rune == .derived) && aw && !x.opts.experimentalAsync then [.experimental_async] else []

theorem callDiags_eq (x : Ctx) (r : RefOcc) (name : String) (spread : List Bool) (aw : Bool)
    (rest : List RefStep) :
    x.callDiags r (x.st.site r.ref.span) name spread aw rest =
      (callG (compPlace x r) (compExtra x) name spread aw rest).map (fun c => diag c r.ref.span) := by
  have one : ∀ (ru : Rune) (s : List Bool) (rst : List RefStep),
      (if Ctx.spreadPrecedes ru && !(if ru != .inspect && s.any id then
            [diag .rune_invalid_spread r.ref.span] else []).isEmpty then
          (if ru != .inspect && s.any id then [diag .rune_invalid_spread r.ref.span] else [])
        else if ru == .host && !(if Ctx.noArguments ru && !s.isEmpty then
            [diag .rune_invalid_arguments r.ref.span] else []).isEmpty then
          (if ru != .inspect && s.any id then [diag .rune_invalid_spread r.ref.span] else []) ++
            (if Ctx.noArguments ru && !s.isEmpty then [diag .rune_invalid_arguments r.ref.span] else []) ++
            (if !Ctx.argsAllowed ru s.length then [diag .rune_invalid_arguments_length r.ref.span] else [])
        else (if ru != .inspect && s.any id then [diag .rune_invalid_spread r.ref.span] else []) ++
            (if Ctx.noArguments ru && !s.isEmpty then [diag .rune_invalid_arguments r.ref.span] else []) ++
            (if !Ctx.argsAllowed ru s.length then [diag .rune_invalid_arguments_length r.ref.span] else []) ++
            (x.placementCode r.occ ru (if rst.isEmpty then (x.st.site r.ref.span).parent
              else .other)).toList.map (fun c => diag c r.ref.span)) ++
        (if (ru == .derived) && aw && !x.opts.experimentalAsync then
          [diag .experimental_async r.ref.span] else []) =
      (oneG (compPlace x r) (compExtra x) ru s aw rst).map (fun c => diag c r.ref.span) := by
    intro ru s rst
    unfold oneG compPlace compExtra
    cases h1 : (ru != Rune.inspect && s.any id) <;>
      cases h2 : (Ctx.noArguments ru && !s.isEmpty) <;>
      cases h3 : (!Ctx.argsAllowed ru s.length) <;>
      cases h4 : Ctx.spreadPrecedes ru <;>
      cases h5 : (ru == Rune.host) <;>
      cases h6 : ((ru == Rune.derived) && aw && !x.opts.experimentalAsync) <;>
      simp
  unfold Ctx.callDiags callG
  dsimp only
  generalize Rune.ofName? name = q
  match q, rest with
  | none, _ => rfl
  | some .inspect, [] | some .inspect, .computed :: _ | some .inspect, .callee _ _ _ :: _
  | some .inspect, [.member _] | some .inspect, .member _ :: .computed :: _
  | some .inspect, .member _ :: .member _ :: _ =>
    simp only [← one, List.nil_append]
  | some .inspect, .member p :: .callee s2 o a :: t =>
    by_cases hp : p = "with"
    · subst hp
      simp only [List.map_append, ← one, List.append_assoc]
      congr 1
      split <;> rfl
    · have h := one .inspect spread (.member p :: .callee s2 o a :: t)
      simp [hp] at h ⊢
      exact h
  | some .state, _ | some .stateRaw, _ | some .stateSnapshot, _ | some .stateEager, _
  | some .derived, _ | some .derivedBy, _ | some .effect, _ | some .effectPre, _
  | some .effectRoot, _ | some .effectTracking, _ | some .effectPending, _ | some .props, _
  | some .propsId, _ | some .bindable, _ | some .host, _ | some .inspectWith, _
  | some .inspectTrace, _ =>
    simp only [← one, List.nil_append]

theorem walk_eq (x : Ctx) (r : RefOcc) : ∀ (st : List RefStep) (n : String),
    Ctx.runeDiags.walk x r (x.st.site r.ref.span) r.ref.span n st =
      (codesG (compPlace x r) (compExtra x) n st).map (fun c => diag c r.ref.span)
  | [], n => by unfold Ctx.runeDiags.walk codesG; rfl
  | .computed :: _, n => by unfold Ctx.runeDiags.walk codesG; rfl
  | .callee spr o aw :: rest, n => by
    unfold Ctx.runeDiags.walk codesG; exact callDiags_eq x r n spr aw rest
  | .member p :: rest, n => by
    unfold Ctx.runeDiags.walk codesG
    dsimp only
    rw [walk_eq x r rest]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- The function that `check` runs for a rune reference of a component is `codesG`
    (sec-runes-early-errors). -/
theorem runeDiags_eq (x : Ctx) (r : RefOcc) :
    x.runeDiags r = (codesG (compPlace x r) (compExtra x) r.name (x.st.site r.ref.span).steps).map
      (fun c => diag c r.ref.span) := walk_eq x r _ _

/-! ## The codes are reported exactly under their conditions -/

theorem keypath_nil {n name : String} {rest : List RefStep} :
    Keypath n [] name rest ↔ name = n ∧ rest = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .refl _ _

theorem keypath_computed {n name : String} {st rest : List RefStep} :
    Keypath n (.computed :: st) name rest ↔ name = n ∧ rest = .computed :: st := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .refl _ _

theorem keypath_callee {n name : String} {s : List Bool} {o a : Bool} {st rest : List RefStep} :
    Keypath n (.callee s o a :: st) name rest ↔ name = n ∧ rest = .callee s o a :: st := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .refl _ _

theorem keypath_member {n p name : String} {st rest : List RefStep} :
    Keypath n (.member p :: st) name rest ↔ (name = n ∧ rest = .member p :: st) ∨
      (IsRuneName (n ++ "." ++ p) ∧ Keypath (n ++ "." ++ p) st name rest) := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | step h1 h2 => exact Or.inr ⟨h1, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
    · exact .refl _ _
    · exact .step h1 h2

/-- A rune call after a member access whose keypath is a rune name is a rune call after it. -/
theorem runeCallAt_member {n p : String} {st : List RefStep} {r : Rune} {s : List Bool}
    {rest : List RefStep} :
    RuneCallAt n (.member p :: st) r s rest ↔
      IsRuneName (n ++ "." ++ p) ∧ RuneCallAt (n ++ "." ++ p) st r s rest := by
  constructor
  · intro h
    cases h with
    | direct hk hr =>
      rcases keypath_member.mp hk with ⟨_, h⟩ | ⟨h1, h2⟩
      · cases h
      · exact ⟨h1, .direct h2 hr⟩
    | withCall hk hr =>
      rcases keypath_member.mp hk with ⟨_, h⟩ | ⟨h1, h2⟩
      · cases h
      · exact ⟨h1, .withCall h2 hr⟩
  · rintro ⟨h1, h2⟩
    cases h2 with
    | direct hk hr => exact .direct (.step h1 hk) hr
    | withCall hk hr => exact .withCall (.step h1 hk) hr

theorem not_runeCallAt_nil {n : String} {r : Rune} {s : List Bool} {rest : List RefStep} :
    ¬ RuneCallAt n [] r s rest := by
  intro h
  cases h with
  | direct hk _ => have := (keypath_nil.mp hk).2; cases this
  | withCall hk _ => have := (keypath_nil.mp hk).2; cases this

theorem not_runeCallAt_computed {n : String} {st : List RefStep} {r : Rune} {s : List Bool}
    {rest : List RefStep} : ¬ RuneCallAt n (.computed :: st) r s rest := by
  intro h
  cases h with
  | direct hk _ => have := (keypath_computed.mp hk).2; cases this
  | withCall hk _ => have := (keypath_computed.mp hk).2; cases this

theorem runeCallAt_callee {n : String} {s0 : List Bool} {o a : Bool} {st : List RefStep} {r : Rune}
    {s : List Bool} {rest : List RefStep} :
    RuneCallAt n (.callee s0 o a :: st) r s rest ↔
      (Rune.ofName? n = some r ∧ s = s0 ∧ rest = st) ∨
      (Rune.ofName? n = some .inspect ∧ r = .inspectWith ∧
        ∃ o' a', st = .member "with" :: .callee s o' a' :: rest) := by
  constructor
  · intro h
    cases h with
    | direct hk hr =>
      obtain ⟨rfl, h⟩ := keypath_callee.mp hk
      cases h; exact Or.inl ⟨hr, rfl, rfl⟩
    | withCall hk hr =>
      obtain ⟨rfl, h⟩ := keypath_callee.mp hk
      cases h; exact Or.inr ⟨hr, rfl, _, _, rfl⟩
  · rintro (⟨h, rfl, rfl⟩ | ⟨h, rfl, o', a', rfl⟩)
    · exact .direct (.refl _ _) h
    · exact .withCall (.refl _ _) h

/-- `RuneErr` after a member access whose keypath is a rune name (the next turn of the loop of
    sec-runes-early-errors). -/
theorem runeErr_member (k : Code) (n p : String) (st : List RefStep)
    (h : IsRuneName (n ++ "." ++ p)) (hk : runeCode k = true) :
    RuneErr k n (.member p :: st) ↔ RuneErr k (n ++ "." ++ p) st := by
  have hr := h
  have hne : ∀ s, Rune.ofName? s = none → n ++ "." ++ p ≠ s := by
    intro s hs he
    rw [IsRuneName, he, hs] at hr; cases hr
  have h1 := hne "$state.frozen" (by decide)
  have h2 := hne "$effect.active" (by decide)
  have h3 := hne "$state.is" (by decide)
  cases k <;> try (exact absurd hk Bool.false_ne_true)
  case rune_invalid_computed_property =>
    constructor
    · rintro ⟨name, rest, hc⟩
      rcases keypath_member.mp hc with ⟨_, h'⟩ | ⟨_, h'⟩
      · cases h'
      · exact ⟨_, _, h'⟩
    · rintro ⟨name, rest, h'⟩; exact ⟨_, _, .step h h'⟩
  case rune_renamed =>
    constructor
    · rintro ⟨name, p', rest, hc, he⟩
      rcases keypath_member.mp hc with ⟨rfl, h'⟩ | ⟨_, h'⟩
      · cases h'; exact (he.elim h1 h2).elim
      · exact ⟨_, _, _, h', he⟩
    · rintro ⟨name, p', rest, h', he⟩; exact ⟨_, _, _, .step h h', he⟩
  case rune_removed =>
    constructor
    · rintro ⟨name, p', rest, hc, he⟩
      rcases keypath_member.mp hc with ⟨rfl, h'⟩ | ⟨_, h'⟩
      · cases h'; exact absurd he h3
      · exact ⟨_, _, _, h', he⟩
    · rintro ⟨name, p', rest, h', he⟩; exact ⟨_, _, _, .step h h', he⟩
  case rune_invalid_name =>
    constructor
    · rintro ⟨name, p', rest, hc, he⟩
      rcases keypath_member.mp hc with ⟨rfl, h'⟩ | ⟨_, h'⟩
      · cases h'; exact absurd h he.1
      · exact ⟨_, _, _, h', he⟩
    · rintro ⟨name, p', rest, h', he⟩; exact ⟨_, _, _, .step h h', he⟩
  case rune_missing_parentheses =>
    constructor
    · rintro ⟨name, hc⟩
      rcases keypath_member.mp hc with ⟨rfl, h'⟩ | ⟨_, h'⟩
      · cases h'
      · exact ⟨_, h'⟩
    · rintro ⟨name, h'⟩; exact ⟨_, .step h h'⟩
  all_goals
    constructor
    · rintro ⟨r, s, rest, hc, he⟩
      exact ⟨r, s, rest, (runeCallAt_member.mp hc).2, he⟩
    · rintro ⟨r, s, rest, hc, he⟩
      exact ⟨r, s, rest, runeCallAt_member.mpr ⟨h, hc⟩, he⟩

/-- The conditions on the calls of a list of steps that starts with a call. -/
theorem mem_callG (place : Rune → List RefStep → List Code) (extra : Rune → Bool → List Code)
    (k : Code) (hk : runeCode k = true) (hp : ∀ r rest, k ∉ place r rest)
    (he : ∀ r a, k ∉ extra r a) (n : String) (s : List Bool) (o a : Bool) (st : List RefStep) :
    k ∈ callG place extra n s a st ↔ RuneErr k n (.callee s o a :: st) := by
  have any_id : ∀ l : List Bool, l.any id = true ↔ true ∈ l := by
    intro l; simp [List.any_eq_true]
  -- the codes of one call of the rune `r` with the arguments `s`
  have one : ∀ (r : Rune) (s : List Bool) (rest : List RefStep),
      (k ∈ oneG place extra r s a rest ↔
        (k = .rune_invalid_spread ∧ r ≠ .inspect ∧ true ∈ s) ∨
        (k = .rune_invalid_arguments ∧ (r = .props ∨ r = .propsId ∨ r = .host ∨ r = .effectTracking) ∧
          s ≠ [] ∧ ¬ Hidden r s) ∨
        (k = .rune_invalid_arguments_length ∧ Ctx.argsAllowed r s.length = false ∧ ¬ Hidden r s)) := by
    intro r s rest
    have hp' := hp r rest
    have he' := he r a
    unfold oneG
    by_cases hs : true ∈ s
    · have hs' : s.any id = true := (any_id s).mpr hs
      have hne : s ≠ [] := by rintro rfl; cases hs
      have hemp : s.isEmpty = false := by cases s <;> simp_all
      cases ha : Ctx.argsAllowed r s.length <;> cases r <;>
        simp (config := { decide := true }) [he', hp', hs, hs', hne, hemp, Hidden, Ctx.spreadPrecedes, Ctx.noArguments] <;>
        simp_all [Ctx.argsAllowed]
    · have hs' : s.any id = false := by
        cases h : s.any id
        · rfl
        · exact absurd ((any_id s).mp h) hs
      by_cases hne : s = []
      · subst hne
        cases ha : Ctx.argsAllowed r 0 <;> cases r <;>
          simp (config := { decide := true }) [he', hp', Hidden] <;>
          simp_all [Ctx.argsAllowed]
      · have hemp : s.isEmpty = false := by cases s <;> simp_all
        cases ha : Ctx.argsAllowed r s.length <;> cases r <;>
          simp (config := { decide := true }) [he', hp', hs, hs', hne, hemp, Hidden, Ctx.spreadPrecedes, Ctx.noArguments] <;>
          simp_all [Ctx.argsAllowed]
  have hRE : RuneErr k n (.callee s o a :: st) ↔
      (∃ r spread rest, RuneCallAt n (.callee s o a :: st) r spread rest ∧
        ((k = .rune_invalid_spread ∧ r ≠ .inspect ∧ true ∈ spread) ∨
        (k = .rune_invalid_arguments ∧ (r = .props ∨ r = .propsId ∨ r = .host ∨ r = .effectTracking) ∧
          spread ≠ [] ∧ ¬ Hidden r spread) ∨
        (k = .rune_invalid_arguments_length ∧ Ctx.argsAllowed r spread.length = false ∧
          ¬ Hidden r spread))) := by
    cases k <;> simp only [runeCode, Bool.false_eq_true] at hk <;>
      simp [RuneErr, keypath_callee]
  rw [hRE]
  constructor
  · intro h
    unfold callG at h
    split at h
    · rename_i s2 o' a' rest' hn
      rcases List.mem_append.mp h with h | h
      · split at h
        · cases h
        · rename_i hal
          simp only [List.mem_singleton] at h
          exact ⟨.inspect, s, _, runeCallAt_callee.mpr (Or.inl ⟨hn, rfl, rfl⟩),
            Or.inr (Or.inr ⟨h, by simpa using hal, fun hh => by cases hh.1⟩)⟩
      · exact ⟨.inspectWith, s2, rest', runeCallAt_callee.mpr (Or.inr ⟨hn, rfl, _, _, rfl⟩),
          (one _ _ _).mp h⟩
    · rename_i r hn _
      exact ⟨r, s, _, runeCallAt_callee.mpr (Or.inl ⟨hn, rfl, rfl⟩), (one _ _ _).mp h⟩
    · cases h
  · rintro ⟨r, spread, rest, hcall, hc⟩
    rcases runeCallAt_callee.mp hcall with ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, o', a', rfl⟩
    · by_cases hsh : ∃ s2 o a t, Rune.ofName? n = some .inspect ∧
          rest = .member "with" :: .callee s2 o a :: t
      · obtain ⟨s2, o2, a2, t, h, rfl⟩ := hsh
        rw [h] at hn; cases hn
        simp only [callG, h]
        rcases hc with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨rfl, hc, _⟩
        · exact absurd rfl hc
        · simp at hc
        · simp [hc]
      · rw [callG_some hn (fun s2 o a t h h' => hsh ⟨s2, o, a, t, h, h'⟩)]
        exact (one _ _ _).mpr hc
    · simp only [callG, hn]
      exact List.mem_append_right _ ((one _ _ _).mpr hc)

/-- **The rules of sec-runes-early-errors, for every rune reference**: for each of the codes of
    `runeCode`, `codesG` reports the code if and only if its condition holds (state.rune.computed-property,
    state.rune.renamed-state-frozen, state.rune.renamed-effect-active, state.rune.removed-state-is,
    state.rune.invalid-name, state.rune.missing-parentheses, state.rune.missing-parentheses-argument,
    state.rune.spread, state.rune.no-arguments, state.rune.arguments-state,
    state.rune.arguments-snapshot, state.rune.arguments-eager). The placement codes and the further
    codes are arbitrary, as long as they are other codes. -/
theorem mem_codesG (place : Rune → List RefStep → List Code) (extra : Rune → Bool → List Code)
    (k : Code) (hk : runeCode k = true) (hp : ∀ r rest, k ∉ place r rest)
    (he : ∀ r a, k ∉ extra r a) : ∀ (st : List RefStep) (n : String),
    k ∈ codesG place extra n st ↔ RuneErr k n st
  | [], n => by
    cases k <;> simp only [runeCode, Bool.false_eq_true] at hk <;>
      simp [codesG, RuneErr, keypath_nil, not_runeCallAt_nil]
  | .computed :: rest, n => by
    cases k <;> simp only [runeCode, Bool.false_eq_true] at hk <;>
      simp [codesG, RuneErr, keypath_computed, not_runeCallAt_computed]
  | .callee s o a :: rest, n => by
    simp only [codesG]; exact mem_callG place extra k hk hp he n s o a rest
  | .member p :: rest, n => by
    simp only [codesG]
    by_cases h : IsRuneName (n ++ "." ++ p)
    · rw [ite_eq_left (show (Rune.ofName? (n ++ "." ++ p)).isSome = true from h), runeErr_member k n p rest h hk]
      exact mem_codesG place extra k hk hp he rest _
    · rw [ite_eq_right (show ¬(Rune.ofName? (n ++ "." ++ p)).isSome = true from h)]
      have h0 := h
      generalize hq : n ++ "." ++ p = q at h
      have none : ∀ name rest', Keypath n (.member p :: rest) name rest' ↔
          name = n ∧ rest' = .member p :: rest := by
        intro name rest'
        rw [keypath_member]
        exact ⟨fun h' => h'.elim id (fun h' => (h0 h'.1).elim), Or.inl⟩
      have nocall : ∀ r s rest', ¬ RuneCallAt n (.member p :: rest) r s rest' :=
        fun r s rest' h' => h0 (runeCallAt_member.mp h').1
      cases k <;> try (exact absurd hk Bool.false_ne_true)
      all_goals simp only [RuneErr, none, nocall, false_and, exists_false, iff_false]
      all_goals
        by_cases h1 : q = "$state.frozen"
        · subst h1; simp [hq]; try exact ⟨_, _, ⟨rfl, rfl⟩, Or.inl hq⟩
        by_cases h2 : q = "$effect.active"
        · subst h2; simp [hq]; try exact ⟨_, _, ⟨rfl, rfl⟩, Or.inr hq⟩
        by_cases h3 : q = "$state.is"
        · subst h3; simp [hq]; try exact ⟨_, _, ⟨rfl, rfl⟩, hq⟩
        simp [h1, h2, h3, hq]; try exact ⟨_, _, ⟨rfl, rfl⟩, h0, hq ▸ h1, hq ▸ h2, hq ▸ h3⟩

end SvelteStatic.Pkg04State01
