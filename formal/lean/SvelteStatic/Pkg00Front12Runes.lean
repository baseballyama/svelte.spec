/-
  Annex D.5 (SvelteStatic), package 00-front-12: the arguments and the placement of every rune call
  of a component or of a Svelte module, on the ECMAScript syntax trees (sec-runes-early-errors,
  state.placement.invalid, derived.placement.invalid, effect.placement; the runes of chapter 06 are
  those of the packages 06-props-01 and 06-props-02).

  `callDiags45` reads every call with its ancestors (`occ`), so that `mem_callDiags45` holds in both
  directions for every list of trees: a code is reported at a name exactly when a call of one of the
  runes of chapters 04 and 05 occurs there and breaks the rule.
-/
import SvelteStatic.Pkg06Props02Reqs
import SvelteStatic.ModRunesParent

namespace SvelteStatic.Pkg00Front12

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg06Props01 (PathStep PEnv At occ mem_occs_iff)
open SvelteStatic.Pkg06Props02 (argCodes)

/-- The base names of the runes of chapters 04 and 05. -/
def names45 : List String := ["$state", "$derived", "$effect"]

/-- The rune of chapter 04 or 05 that a callee names (GetRuneName, sec-getrunename), with the base
    name and the span of the identifier. -/
def callee45 : Es → Option (Rune × String × Span)
  | .ident n s => if n ∈ names45 then (Rune.ofName? n).map (·, n, s) else none
  | .member (.ident n s) [] (.name p) _ =>
    if n ∈ names45 then (Rune.ofName? (n ++ "." ++ p)).map (·, n, s) else none
  | _ => none

/-- `Callee45 f r n s`: the callee `f` is the identifier `n` at `s` or a non-computed member of it, and
    its keypath is the name of the rune `r` (sec-getrunename). -/
inductive Callee45 : Es → Rune → String → Span → Prop
  | ident {n : String} {r : Rune} (s : Span) : n ∈ names45 → Rune.ofName? n = some r →
      Callee45 (.ident n s) r n s
  | member {n p : String} {r : Rune} (s msp : Span) : n ∈ names45 →
      Rune.ofName? (n ++ "." ++ p) = some r →
      Callee45 (.member (.ident n s) [] (.name p) msp) r n s

theorem callee45_iff (f : Es) (r : Rune) (n : String) (s : Span) :
    callee45 f = some (r, n, s) ↔ Callee45 f r n s := by
  constructor
  · intro h
    unfold callee45 at h
    split at h
    · split at h
      · rename_i hn
        obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2; exact .ident _ hn h1
      · cases h
    · split at h
      · rename_i hn
        obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2; exact .member _ _ hn h1
      · cases h
    · cases h
  · intro h
    cases h with
    | ident _ hn h => simp [callee45, hn, h]
    | member _ _ hn h => simp [callee45, hn, h]

/-- Whether the key of a member access is valid in step 4.d of IsValidStateRunePlacement. -/
def validKey : List Es → Key → Bool
  | _, .name _ | _, .privateName _ | _, .literal _ => true
  | [.lit _ _], .computed => true
  | [.leaf t _], .computed => t == "Literal"
  | _, _ => false

theorem validKey_iff (ps : List Es) (k : Key) : validKey ps k = true ↔ ValidKey ps k := by
  unfold ValidKey
  constructor
  · intro h
    unfold validKey at h
    split at h
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, .inl ⟨_, _, rfl⟩⟩))
    · rw [beq_iff_eq] at h; subst h; exact .inr (.inr (.inr ⟨rfl, .inr ⟨_, rfl⟩⟩))
    · cases h
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨rfl, ⟨l, sp, rfl⟩ | ⟨sp, rfl⟩⟩)
    · unfold validKey; rfl
    · unfold validKey; rfl
    · unfold validKey; rfl
    · rfl
    · rfl

/-- Whether the left operand is a member of `this` with a valid key (steps 4.c and 4.d). -/
def thisMember : Es → Bool
  | .member (.leaf t _) ps k _ => t == "ThisExpression" && validKey ps k
  | _ => false

theorem thisMember_iff (t : Es) : thisMember t = true ↔ ThisMemberTarget t := by
  unfold ThisMemberTarget
  constructor
  · intro h
    unfold thisMember at h
    split at h
    · rw [Bool.and_eq_true, beq_iff_eq, validKey_iff] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨_, _, _, _, rfl, h⟩
    · cases h
  · rintro ⟨_, _, _, _, rfl, h⟩
    simp [thisMember, (validKey_iff _ _).mpr h]

/-- IsValidStateRunePlacement(call) for a call with the ancestors `path`: the initializer of a
    declarator, the value of a class field that is neither static nor computed, or the right operand
    of `this.k = ...` in an expression statement of the body of a constructor. The initializer of a
    `{@const}` tag is a tree of its own, whose path is empty (state.placement.const-tag). -/
def stateOk : List PathStep → Bool
  | ⟨.declarator _ _ _, _ + 1⟩ :: _ => true
  | ⟨.field false _ [] _ _, _⟩ :: _ => true
  | ⟨.assign op t _ _, 1⟩ :: ⟨.node n _ _, _⟩ :: ⟨.func _ _ ps _ false _, j⟩ ::
      ⟨.method .constructor _ _ _ _ _, _⟩ :: _ =>
    op == "=" && thisMember t && n == "ExpressionStatement" && decide (ps.length ≤ j)
  | _ => false

/-- The valid positions of a state creation rune (sec-isvalidstateruneplacement), with the ancestors
    `path` of the call. -/
inductive StatePosition : List PathStep → Prop
  /-- step 2 -/
  | initializer {t : Es} {i : List Es} {sp : Span} {j : Nat} {rest : List PathStep} :
      StatePosition (⟨.declarator t i sp, j + 1⟩ :: rest)
  /-- step 3 -/
  | field {k : Key} {v : List Es} {sp : Span} {j : Nat} {rest : List PathStep} :
      StatePosition (⟨.field false k [] v sp, j⟩ :: rest)
  /-- step 4: the statement is in the body (the children after the parameters) of the function of a
      constructor -/
  | assignment {t v f : Es} {ks ps body ke : List Es} {nm : List Ident} {fk : FnKind} {k : Key}
      {st : Bool} {asp esp fsp msp : Span} {i j q : Nat} {rest : List PathStep} :
      ThisMemberTarget t → ps.length ≤ j →
      StatePosition (⟨.assign "=" t v asp, 1⟩ :: ⟨.node "ExpressionStatement" ks esp, i⟩ ::
        ⟨.func fk nm ps body false fsp, j⟩ :: ⟨.method .constructor st k ke f msp, q⟩ :: rest)

theorem stateOk_iff (path : List PathStep) : stateOk path = true ↔ StatePosition path := by
  constructor
  · intro h
    unfold stateOk at h
    split at h
    · exact .initializer
    · exact .field
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, thisMember_iff] at h
      obtain ⟨⟨⟨rfl, h1⟩, rfl⟩, h2⟩ := h
      exact .assignment h1 h2
    · cases h
  · intro h
    cases h with
    | initializer => rfl
    | field => rfl
    | assignment h1 h2 => simp [stateOk, (thisMember_iff _).mpr h1, h2]

/-- effect.placement: the call is the expression of an expression statement. -/
def effectOk : List PathStep → Bool
  | ⟨.node n _ _, _⟩ :: _ => n == "ExpressionStatement"
  | _ => false

/-- The placement errors of the runes of chapters 04 and 05: state.placement.invalid,
    derived.placement.invalid (`state_invalid_placement`), effect.placement. -/
def placement45 (r : Rune) (path : List PathStep) : List Code :=
  match r with
  | .state | .stateRaw | .derived | .derivedBy =>
    if stateOk path then [] else [.state_invalid_placement]
  | .effect | .effectPre => if effectOk path then [] else [.effect_invalid_placement]
  | _ => []

/-- `Misplaced45 r path k`: the clause of the rune `r` rejects a call at `path` with the code `k`. -/
inductive Misplaced45 : Rune → List PathStep → Code → Prop
  /-- state.placement.invalid, derived.placement.invalid -/
  | state {r : Rune} {path : List PathStep} :
      r = .state ∨ r = .stateRaw ∨ r = .derived ∨ r = .derivedBy → ¬ StatePosition path →
      Misplaced45 r path .state_invalid_placement
  /-- effect.placement -/
  | effect {r : Rune} {path : List PathStep} : r = .effect ∨ r = .effectPre →
      (¬ ∃ ks sp i rest, path = ⟨.node "ExpressionStatement" ks sp, i⟩ :: rest) →
      Misplaced45 r path .effect_invalid_placement

theorem effectOk_iff (path : List PathStep) : effectOk path = true ↔
    ∃ ks sp i rest, path = ⟨.node "ExpressionStatement" ks sp, i⟩ :: rest := by
  constructor
  · intro h
    unfold effectOk at h
    split at h
    · rw [beq_iff_eq] at h; subst h; exact ⟨_, _, _, _, rfl⟩
    · cases h
  · rintro ⟨_, _, _, _, rfl⟩; rfl

theorem mem_placement45 (r : Rune) (path : List PathStep) (k : Code) :
    k ∈ placement45 r path ↔ Misplaced45 r path k := by
  have hs : k ∈ (if stateOk path then [] else [Code.state_invalid_placement]) ↔
      ¬ StatePosition path ∧ k = .state_invalid_placement := by
    rw [← stateOk_iff]; split <;> simp_all
  have he : k ∈ (if effectOk path then [] else [Code.effect_invalid_placement]) ↔
      (¬ ∃ ks sp i rest, path = ⟨.node "ExpressionStatement" ks sp, i⟩ :: rest) ∧
        k = .effect_invalid_placement := by
    rw [← effectOk_iff]; split <;> simp_all
  constructor
  · intro h
    unfold placement45 at h
    split at h
    iterate 4 (· obtain ⟨h1, rfl⟩ := hs.mp h; exact .state (by simp) h1)
    iterate 2 (· obtain ⟨h1, rfl⟩ := he.mp h; exact .effect (by simp) h1)
    · cases h
  · intro h
    cases h with
    | state hr h =>
      rcases hr with rfl | rfl | rfl | rfl <;> exact hs.mpr ⟨h, rfl⟩
    | effect hr h => rcases hr with rfl | rfl <;> exact he.mpr ⟨h, rfl⟩

/-- The errors of one node: those of its arguments and of its placement when it is a call of a rune
    of chapter 04 or 05 (sec-rune-references: the identifier is a rune reference). -/
def callOf45 (env : PEnv) : Es × List PathStep → List Diagnostic
  | (.call f args _ _, path) =>
    match callee45 f with
    | some (r, n, s) =>
      if env.rune n s then (argCodes r args ++ placement45 r path).map (fun c => diag c s) else []
    | none => []
  | _ => []

/-- The errors of the calls of the runes of chapters 04 and 05. -/
def callDiags45 (env : PEnv) (gs : List PlacedGroup) : List Diagnostic :=
  gs.flatMap (fun g => (g.roots.flatMap (occ [])).flatMap (callOf45 env))

/-- A call of the rune `r` of chapter 04 or 05 occurs in the group `g` with the arguments `args` and
    the ancestors `path`, and the identifier at `s` is a rune reference. -/
def Call45 (env : PEnv) (g : PlacedGroup) (r : Rune) (s : Span) (args : List Es)
    (path : List PathStep) : Prop :=
  ∃ f o sp, At g.roots (.call f args o sp) path ∧ ∃ n, Callee45 f r n s ∧ env.rune n s = true

theorem mem_callDiags45 (env : PEnv) (gs : List PlacedGroup) (k : Code) (s : Span) :
    diag k s ∈ callDiags45 env gs ↔ ∃ g ∈ gs, ∃ r args path, Call45 env g r s args path ∧
      (k ∈ argCodes r args ∨ Misplaced45 r path k) := by
  unfold callDiags45
  simp only [List.mem_flatMap (l := gs)]
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨⟨x, path⟩, hx, h⟩ := List.mem_flatMap.mp h
    have hx := (mem_occs_iff _ _ _).mp hx
    unfold callOf45 at h
    split at h
    · rename_i heq
      cases heq
      split at h
      · rename_i hc
        split at h
        · rename_i hr
          obtain ⟨c, hcd, he⟩ := List.mem_map.mp h
          cases he
          rw [List.mem_append, mem_placement45] at hcd
          exact ⟨g, hg, _, _, path, ⟨_, _, _, hx, _, (callee45_iff _ _ _ _).mp hc, hr⟩, hcd⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨g, hg, r, args, path, ⟨f, o, sp, hx, n, hc, hr⟩, hcd⟩
    refine ⟨g, hg, List.mem_flatMap.mpr ⟨_, (mem_occs_iff _ _ _).mpr hx, ?_⟩⟩
    simp only [callOf45, (callee45_iff _ _ _ _).mpr hc, hr, ↓reduceIte]
    exact List.mem_map.mpr ⟨k, by rw [List.mem_append, mem_placement45]; exact hcd, rfl⟩

/-! ## All rune calls -/

/-- The errors of the rune calls (sec-runes-early-errors, sec-rune-placement and its siblings). -/
def callCode : Code → Bool
  | .rune_invalid_spread | .rune_invalid_arguments | .rune_invalid_arguments_length
  | .state_invalid_placement | .effect_invalid_placement | .props_duplicate
  | .props_invalid_placement | .props_id_invalid_placement | .bindable_invalid_location
  | .host_invalid_placement | .inspect_trace_invalid_placement | .inspect_trace_generator => true
  | _ => false

/-- The errors of the rune calls of the groups `gs`. -/
def runeCallDiags (env : PEnv) (gs : List PlacedGroup) : List Diagnostic :=
  callDiags45 env gs ++ Pkg06Props02.argDiags env gs ++ Pkg06Props01.placeDiags env gs ++
    (Pkg06Props02.dupDiags env gs .props ++ Pkg06Props02.dupDiags env gs .propsId)

/-- What the clauses of the runes reject about their calls. -/
inductive CallErr (env : PEnv) (gs : List PlacedGroup) : Code → Span → Prop
  /-- the arguments and the placement of the runes of chapters 04 and 05 -/
  | call45 {g : PlacedGroup} {r : Rune} {args : List Es} {path : List PathStep} {k : Code} {s : Span} :
      g ∈ gs → Call45 env g r s args path → k ∈ argCodes r args ∨ Misplaced45 r path k →
      CallErr env gs k s
  /-- the arguments of the runes of chapter 06 -/
  | args06 {g : PlacedGroup} {r : Rune} {args : List Es} {path : List PathStep} {k : Code} {s : Span} :
      g ∈ gs → Pkg06Props02.Call06 env g r s args path → k ∈ argCodes r args → CallErr env gs k s
  /-- the placement of the runes of chapter 06 -/
  | place06 {g : PlacedGroup} {r : Rune} {args : List Es} {path : List PathStep} {k : Code} {s : Span} :
      g ∈ gs → Pkg06Props01.RuneCall env g r s args path → Pkg06Props01.Considered r args →
      Pkg06Props01.placeCode env g.place r path = some k → CallErr env gs k s
  /-- props.early.duplicate, props.id.early.duplicate -/
  | duplicate {r : Rune} {s₀ s : Span} {args : List Es} : r = .props ∨ r = .propsId →
      Pkg06Props02.Before env gs r s₀ s args → args.any isSpreadArg = false →
      CallErr env gs .props_duplicate s

theorem mem_runeCallDiags (env : PEnv) (gs : List PlacedGroup) (k : Code) (s : Span) :
    diag k s ∈ runeCallDiags env gs ↔ CallErr env gs k s := by
  have dup : ∀ r, diag k s ∈ Pkg06Props02.dupDiags env gs r → k = .props_duplicate := by
    intro r h
    obtain ⟨_, _, h⟩ := List.mem_map.mp h
    cases h; rfl
  unfold runeCallDiags
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | (h | h))
    · obtain ⟨g, hg, r, args, path, h1, h2⟩ := (mem_callDiags45 _ _ _ _).mp h
      exact .call45 hg h1 h2
    · obtain ⟨g, hg, r, args, path, h1, h2⟩ := (Pkg06Props02.mem_argDiags _ _ _ _).mp h
      exact .args06 hg h1 h2
    · obtain ⟨g, hg, r, args, path, h1, h2, h3⟩ := (Pkg06Props01.mem_placeDiags _ _ _ _).mp h
      exact .place06 hg h1 h2 h3
    · obtain rfl := dup _ h
      obtain ⟨s₀, args, h1, h2⟩ := (Pkg06Props02.mem_dupDiags _ _ _ _).mp h
      exact .duplicate (.inl rfl) h1 h2
    · obtain rfl := dup _ h
      obtain ⟨s₀, args, h1, h2⟩ := (Pkg06Props02.mem_dupDiags _ _ _ _).mp h
      exact .duplicate (.inr rfl) h1 h2
  · intro h
    cases h with
    | call45 hg h1 h2 =>
      exact .inl (.inl (.inl ((mem_callDiags45 _ _ _ _).mpr ⟨_, hg, _, _, _, h1, h2⟩)))
    | args06 hg h1 h2 =>
      exact .inl (.inl (.inr ((Pkg06Props02.mem_argDiags _ _ _ _).mpr ⟨_, hg, _, _, _, h1, h2⟩)))
    | place06 hg h1 h2 h3 =>
      exact .inl (.inr ((Pkg06Props01.mem_placeDiags _ _ _ _).mpr ⟨_, hg, _, _, _, h1, h2, h3⟩))
    | duplicate hr h1 h2 =>
      rcases hr with rfl | rfl
      · exact .inr (.inl ((Pkg06Props02.mem_dupDiags _ _ _ _).mpr ⟨_, _, h1, h2⟩))
      · exact .inr (.inr ((Pkg06Props02.mem_dupDiags _ _ _ _).mpr ⟨_, _, h1, h2⟩))

end SvelteStatic.Pkg00Front12
