/-
  Annex D.5 (SvelteStatic), package 04-state-02: the diagnostics at a rune call of `$state`,
  `$state.raw`, `$state.snapshot` or `$state.eager`, for every occurrence of a call in every
  program that `check` accepts as input (state.placement.valid, state.placement.invalid,
  state.placement.const-tag, state.placement.optional-call, state.placement.constructor-return,
  state.snapshot.anywhere, state.eager.anywhere).
-/
import SvelteStatic.Pkg04State02

namespace SvelteStatic.Pkg04State02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-- The callee of a call of the rune `r`, with the span `s` of the identifier `$state`
    (GetRuneName, sec-getrunename), for the four runes of the package. -/
def StateRuneCallee (r : Rune) (s : Span) (callee : Es) : Prop :=
  match r with
  | .state => callee = .ident "$state" s
  | .stateRaw => ∃ ms, callee = .member (.ident "$state" s) [] (.name "raw") ms
  | .stateSnapshot => ∃ ms, callee = .member (.ident "$state" s) [] (.name "snapshot") ms
  | .stateEager => ∃ ms, callee = .member (.ident "$state" s) [] (.name "eager") ms
  | _ => False

/-- **A rune call** `call` of `r`, optional or not (`o`), with the arguments `args`, that occurs in
    the fragment `f` of the program with the ancestors `anc`, the parent first (sec-rune-references,
    sec-getrunename): the callee is the keypath of `r`, and the identifier at its root is a rune
    reference. -/
structure StateCall (p : Prog) (f : Frag) (r : Rune) (s : Span) (call : Es) (args : List Es)
    (o : Bool) (anc : List Es) : Prop where
  occ : Occ p f call anc
  shape : ∃ callee cs, call = .call callee args o cs ∧ StateRuneCallee r s callee
  rune : p.runeAt s = true

/-- The four runes of the package (sec-rune-names). -/
def Four (r : Rune) : Prop :=
  r = .state ∨ r = .stateRaw ∨ r = .stateSnapshot ∨ r = .stateEager

/-- The steps from `$state` to the call of the rune. (sec-getrunename) -/
def stateSteps : Rune → List RefStep
  | .stateRaw => [.member "raw"]
  | .stateSnapshot => [.member "snapshot"]
  | .stateEager => [.member "eager"]
  | _ => []

theorem StateRuneCallee.four {r : Rune} {s : Span} {c : Es} (h : StateRuneCallee r s c) :
    Four r := by
  cases r <;> simp_all [StateRuneCallee, Four]

theorem ofName_four :
    Rune.ofName? "$state" = some .state ∧ Rune.ofName? "$state.raw" = some .stateRaw ∧
    Rune.ofName? "$state.snapshot" = some .stateSnapshot ∧
    Rune.ofName? "$state.eager" = some .stateEager := by decide

theorem preds_four {r : Rune} (h : Four r) : Ctx.spreadPrecedes r = false ∧
    (r == Rune.host) = false ∧ Ctx.noArguments r = false ∧ (r != Rune.inspect) = true := by
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-- The codes of a call of one of the four runes (sec-runes-early-errors): the spread check, the
    number of arguments, and the placement. -/
theorem codes_four {r : Rune} (h : Four r) (par : SParent) (spr : List Bool) (o i : Bool)
    (st : List RefStep) :
    modKeypathCodes par "$state" (stateSteps r ++ .callee spr o i :: st) =
      (if spr.any id then [Code.rune_invalid_spread] else []) ++
      (if !Ctx.argsAllowed r spr.length then [Code.rune_invalid_arguments_length] else []) ++
      (modPlacement r (if st.isEmpty then par else .other)).toList := by
  obtain ⟨h1, h2, h3, h4⟩ := ofName_four
  obtain ⟨p1, p2, p3, p4⟩ := preds_four h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [modKeypathCodes, modCallCodes, stateSteps, h1, h2, h3, h4, p1, p2, p3, p4]

/-- **Every rune call has one site**, whose steps are the keypath and the call, and whose parent
    marker is exact (sec-getrunename). -/
theorem StateCall.site {p : Prog} {f : Frag} {r : Rune} {s : Span} {call : Es} {args anc : List Es}
    {o : Bool} (hw : p.ok = true) (h : StateCall p f r s call args o anc) :
    ∃ (par : SParent) (c : Es.Ctx) (o i : Bool) (st : List RefStep),
      ⟨"$state", s, c, stateSteps r ++ .callee (args.map isSpreadArg) o i :: st, par⟩ ∈ p.sites ∧
      Mark (par.here st) call anc := by
  obtain ⟨callee, cs, rfl, hc⟩ := h.shape
  obtain ⟨Q, hQ, hsub, hinv⟩ := reach hw h.occ (.inr (by simp))
  cases Q with
  | decl k c e => obtain ⟨_, _, _, h1⟩ := hinv.2.2.2; simp_all [PPos.e]
  | node m st par c e =>
    simp only [PPos.e] at hQ
    subst hQ
    have hm : m ≠ .decl := by
      rintro rfl
      have := hinv.1
      simp [PPos.mode, PPos.e, wf] at this
    refine ⟨par, c, o, false, st, mem_sites.mpr ⟨f, h.occ.1, hsub ?_⟩, hinv.2.2.2 hm⟩
    show _ ∈ sw m st par c (.call callee args o cs)
    rcases hc.four with rfl | rfl | rfl | rfl <;> simp only [StateRuneCallee] at hc <;>
      first
        | (subst hc; cases m <;> first | exact absurd rfl hm | simp [sw, stateSteps])
        | (obtain ⟨ms, rfl⟩ := hc
           cases m <;> first
             | exact absurd rfl hm
             | simp [sw, stateSteps, memberStep])

/-- The codes of the early errors of `$state` at a site (sec-runes-early-errors). -/
theorem mem_stateDiags {p : Prog} (hw : p.ok = true) {r : SiteRef} (hr : r ∈ p.sites)
    (hn : r.name = "$state") (hi : p.isRune r = true) (c : UCode) :
    ⟨c, r.sp⟩ ∈ stateDiags p ↔
      ∃ k, c = .base k ∧ k ∈ modKeypathCodes r.parent r.name r.steps := by
  simp only [stateDiags, List.mem_flatMap]
  constructor
  · rintro ⟨r', hr', h⟩
    split at h
    · obtain ⟨k, hk, he⟩ := List.mem_map.mp h
      simp only [UDiag.mk.injEq] at he
      obtain ⟨rfl, hs⟩ := he
      have := site_unique hw hr' hr hs
      subst this
      exact ⟨k, rfl, hk⟩
    · cases h
  · rintro ⟨k, rfl, hk⟩
    refine ⟨r, hr, ?_⟩
    rw [ite_eq_left (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hn, hi⟩)]
    exact List.mem_map.mpr ⟨k, hk, rfl⟩

/-- A rune reference is not an exported name (sec-source-positions). -/
theorem rune_not_exported {p : Prog} (hw : p.ok = true) {r : SiteRef} (hr : r ∈ p.sites)
    (hi : p.isRune r = true) : r.sp ∉ p.exports.map (·.1) := by
  simp only [Prog.isRune, Bool.and_eq_true] at hi
  simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
  have := hw.2 r hr
  rw [hi.1.1] at this
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
  intro h
  rw [spanIn_iff.mpr (List.mem_append_left _ h)] at this
  cases this

theorem mem_exportDiags {p : Prog} {s : Span} {c : UCode} : ⟨c, s⟩ ∈ exportDiags p ↔
    c = .base .state_invalid_export ∧ ∃ d, (s, some d) ∈ p.exports ∧
      isStateInit p d.init = true ∧ isReassigned p d = true := by
  simp only [exportDiags, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s', d⟩, h1, h2⟩
    dsimp only at h2
    split at h2
    · rename_i h3
      cases h2
      cases d with
      | none => cases h3
      | some d =>
        simp only [Option.any_some, Bool.and_eq_true] at h3
        exact ⟨rfl, d, h1, h3⟩
    · cases h2
  · rintro ⟨rfl, d, h1, h2, h3⟩
    exact ⟨_, h1, by simp [h2, h3]⟩

theorem mem_diags {p : Prog} {s : Span} {c : UCode} : ⟨c, s⟩ ∈ diags p ↔
    ⟨c, s⟩ ∈ p.diags ∨ ⟨c, s⟩ ∈ stateDiags p ∨ ⟨c, s⟩ ∈ exportDiags p := by
  simp only [diags, List.mem_append, or_assoc]

/-- **The diagnostics at a rune call** of the four runes (sec-runes-early-errors): with the exact
    parent marker `par` of the call, they are those of the spread check, of the number of
    arguments, and of the placement, and nothing else is reported at the call. -/
theorem StateCall.diags {p : Prog} {f : Frag} {r : Rune} {s : Span} {call : Es}
    {args anc : List Es} {o : Bool} {ds : List UDiag} (hok : check p = .ok ds)
    (h : StateCall p f r s call args o anc) :
    ∃ par : SParent, Mark par call anc ∧ ∀ c, ⟨c, s⟩ ∈ ds ↔
      (c = .base .rune_invalid_spread ∧ ∃ a ∈ args, isSpreadArg a = true) ∨
      (c = .base .rune_invalid_arguments_length ∧ Ctx.argsAllowed r args.length = false) ∨
      (∃ k, c = .base k ∧ modPlacement r par = some k) := by
  obtain ⟨hw, _, rfl⟩ := ok_of_check hok
  obtain ⟨par, c, o', i, st, hr, hm⟩ := h.site hw
  obtain ⟨callee, _, _, hc⟩ := h.shape
  have hf := hc.four
  refine ⟨par.here st, hm, fun k => ?_⟩
  have hi := runeAt_site hw hr h.rune
  have h0 : ⟨k, s⟩ ∉ p.diags := by
    intro hd
    have h1 := (other_diags_rune hw hr hi k).mp hd
    obtain ⟨r', hr', h2⟩ := List.mem_flatMap.mp h1
    split at h2
    · rename_i hn
      obtain ⟨_, _, h3⟩ := List.mem_map.mp h2
      simp only [UDiag.mk.injEq] at h3
      obtain rfl := site_unique hw hr' hr h3.2
      simp at hn
    · cases h2
  have hx : ⟨k, s⟩ ∉ exportDiags p := fun hd => by
    obtain ⟨_, d, h1, _⟩ := mem_exportDiags.mp hd
    exact rune_not_exported hw hr hi (List.mem_map.mpr ⟨_, h1, rfl⟩)
  rw [mem_diags]
  simp only [h0, hx, false_or, or_false]
  rw [mem_stateDiags hw hr rfl hi]
  simp only [codes_four hf, here_eq, List.mem_append, Option.mem_toList]
  constructor
  · rintro ⟨k, rfl, (h | h) | h⟩
    · split at h
      · rename_i ha; simp_all
      · cases h
    · split at h
      · rename_i ha; simp_all
      · cases h
    · exact .inr (.inr ⟨k, rfl, h⟩)
  · rintro (⟨rfl, a, ha, hs⟩ | ⟨rfl, ha⟩ | ⟨k, rfl, hk⟩)
    · refine ⟨_, rfl, .inl (.inl ?_)⟩
      rw [ite_eq_left (by simp only [List.any_map, List.any_eq_true]; exact ⟨a, ha, hs⟩)]; simp
    · exact ⟨_, rfl, .inl (.inr (by simp [ha]))⟩
    · exact ⟨_, rfl, .inr hk⟩

/-! ## The requirements -/

variable {p : Prog} {f : Frag} {r : Rune} {s : Span} {call : Es} {args anc : List Es}
  {o : Bool} {ds : List UDiag}

/-- **[state.placement.invalid].** For every rune call of `$state` or `$state.raw` in a Svelte
    module or a component, wherever it occurs: `state_invalid_placement` is reported at the call if
    and only if IsValidStateRunePlacement is false for it, read on the syntax tree
    (`ValidStatePlacement`, sec-isvalidstateruneplacement). -/
theorem placement_iff (hok : check p = .ok ds) (h : StateCall p f r s call args o anc)
    (hr : r = .state ∨ r = .stateRaw) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds ↔ ¬ ValidStatePlacement call anc := by
  obtain ⟨par, hm, hd⟩ := h.diags hok
  obtain ⟨_, _, rfl, hc⟩ := h.shape
  rw [hd, ← hm.1]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨k, h1, h2⟩)
    · cases h1
    · cases h1
    · cases h1
      rcases hr with rfl | rfl <;> simp only [modPlacement] at h2 <;> split at h2 <;> simp_all
  · intro hv
    refine .inr (.inr ⟨_, rfl, ?_⟩)
    rcases hr with rfl | rfl <;> simp [modPlacement, hv]

/-- **[state.placement.valid].** Every rune call of `$state` or `$state.raw` for which
    IsValidStateRunePlacement is true, with at most one argument, which is not a spread, is
    accepted: nothing is reported at the call. -/
theorem placement_valid (hok : check p = .ok ds) (h : StateCall p f r s call args o anc)
    (hr : r = .state ∨ r = .stateRaw) (hv : ValidStatePlacement call anc)
    (hl : args.length ≤ 1) (ha : ∀ a ∈ args, isSpreadArg a = false) (c : UCode) :
    ⟨c, s⟩ ∉ ds := by
  obtain ⟨par, hm, hd⟩ := h.diags hok
  obtain ⟨_, _, rfl, hc⟩ := h.shape
  rw [hd]
  have hv := hm.1.mpr hv
  rintro (⟨_, b, hb, h1⟩ | ⟨_, h1⟩ | ⟨k, _, h2⟩)
  · rw [ha b hb] at h1; cases h1
  · rcases hr with rfl | rfl <;> simp [Ctx.argsAllowed] at h1 <;> omega
  · rcases hr with rfl | rfl <;> simp [modPlacement, hv] at h2

/-- **[state.placement.valid]**, declarations: the initializer of a declarator is accepted for every
    kind of declaration (`let`, `const`, `var`), every binding target (an identifier or a
    destructuring pattern), and wherever the declaration is (`rest`: at the top level, in a nested
    function, a block, a class static block, the head of a `for` statement, a declaration tag or a
    function of the template). -/
theorem placement_declaration {t : Es} {i rest : List Es} {dsp : Span} (hok : check p = .ok ds)
    (h : StateCall p f r s call args o (.declarator t i dsp :: rest))
    (hr : r = .state ∨ r = .stateRaw) (hi : call ∈ i)
    (hl : args.length ≤ 1) (ha : ∀ a ∈ args, isSpreadArg a = false) (c : UCode) :
    ⟨c, s⟩ ∉ ds :=
  placement_valid hok h hr hi hl ha c

/-! ### Parents -/

/-- The parent of an occurrence has it as a child (sec-isvalidstateruneplacement step 1). -/
theorem under_parent {e x : Es} {l m : List Es} (h : Under e l x m) :
    (m = l ∧ x = e) ∨ ∃ a m', m = a :: m' ∧ x ∈ Es.children a ∧ Unified.Sub a e := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @kid e y x l m hy _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨a, m', rfl, h1, h2⟩
    · exact .inr ⟨e, l, rfl, hy, .refl _⟩
    · exact .inr ⟨a, m', rfl, h1, .child (by rw [children_eq]; exact hy) h2⟩

/-- An occurrence is the root of its fragment, or its parent is a node of the program that has it
    as a child. (sec-isvalidstateruneplacement step 1) -/
theorem occ_parent {x : Es} (h : Occ p f x anc) :
    (anc = [] ∧ x = f.root) ∨ ∃ a rest, anc = a :: rest ∧ x ∈ Es.children a ∧ a ∈ p.nodes := by
  rcases under_parent h.2 with h1 | ⟨a, m', h1, h2, h3⟩
  · exact .inl h1
  · exact .inr ⟨a, m', h1, h2,
      (Unified.mem_nodesL_iff _ _).mpr ⟨_, List.mem_map.mpr ⟨f, h.1, rfl⟩, h3⟩⟩

/-- The parent of an optional call is a `ChainExpression`, or the call is inside the chain: it is
    the object of a member access or the callee of a call (sec-getrunename). -/
theorem optional_parent (hc : okChains p = true) (h : Occ p f call anc)
    (ho : isOptionalCall call = true) : ∃ rest,
      (∃ ks sp, anc = .node "ChainExpression" ks sp :: rest) ∨
      (∃ pr k sp, anc = .member call pr k sp :: rest) ∨
      (∃ as o sp, anc = .call call as o sp :: rest) := by
  simp only [okChains, Bool.and_eq_true, List.all_eq_true] at hc
  rcases occ_parent h with ⟨_, rfl⟩ | ⟨a, rest, rfl, h1, h2⟩
  · have := hc.1.2 f h.1; simp [ho] at this
  · refine ⟨rest, ?_⟩
    have hn : call ∉ outsideChain a := fun hm => by
      have := hc.1.1 a h2 call hm; simp [ho] at this
    unfold outsideChain at hn
    split at hn
    · simp only [Es.children, List.mem_cons] at h1
      rcases h1 with rfl | h1
      · exact .inr (.inr ⟨_, _, _, rfl⟩)
      · exact absurd h1 hn
    · simp only [Es.children, List.mem_cons] at h1
      rcases h1 with rfl | h1
      · exact .inr (.inl ⟨_, _, _, rfl⟩)
      · exact absurd h1 hn
    · exact .inl ⟨_, _, rfl⟩
    · exact absurd h1 hn

/-- **[state.placement.optional-call].** For every optional rune call `$state?.(...)` or
    `$state.raw?.(...)`, wherever it occurs and whatever its arguments are: its parent is a
    `ChainExpression`, or a member access or call of the same chain, and
    `state_invalid_placement` is reported at it. -/
theorem optional_invalid (hok : check p = .ok ds) (h : StateCall p f r s call args true anc)
    (hr : r = .state ∨ r = .stateRaw) : ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement_iff hok h hr]
  obtain ⟨_, hc, _⟩ := ok_of_check hok
  obtain ⟨_, _, he, _⟩ := h.shape
  obtain ⟨rest, h1⟩ := optional_parent hc h.occ (by rw [he]; rfl)
  rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [ValidStatePlacement]

/-- **[state.placement.constructor-return].** For every rune call of `$state` or `$state.raw` that is
    the right operand of an assignment `=` to a member of `this`: `state_invalid_placement` is
    reported if and only if the assignment is not the expression of an expression statement of the
    body of a constructor. -/
theorem constructor_iff {op : String} {t : Es} {asp : Span} {rest : List Es}
    (hok : check p = .ok ds)
    (h : StateCall p f r s call args o (.assign op t call asp :: rest))
    (hr : r = .state ∨ r = .stateRaw) (hop : op = "=") (ht : ThisMemberTarget t) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds ↔
      ¬ ∃ ks esp rest', rest = .node "ExpressionStatement" ks esp :: rest' ∧
        .assign op t call asp ∈ ks ∧ CtorBodyStmt (.node "ExpressionStatement" ks esp) rest' := by
  rw [placement_iff hok h hr]
  subst hop
  simp [ValidStatePlacement, ht]

/-- **[state.placement.constructor-return]**, the error: whatever the operator and the member are,
    when the parent `y` of the assignment is not an `ExpressionStatement` (a `ReturnStatement`, a
    `SequenceExpression`, the test of an `if` statement, ...), or is one that is not a statement of
    the body of a constructor, the call is rejected. -/
theorem constructor_operand {op : String} {t y : Es} {asp : Span} {rest : List Es}
    (hok : check p = .ok ds)
    (h : StateCall p f r s call args o (.assign op t call asp :: y :: rest))
    (hr : r = .state ∨ r = .stateRaw)
    (hy : (∀ ks esp, y ≠ .node "ExpressionStatement" ks esp) ∨ ¬ CtorBodyStmt y rest) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  rw [placement_iff hok h hr]
  rintro ⟨_, _, _, ks, esp, rest', h1, _, h2⟩
  cases h1
  rcases hy with hy | hy
  · exact hy _ _ rfl
  · exact hy h2

/-- **[state.snapshot.anywhere], [state.eager.anywhere].** Every rune call of `$state.snapshot` or
    `$state.eager` with one argument that is not a spread is accepted at every occurrence in every
    fragment of a Svelte module or a component: nothing is reported at the call, whatever its
    ancestors `anc` are. -/
theorem anywhere (hok : check p = .ok ds) {a : Es} (h : StateCall p f r s call [a] o anc)
    (hr : r = .stateSnapshot ∨ r = .stateEager) (ha : isSpreadArg a = false) (c : UCode) :
    ⟨c, s⟩ ∉ ds := by
  obtain ⟨par, _, hd⟩ := h.diags hok
  rw [hd]
  rintro (⟨_, b, hb, h1⟩ | ⟨_, h1⟩ | ⟨k, _, h2⟩)
  · simp_all
  · rcases hr with rfl | rfl <;> simp [Ctx.argsAllowed] at h1
  · rcases hr with rfl | rfl <;> simp [modPlacement] at h2

/-- At a call of `$state.snapshot` or `$state.eager` with any arguments, only the rules about its
    arguments apply: the diagnostics do not depend on the position. (state.snapshot.anywhere,
    state.eager.anywhere, sec-runes-early-errors) -/
theorem anywhere_iff (hok : check p = .ok ds) (h : StateCall p f r s call args o anc)
    (hr : r = .stateSnapshot ∨ r = .stateEager) (c : UCode) :
    ⟨c, s⟩ ∈ ds ↔ (c = .base .rune_invalid_spread ∧ ∃ a ∈ args, isSpreadArg a = true) ∨
      (c = .base .rune_invalid_arguments_length ∧ args.length ≠ 1) := by
  obtain ⟨par, _, hd⟩ := h.diags hok
  rw [hd]
  rcases hr with rfl | rfl <;> simp [Ctx.argsAllowed, modPlacement]

/-! ## TypeScript and components -/

/-- A rune call in a program with TypeScript syntax is, erased, a rune call of the erased program
    (ts.erase.static). -/
theorem stateCall_erase {callee : Es} {cs : Span} (h : Occ p f (.call callee args o cs) anc)
    (hc : StateRuneCallee r s (Pkg05DerivedEffects01.erase callee))
    (hrune : p.erase.runeAt s = true) :
    StateCall p.erase { f with root := Pkg05DerivedEffects01.erase f.root } r s
      (Pkg05DerivedEffects01.erase (.call callee args o cs))
      (args.map Pkg05DerivedEffects01.erase) o (eraseAnc anc) :=
  ⟨h.erase, ⟨_, cs, by simp [Pkg05DerivedEffects01.erase, eraseL_eq], hc⟩, hrune⟩

/-- **[state.placement.invalid]** with TypeScript syntax: IsValidStateRunePlacement is read "after
    removal of TypeScript-only syntax" (sec-state-placement), on the ancestors that are not
    wrappers. -/
theorem placement_ts_iff {callee : Es} {cs : Span} (hok : checkTs p = .ok ds)
    (h : Occ p f (.call callee args o cs) anc)
    (hc : StateRuneCallee r s (Pkg05DerivedEffects01.erase callee))
    (hrune : p.erase.runeAt s = true) (hr : r = .state ∨ r = .stateRaw) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds ↔
      ¬ ValidStatePlacement (Pkg05DerivedEffects01.erase (.call callee args o cs)) (eraseAnc anc) :=
  placement_iff hok (stateCall_erase h hc hrune) hr

variable {tree : Js → List Es} {opt : Option Bool} {c : Component}

/-- **[state.placement.const-tag].** When the initializer of a `{@const}` tag, anywhere in the
    template of a component, is (without TypeScript wrappers) a rune call of `$state` or
    `$state.raw`, `state_invalid_placement` is reported at it. -/
theorem const_tag_invalid {t : ConstTag} {x callee : Es} {args : List Es} {s cs : Span}
    (h : NodeIn c.fragment (.constTag t)) (hx : x ∈ tree t.init)
    (he : Pkg05DerivedEffects01.erase x = .call callee args o cs) (hc : StateRuneCallee r s callee)
    (hr : r = .state ∨ r = .stateRaw)
    (hrune : (componentProg tree opt c).erase.runeAt s = true)
    (hok : checkTs (componentProg tree opt c) = .ok ds) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  have hf := erase_frag (p := componentProg tree opt c)
    (f := ⟨x, .constInit, .template, ctxOf templateTop ch⟩)
    (h (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  exact (placement_iff hok ⟨⟨hf, .refl _ _⟩, ⟨callee, cs, he, hc⟩, hrune⟩ hr).mpr
    (by simp [ValidStatePlacement])

/-- **[state.placement.const-tag]**, the optional forms `{@const x = $state?.(0)}`: the initializer is
    a `ChainExpression` around the call. -/
theorem const_tag_optional_invalid {t : ConstTag} {x callee : Es} {args : List Es} {s cs csp : Span}
    (h : NodeIn c.fragment (.constTag t)) (hx : x ∈ tree t.init)
    (he : Pkg05DerivedEffects01.erase x =
      .node "ChainExpression" [.call callee args true cs] csp) (hc : StateRuneCallee r s callee)
    (hr : r = .state ∨ r = .stateRaw)
    (hrune : (componentProg tree opt c).erase.runeAt s = true)
    (hok : checkTs (componentProg tree opt c) = .ok ds) :
    ⟨.base .state_invalid_placement, s⟩ ∈ ds := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  have hf := erase_frag (p := componentProg tree opt c)
    (f := ⟨x, .constInit, .template, ctxOf templateTop ch⟩)
    (h (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  exact optional_invalid hok ⟨⟨hf, by
    simp only [he]; exact .kid (List.mem_singleton_self _) (.refl _ _)⟩,
    ⟨callee, cs, rfl, hc⟩, hrune⟩ hr

/-- **[state.snapshot.anywhere], [state.eager.anywhere]** in the template: a call anywhere inside a
    JavaScript fragment `g` of any node `n` of the template (an expression tag, an attribute value, a
    directive, the expression of a block, a tag, a function in any of them), at any depth of the
    template, is accepted. -/
theorem anywhere_template {n : Node} {callee a : Es} {cs : Span} (h : NodeIn c.fragment n)
    (hok : checkTs (componentProg tree opt c) = .ok ds)
    (hr : r = .stateSnapshot ∨ r = .stateEager)
    (hc : StateRuneCallee r s (Pkg05DerivedEffects01.erase callee))
    (ha : isSpreadArg (Pkg05DerivedEffects01.erase a) = false)
    (hrune : (componentProg tree opt c).erase.runeAt s = true) :
    ∃ ch, ∀ g ∈ ownFrags tree ch n, Under g.root [] (.call callee [a] o cs) anc →
      ∀ k, ⟨k, s⟩ ∉ ds := by
  obtain ⟨ch, h⟩ := node_frags (tree := tree) (opt := opt) h
  exact ⟨ch, fun g hg hu k =>
    anywhere hok (stateCall_erase (p := componentProg tree opt c) ⟨h hg, hu⟩ hc hrune) hr ha k⟩

end SvelteStatic.Pkg04State02
