/-
  Annex D.5 (SvelteStatic), package 06-props-01: the theorems about the placement of the runes of
  chapter 06 (sec-props-rune-early-errors, sec-props-id-early-errors, sec-bindable-rune-early-errors,
  sec-host-rune-early-errors, sec-inspect-trace-early-errors), for `checkPlaced` and
  `checkModulePlaced` (`Pkg06Props01.lean`), which the command `check-placement` runs.

  Each requirement has an allowed position, stated on the ancestors of the call in the syntax tree
  (`PropsPosition`, `PropsIdPosition`, `BindablePosition`, `HostPosition`, `TracePosition`), and an
  equivalence: the code is reported for a call exactly when the call is not in the allowed position.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-placement).
-/
import SvelteStatic.Pkg06Props01

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## The occurrences are those of the tree -/

theorem At.trans {roots : List Es} {e x : Es} {path q : List PathStep} (h : At roots e path)
    (h2 : At [e] x q) : At roots x (q ++ path) := by
  induction h2 with
  | root hr => rw [List.mem_singleton.mp hr]; exact h
  | kid _ hk ih => exact .kid ih hk

theorem at_mono {roots roots' : List Es} (hs : ∀ r ∈ roots, r ∈ roots') {x : Es} {p : List PathStep}
    (h : At roots x p) : At roots' x p := by
  induction h with
  | root hr => exact .root (hs _ hr)
  | kid _ hk ih => exact .kid ih hk

theorem at_single {roots : List Es} {x : Es} {p : List PathStep} (h : At roots x p) :
    ∃ r ∈ roots, At [r] x p := by
  induction h with
  | root hr => exact ⟨_, hr, .root (List.mem_singleton_self _)⟩
  | kid _ hk ih => obtain ⟨r, hr, h⟩ := ih; exact ⟨r, hr, .kid h hk⟩

/-- A node of a tree is the root, or a node of one of the children of the root. -/
theorem at_top {e x : Es} {p : List PathStep} (h : At [e] x p) :
    (x = e ∧ p = []) ∨ ∃ i c q, (Unified.children e)[i]? = some c ∧ At [c] x q ∧ p = q ++ [⟨e, i⟩] := by
  induction h with
  | root hr => exact .inl ⟨List.mem_singleton.mp hr, rfl⟩
  | @kid p' x' i path hp hk ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨j, c, q, hj, hq, rfl⟩
    · exact ⟨i, x', [], hk, .root (List.mem_singleton_self _), rfl⟩
    · exact ⟨j, c, ⟨p', i⟩ :: q, hj, .kid hq hk, rfl⟩

theorem at_down {e c x : Es} {i : Nat} {q : List PathStep} (hc : (Unified.children e)[i]? = some c)
    (h : At [c] x q) : At [e] x (q ++ [⟨e, i⟩]) :=
  At.trans (.kid (.root (List.mem_singleton_self _)) hc) h

/-- **`occ` lists exactly the occurrences**: every node of the tree with its ancestors. -/
theorem mem_occ_iff (e : Es) : ∀ (path : List PathStep) (x : Es) (p : List PathStep),
    (x, p) ∈ occ path e ↔ ∃ q, At [e] x q ∧ p = q ++ path := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro path x p
    rw [occ, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (h | ⟨⟨⟨c, i⟩, hc⟩, _, h⟩)
      · cases h; exact ⟨[], .root (List.mem_singleton_self _), rfl⟩
      · have hm := List.fst_mem_of_mem_zipIdx hc
        obtain ⟨q, hq, rfl⟩ := (ih c (sizeOf_lt_of_mem_children hm) _ x p).mp h
        have hi : (Unified.children e)[i]? = some c := by
          rw [List.mem_zipIdx_iff_getElem?] at hc; exact hc
        exact ⟨q ++ [⟨e, i⟩], at_down hi hq, by simp⟩
    · rintro ⟨q, hq, rfl⟩
      rcases at_top hq with ⟨rfl, rfl⟩ | ⟨i, c, q', hc, hq', rfl⟩
      · exact .inl rfl
      · right
        have hz : (c, i) ∈ (Unified.children e).zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]; exact hc
        refine ⟨⟨(c, i), hz⟩, List.mem_attach _ _, ?_⟩
        exact (ih c (sizeOf_lt_of_mem_children (List.mem_of_getElem? hc)) _ x _).mpr
          ⟨q', hq', by simp⟩

theorem mem_occs_iff (roots : List Es) (x : Es) (p : List PathStep) :
    (x, p) ∈ roots.flatMap (occ []) ↔ At roots x p := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨q, hq, rfl⟩ := (mem_occ_iff r [] x p).mp h
    rw [List.append_nil]
    exact at_mono (fun y hy => by rw [List.mem_singleton.mp hy]; exact hr) hq
  · intro h
    obtain ⟨r, hr, h⟩ := at_single h
    exact ⟨r, hr, (mem_occ_iff r [] x p).mpr ⟨p, h, (List.append_nil _).symm⟩⟩

/-! ## Rune calls -/

/-- `Callee f r n s`: the callee `f` names the rune `r` of chapter 06 (sec-rune-names,
    sec-getrunename): the identifier `n` with span `s`, or a non-computed member of it. -/
inductive Callee : Es → Rune → String → Span → Prop
  | props (s : Span) : Callee (.ident "$props" s) .props "$props" s
  | propsId (s msp : Span) : Callee (.member (.ident "$props" s) [] (.name "id") msp) .propsId "$props" s
  | bindable (s : Span) : Callee (.ident "$bindable" s) .bindable "$bindable" s
  | host (s : Span) : Callee (.ident "$host" s) .host "$host" s
  | inspectTrace (s msp : Span) :
      Callee (.member (.ident "$inspect" s) [] (.name "trace") msp) .inspectTrace "$inspect" s

theorem calleeOf_iff (f : Es) (r : Rune) (n : String) (s : Span) :
    calleeOf f = some (r, n, s) ↔ Callee f r n s := by
  constructor
  · intro h
    unfold calleeOf at h
    split at h
    · split at h
      · rename_i hn; subst hn; cases h; exact .props _
      · split at h
        · rename_i hn; subst hn; cases h; exact .bindable _
        · split at h
          · rename_i hn; subst hn; cases h; exact .host _
          · cases h
    · split at h
      · rename_i hn; obtain ⟨rfl, rfl⟩ := hn; cases h; exact .propsId _ _
      · split at h
        · rename_i hn; obtain ⟨rfl, rfl⟩ := hn; cases h; exact .inspectTrace _ _
        · cases h
    · cases h
  · intro h
    cases h <;> simp (config := { decide := true }) [calleeOf]

/-- **A call of the rune `r`** in the group `g` of a component or module: the call occurs in the
    trees of the group with the ancestors `path`; its callee names the rune, with the base name at
    the span `s`, and that identifier is a rune reference (sec-rune-references). -/
structure RuneCall (env : PEnv) (g : PlacedGroup) (r : Rune) (s : Span) (args : List Es)
    (path : List PathStep) : Prop where
  occurs : ∃ f o sp, At g.roots (.call f args o sp) path ∧ ∃ n, Callee f r n s ∧ env.rune n s = true

/-- The calls whose placement is considered: no argument is a `SpreadElement`
    (`rune_invalid_spread` precedes, props.early.spread-precedence), and a `$host` call has no
    argument (`rune_invalid_arguments` precedes, host.early.arguments). -/
def Considered (r : Rune) (args : List Es) : Prop :=
  args.any isSpreadArg = false ∧ (r = .host → args = [])

theorem considered_nil (r : Rune) : Considered r [] := ⟨rfl, fun _ => rfl⟩

/-- The placement diagnostics are those of `placeCode` for the considered rune calls. -/
theorem mem_placeDiags (env : PEnv) (gs : List PlacedGroup) (cd : Code) (s : Span) :
    diag cd s ∈ placeDiags env gs ↔ ∃ g ∈ gs, ∃ r args path, RuneCall env g r s args path ∧
      Considered r args ∧ placeCode env g.place r path = some cd := by
  unfold placeDiags
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, ⟨x, path⟩, hx, h⟩
    have hx := (mem_occs_iff _ _ _).mp (List.mem_flatMap.mpr hx)
    unfold placeOf at h
    split at h
    · rename_i f args o sp p heq
      cases heq
      split at h
      · rename_i r n s' hc
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hcond
          cases hp : placeCode env g.place r path with
          | none => rw [hp] at h; cases h
          | some c =>
            rw [hp] at h
            cases h
            refine ⟨g, hg, r, args, path, ⟨f, o, sp, hx, n, (calleeOf_iff _ _ _ _).mp hc, hcond.1.1⟩,
              ⟨hcond.1.2, fun hr => ?_⟩, hp⟩
            subst hr
            rcases hcond.2 with h | h
            · exact absurd h (by decide)
            · cases args <;> simp_all
        · cases h
      · cases h
    · cases h
  · rintro ⟨g, hg, r, args, path, ⟨f, o, sp, hx, n, hc, hr⟩, ⟨hs, hh⟩, hp⟩
    obtain ⟨rt, hrt, hrx⟩ := List.mem_flatMap.mp ((mem_occs_iff _ _ _).mpr hx)
    refine ⟨g, hg, _, ⟨rt, hrt, hrx⟩, ?_⟩
    have hcond : (env.rune n s && !args.any isSpreadArg && !(r == .host && !args.isEmpty)) = true := by
      rw [hr, hs]
      by_cases h : r = .host
      · rw [hh h]; simp
      · have : (r == .host) = false := by cases r <;> first | rfl | exact absurd rfl h
        rw [this]; rfl
    simp only [placeOf, (calleeOf_iff _ _ _ _).mpr hc, hcond, ↓reduceIte, hp, Option.map_some]

/-- A placement code of `checkPlaced` is one of `placeDiags`. -/
theorem mem_checkPlaced (u : UInput) (c : Component) (cd : Code) (s : Span)
    (h : isPlacementCode cd = true) :
    UDiag.ofBase (diag cd s) ∈ checkPlaced u c ↔ diag cd s ∈ placeDiags (compEnv u c) u.groups := by
  unfold checkPlaced
  rw [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨-, h'⟩ | ⟨d, hd, he⟩)
    · simp [UDiag.ofBase, diag, isPlacementU, h] at h'
    · obtain ⟨c', s'⟩ := d; cases he; exact hd
  · intro h'; exact .inr ⟨_, h', rfl⟩

/-- A placement code of `checkModulePlaced`, when the compile options are valid, is one of
    `placeDiags`. -/
theorem mem_checkModulePlaced (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (cd : Code)
    (s : Span) (h : isPlacementCode cd = true) :
    UDiag.ofBase (diag cd s) ∈ checkModulePlaced m side co filtered ↔
      diag cd s ∈ placeDiags (moduleEnv m.roots side) [moduleGroup m] := by
  unfold checkModulePlaced
  rw [hv, List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨-, h'⟩ | ⟨d, hd, he⟩)
    · simp [UDiag.ofBase, diag, isPlacementU, h] at h'
    · obtain ⟨c', s'⟩ := d; cases he; exact hd
  · intro h'; exact .inr ⟨_, h', rfl⟩

/-- Every other diagnostic of the unified check is kept, and no other is added. -/
theorem checkPlaced_other (u : UInput) (c : Component) (d : UDiag) (h : isPlacementU d.code = false) :
    d ∈ checkPlaced u c ↔ d ∈ checkUnifiedFull u c := by
  unfold checkPlaced
  rw [List.mem_append, List.mem_filter, List.mem_map]
  constructor
  · rintro (⟨h', -⟩ | ⟨d', hd, rfl⟩)
    · exact h'
    · exfalso
      obtain ⟨c', s'⟩ := d'
      obtain ⟨g, _, r, _, path, _, _, hp⟩ := (mem_placeDiags _ _ _ _).mp hd
      have : isPlacementCode c' = true := by
        unfold placeCode at hp
        split at hp <;> (repeat' split at hp) <;> first | (cases hp; rfl) | cases hp
      simp [UDiag.ofBase, isPlacementU, this] at h
  · intro h'; exact .inl ⟨h', by simp [h]⟩

/-! ## The allowed positions, on the syntax tree -/

/-- **The allowed position of `$props()`** (props.early.placement): in the instance script, the
    initializer of a `VariableDeclarator` (a child after its target) whose innermost enclosing scope
    is the instance scope (no scope between, sec-scope-tree). -/
def PropsPosition (p : Es.Place) (path : List PathStep) : Prop :=
  p = .instanceScript ∧ ∃ t i dsp j rest, path = ⟨.declarator t i dsp, j + 1⟩ :: rest ∧
    chainOf rest = []

/-- **The allowed position of `$props.id()`** (props.id.early.placement): that of `$props()`, and the
    target of the declarator is a `BindingIdentifier`. -/
def PropsIdPosition (p : Es.Place) (path : List PathStep) : Prop :=
  p = .instanceScript ∧ ∃ n nsp i dsp j rest, path = ⟨.declarator (.ident n nsp) i dsp, j + 1⟩ :: rest ∧
    chainOf rest = []

/-- **The allowed position of `$bindable()`** (bindable.early.location): the default value of an
    `AssignmentPattern` that is the value of a property of an `ObjectPattern` that is the target of
    a `VariableDeclarator` whose initializer is a `$props()` rune call. -/
def BindablePosition (env : PEnv) (path : List PathStep) : Prop :=
  ∃ t v asp ke w psp ps osp k pat s args o csp dsp rest,
    path = ⟨.defaultVal t v asp, 1⟩ :: ⟨.property ke w psp, ke.length⟩ :: ⟨.objectPat ps osp, k⟩ ::
      ⟨.declarator pat [.call (.ident "$props" s) args o csp] dsp, 0⟩ :: rest ∧
    env.rune "$props" s = true

/-- **The allowed position of `$host()`** (host.early.placement): anywhere in the instance script (also in
    a reactive statement) or in the template of a component compiled as a custom element; nowhere in a module script or in a
    Svelte module. -/
def HostPosition (env : PEnv) (p : Es.Place) : Prop :=
  (p = .instanceScript ∨ p = .template ∨ p = .reactiveStatement) ∧ env.ce = true

/-- **The allowed position of `$inspect.trace()`** (inspect.trace.early.placement): the expression of
    an `ExpressionStatement` that is the first statement of the block body of a function (a
    declaration, an expression, also of a method, or an arrow function) with the span `fsp`. -/
def TracePosition (path : List PathStep) (fsp : Span) : Prop :=
  ∃ ks esp m k nm ps body rest, path = ⟨.node "ExpressionStatement" ks esp, m⟩ ::
    ⟨.func k nm ps body false fsp, ps.length⟩ :: rest

theorem place_beq {a b : Es.Place} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem propsOk_iff (p : Es.Place) (path : List PathStep) :
    propsOk p path = true ↔ PropsPosition p path := by
  constructor
  · intro h
    unfold propsOk at h
    split at h
    · rw [Bool.and_eq_true, place_beq, List.isEmpty_iff] at h
      exact ⟨h.1, _, _, _, _, _, rfl, h.2⟩
    · cases h
  · rintro ⟨rfl, t, i, dsp, j, rest, rfl, h⟩
    simp only [propsOk, h]; rfl

theorem propsIdOk_iff (p : Es.Place) (path : List PathStep) :
    (propsOk p path && targetIsIdent path) = true ↔ PropsIdPosition p path := by
  rw [Bool.and_eq_true, propsOk_iff]
  constructor
  · rintro ⟨⟨rfl, t, i, dsp, j, rest, rfl, h⟩, ht⟩
    cases t with
    | ident n nsp => exact ⟨rfl, n, nsp, i, dsp, j, rest, rfl, h⟩
    | _ => simp [targetIsIdent] at ht
  · rintro ⟨rfl, n, nsp, i, dsp, j, rest, rfl, h⟩
    exact ⟨⟨rfl, _, _, _, _, _, rfl, h⟩, rfl⟩

theorem bindableOk_iff (env : PEnv) (path : List PathStep) :
    bindableOk env path = true ↔ BindablePosition env path := by
  constructor
  · intro h
    unfold bindableOk at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hr⟩
    · cases h
  · rintro ⟨t, v, asp, ke, w, psp, ps, osp, k, pat, s, args, o, csp, dsp, rest, rfl, hr⟩
    simp [bindableOk, hr]

theorem traceFn_iff (path : List PathStep) (fsp : Span) :
    traceFn path = some fsp ↔ TracePosition path fsp := by
  constructor
  · intro h
    unfold traceFn at h
    split at h
    · split at h
      · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases h
        exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      · cases h
    · cases h
  · rintro ⟨ks, esp, m, k, nm, ps, body, rest, rfl⟩
    simp [traceFn]

/-! ## `placeCode` is the rule of each requirement -/

theorem ite_none_some {b : Prop} [Decidable b] {c d : Code} :
    (if b then none else some c) = some d ↔ ¬b ∧ d = c := by
  split <;> simp_all [eq_comm]

theorem placeCode_props (env : PEnv) (p : Es.Place) (path : List PathStep) (cd : Code) :
    placeCode env p .props path = some cd ↔
      ¬PropsPosition p path ∧ cd = .props_invalid_placement := by
  simp only [placeCode, ite_none_some, propsOk_iff]

theorem placeCode_propsId (env : PEnv) (p : Es.Place) (path : List PathStep) (cd : Code) :
    placeCode env p .propsId path = some cd ↔
      ¬PropsIdPosition p path ∧ cd = .props_id_invalid_placement := by
  simp only [placeCode, ite_none_some, propsIdOk_iff]

theorem placeCode_bindable (env : PEnv) (p : Es.Place) (path : List PathStep) (cd : Code) :
    placeCode env p .bindable path = some cd ↔
      ¬BindablePosition env path ∧ cd = .bindable_invalid_location := by
  simp only [placeCode, ite_none_some, bindableOk_iff]

theorem placeCode_host (env : PEnv) (p : Es.Place) (path : List PathStep) (cd : Code) :
    placeCode env p .host path = some cd ↔ ¬HostPosition env p ∧ cd = .host_invalid_placement := by
  simp only [placeCode, HostPosition]
  cases p <;> cases h : env.ce <;> simp (config := { decide := true }) [eq_comm]

theorem placeCode_trace (env : PEnv) (p : Es.Place) (path : List PathStep) (cd : Code) :
    placeCode env p .inspectTrace path = some cd ↔
      ((¬∃ fsp, TracePosition path fsp) ∧ cd = .inspect_trace_invalid_placement) ∨
        ∃ fsp, TracePosition path fsp ∧ fsp ∈ env.gens ∧ cd = .inspect_trace_generator := by
  simp only [placeCode, ← traceFn_iff]
  cases h : traceFn path with
  | none => simp [eq_comm]
  | some f => simp [eq_comm]

/-- The runes other than the five of this package have no placement code here. -/
theorem callee_rune {f : Es} {r : Rune} {n : String} {s : Span} (h : Callee f r n s) :
    r = .props ∨ r = .propsId ∨ r = .bindable ∨ r = .host ∨ r = .inspectTrace := by
  cases h <;> simp

/-- Each placement code belongs to one rune. -/
theorem code_rune {env : PEnv} {p : Es.Place} {r : Rune} {path : List PathStep} {cd : Code}
    (h : placeCode env p r path = some cd) :
    (cd = .props_invalid_placement ↔ r = .props) ∧
      (cd = .props_id_invalid_placement ↔ r = .propsId) ∧
      (cd = .bindable_invalid_location ↔ r = .bindable) ∧ (cd = .host_invalid_placement ↔ r = .host) ∧
      (cd = .inspect_trace_invalid_placement ∨ cd = .inspect_trace_generator ↔ r = .inspectTrace) := by
  cases r with
  | props => rw [((placeCode_props _ _ _ _).mp h).2]; simp
  | propsId => rw [((placeCode_propsId _ _ _ _).mp h).2]; simp
  | bindable => rw [((placeCode_bindable _ _ _ _).mp h).2]; simp
  | host => rw [((placeCode_host _ _ _ _).mp h).2]; simp
  | inspectTrace =>
    rcases (placeCode_trace _ _ _ _).mp h with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;> simp
  | _ => simp [placeCode] at h

/-! ## The requirements, by span, for the checks as a whole -/

/-- The placement rules for one kind of rune: a code is reported at `s` exactly when a considered
    call of that rune at `s` is not in the allowed position. -/
theorem reported_iff (env : PEnv) (gs : List PlacedGroup) (r : Rune) (cd : Code) (s : Span)
    (hr : ∀ p r' path, placeCode env p r' path = some cd → r' = r) :
    diag cd s ∈ placeDiags env gs ↔ ∃ g ∈ gs, ∃ args path, RuneCall env g r s args path ∧
      Considered r args ∧ placeCode env g.place r path = some cd := by
  rw [mem_placeDiags]
  constructor
  · rintro ⟨g, hg, r', args, path, hc, hs, hp⟩
    cases hr _ _ _ hp
    exact ⟨g, hg, args, path, hc, hs, hp⟩
  · rintro ⟨g, hg, args, path, hc, hs, hp⟩
    exact ⟨g, hg, r, args, path, hc, hs, hp⟩

/-- **props.early.placement**, for a component: `props_invalid_placement` is reported at `s` exactly
    when a `$props()` call whose name is at `s`, anywhere in the scripts and in the template, is not
    the initializer of a `VariableDeclarator` in the instance script whose innermost enclosing scope
    is the instance scope. -/
theorem props_placement (u : UInput) (c : Component) (s : Span) :
    UDiag.ofBase (diag .props_invalid_placement s) ∈ checkPlaced u c ↔
      ∃ g ∈ u.groups, ∃ args path, RuneCall (compEnv u c) g .props s args path ∧
        args.any isSpreadArg = false ∧ ¬PropsPosition g.place path := by
  rw [mem_checkPlaced _ _ _ _ rfl,
    reported_iff _ _ .props _ _ (fun _ _ _ h => (code_rune h).1.mp rfl)]
  simp only [placeCode_props, and_true, Considered, reduceCtorEq, false_imp_iff]

/-- **props.early.placement**, for a Svelte module: every `$props()` call is reported. -/
theorem props_placement_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    UDiag.ofBase (diag .props_invalid_placement s) ∈ checkModulePlaced m side co filtered ↔
      ∃ args path, RuneCall (moduleEnv m.roots side) (moduleGroup m) .props s args path ∧
        args.any isSpreadArg = false := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ rfl,
    reported_iff _ _ .props _ _ (fun _ _ _ h => (code_rune h).1.mp rfl)]
  simp [placeCode_props, Considered, PropsPosition, moduleGroup]

/-- **props.id.early.placement**, for a component: `props_id_invalid_placement` is reported at `s`
    exactly when a `$props.id()` call whose name is at `s` is not the initializer of a
    `VariableDeclarator` in the instance script whose target is a `BindingIdentifier` and whose
    innermost enclosing scope is the instance scope. -/
theorem propsId_placement (u : UInput) (c : Component) (s : Span) :
    UDiag.ofBase (diag .props_id_invalid_placement s) ∈ checkPlaced u c ↔
      ∃ g ∈ u.groups, ∃ args path, RuneCall (compEnv u c) g .propsId s args path ∧
        args.any isSpreadArg = false ∧ ¬PropsIdPosition g.place path := by
  rw [mem_checkPlaced _ _ _ _ rfl,
    reported_iff _ _ .propsId _ _ (fun _ _ _ h => (code_rune h).2.1.mp rfl)]
  simp only [placeCode_propsId, and_true, Considered, reduceCtorEq, false_imp_iff]

/-- **props.id.early.placement**, for a Svelte module: every `$props.id()` call is reported. -/
theorem propsId_placement_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    UDiag.ofBase (diag .props_id_invalid_placement s) ∈ checkModulePlaced m side co filtered ↔
      ∃ args path, RuneCall (moduleEnv m.roots side) (moduleGroup m) .propsId s args path ∧
        args.any isSpreadArg = false := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ rfl,
    reported_iff _ _ .propsId _ _ (fun _ _ _ h => (code_rune h).2.1.mp rfl)]
  simp [placeCode_propsId, Considered, PropsIdPosition, moduleGroup]

/-- **bindable.early.location**, for a component: `bindable_invalid_location` is reported at `s`
    exactly when a `$bindable()` call whose name is at `s` is not in the position of
    `BindablePosition`: the parent an `AssignmentPattern` (of which it is the default value) whose
    parent is a property of an `ObjectPattern` that is the target of a `VariableDeclarator` whose
    initializer is a `$props()` call. -/
theorem bindable_location (u : UInput) (c : Component) (s : Span) :
    UDiag.ofBase (diag .bindable_invalid_location s) ∈ checkPlaced u c ↔
      ∃ g ∈ u.groups, ∃ args path, RuneCall (compEnv u c) g .bindable s args path ∧
        args.any isSpreadArg = false ∧ ¬BindablePosition (compEnv u c) path := by
  rw [mem_checkPlaced _ _ _ _ rfl,
    reported_iff _ _ .bindable _ _ (fun _ _ _ h => (code_rune h).2.2.1.mp rfl)]
  simp only [placeCode_bindable, and_true, Considered, reduceCtorEq, false_imp_iff]

/-- **bindable.early.location**, for a Svelte module: the same condition. -/
theorem bindable_location_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    UDiag.ofBase (diag .bindable_invalid_location s) ∈ checkModulePlaced m side co filtered ↔
      ∃ args path, RuneCall (moduleEnv m.roots side) (moduleGroup m) .bindable s args path ∧
        args.any isSpreadArg = false ∧ ¬BindablePosition (moduleEnv m.roots side) path := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ rfl,
    reported_iff _ _ .bindable _ _ (fun _ _ _ h => (code_rune h).2.2.1.mp rfl)]
  simp [placeCode_bindable, Considered]

/-- **host.early.placement**, for a component: `host_invalid_placement` is reported at `s` exactly
    when a `$host()` call (without arguments, host.early.arguments) whose name is at `s` is in the
    module script, or the component is not compiled as a custom element (`isCE_iff`). -/
theorem host_placement (u : UInput) (c : Component) (hp : ∀ g ∈ u.groups, g.place ≠ .svelteModule)
    (s : Span) :
    UDiag.ofBase (diag .host_invalid_placement s) ∈ checkPlaced u c ↔
      ∃ g ∈ u.groups, ∃ path, RuneCall (compEnv u c) g .host s [] path ∧
        (g.place = .moduleScript ∨ isCE (xctx u c) = false) := by
  rw [mem_checkPlaced _ _ _ _ rfl,
    reported_iff _ _ .host _ _ (fun _ _ _ h => (code_rune h).2.2.2.1.mp rfl)]
  have key : ∀ g ∈ u.groups, (¬HostPosition (compEnv u c) g.place ↔
      (g.place = .moduleScript ∨ isCE (xctx u c) = false)) := by
    intro g hg
    have := hp g hg
    unfold HostPosition
    cases hpl : g.place <;> simp_all [compEnv]
  constructor
  · rintro ⟨g, hg, args, path, hc, hs, h⟩
    cases hs.2 rfl
    exact ⟨g, hg, path, hc, (key g hg).mp ((placeCode_host _ _ _ _).mp h).1⟩
  · rintro ⟨g, hg, path, hc, h⟩
    exact ⟨g, hg, [], path, hc, considered_nil _, (placeCode_host _ _ _ _).mpr ⟨(key g hg).mpr h, rfl⟩⟩

/-- **host.early.placement**, for a Svelte module: every `$host()` call (without arguments) is
    reported. -/
theorem host_placement_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    UDiag.ofBase (diag .host_invalid_placement s) ∈ checkModulePlaced m side co filtered ↔
      ∃ path, RuneCall (moduleEnv m.roots side) (moduleGroup m) .host s [] path := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ rfl,
    reported_iff _ _ .host _ _ (fun _ _ _ h => (code_rune h).2.2.2.1.mp rfl)]
  constructor
  · rintro ⟨g, hg, args, path, hc, hs, -⟩
    cases hs.2 rfl
    rw [List.mem_singleton.mp hg] at hc
    exact ⟨path, hc⟩
  · rintro ⟨path, hc⟩
    refine ⟨_, List.mem_singleton_self _, [], path, hc, considered_nil _,
      (placeCode_host _ _ _ _).mpr ⟨?_, rfl⟩⟩
    simp [HostPosition, moduleGroup]

/-- **inspect.trace.early.placement**, for a component: `inspect_trace_invalid_placement` is reported
    at `s` exactly when an `$inspect.trace()` call whose name is at `s`, in the module script, the
    instance script or a template expression, is not the expression of an `ExpressionStatement` that
    is the first statement of the block body of a function. -/
theorem trace_placement (u : UInput) (c : Component) (s : Span) :
    UDiag.ofBase (diag .inspect_trace_invalid_placement s) ∈ checkPlaced u c ↔
      ∃ g ∈ u.groups, ∃ args path, RuneCall (compEnv u c) g .inspectTrace s args path ∧
        args.any isSpreadArg = false ∧ ¬∃ fsp, TracePosition path fsp := by
  rw [mem_checkPlaced _ _ _ _ rfl,
    reported_iff _ _ .inspectTrace _ _ (fun _ _ _ h => (code_rune h).2.2.2.2.mp (.inl rfl))]
  simp only [placeCode_trace, and_true, Considered, reduceCtorEq, false_imp_iff, and_false,
    exists_const, or_false]

/-- **inspect.trace.early.placement**, for a Svelte module: the same condition. -/
theorem trace_placement_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    UDiag.ofBase (diag .inspect_trace_invalid_placement s) ∈ checkModulePlaced m side co filtered ↔
      ∃ args path, RuneCall (moduleEnv m.roots side) (moduleGroup m) .inspectTrace s args path ∧
        args.any isSpreadArg = false ∧ ¬∃ fsp, TracePosition path fsp := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ rfl,
    reported_iff _ _ .inspectTrace _ _ (fun _ _ _ h => (code_rune h).2.2.2.2.mp (.inl rfl))]
  simp [placeCode_trace, Considered]

/-- **inspect.trace.early.generator**, for a component: `inspect_trace_generator` is reported at `s`
    exactly when an `$inspect.trace()` call whose name is at `s` is the first statement of the block
    body of a generator function. No compile option occurs in the condition, so it is the same in
    development and in production mode (`placement_dev`). -/
theorem trace_generator (u : UInput) (c : Component) (s : Span) :
    UDiag.ofBase (diag .inspect_trace_generator s) ∈ checkPlaced u c ↔
      ∃ g ∈ u.groups, ∃ args path, RuneCall (compEnv u c) g .inspectTrace s args path ∧
        args.any isSpreadArg = false ∧ ∃ fsp, TracePosition path fsp ∧ fsp ∈ u.side.generators := by
  rw [mem_checkPlaced _ _ _ _ rfl,
    reported_iff _ _ .inspectTrace _ _ (fun _ _ _ h => (code_rune h).2.2.2.2.mp (.inr rfl))]
  simp only [placeCode_trace, and_true, Considered, reduceCtorEq, false_imp_iff, and_false,
    false_or, compEnv]

/-- **inspect.trace.early.generator**, for a Svelte module: the same condition. -/
theorem trace_generator_module (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    UDiag.ofBase (diag .inspect_trace_generator s) ∈ checkModulePlaced m side co filtered ↔
      ∃ args path, RuneCall (moduleEnv m.roots side) (moduleGroup m) .inspectTrace s args path ∧
        args.any isSpreadArg = false ∧ ∃ fsp, TracePosition path fsp ∧ fsp ∈ side.generators := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ rfl,
    reported_iff _ _ .inspectTrace _ _ (fun _ _ _ h => (code_rune h).2.2.2.2.mp (.inr rfl))]
  simp [placeCode_trace, Considered, moduleEnv]

end SvelteStatic.Pkg06Props01
