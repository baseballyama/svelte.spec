/-
  Annex D.5 (SvelteStatic), package 06-props-02: the calls of the runes of chapter 06 in the syntax
  trees, and what `checkCalls` and `checkModuleCalls` (`Pkg06Props02.lean`) report for them.

  `Checked D env gs` collects what the two checks have in common; `component_checked` and
  `module_checked` prove it for them. The requirements are stated in `Pkg06Props02Reqs.lean`.
-/
import SvelteStatic.Pkg06Props02

namespace SvelteStatic.Pkg06Props02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg06Props01
open scoped List

/-! ## The calls -/

/-- `Callee06 f r n s`: the callee `f` names the rune `r` of chapter 06 (sec-rune-names,
    sec-getrunename), with the base name `n` at the span `s`. -/
inductive Callee06 : Es → Rune → String → Span → Prop
  | base {f : Es} {r : Rune} {n : String} {s : Span} : Callee f r n s → Callee06 f r n s
  | inspect (s : Span) : Callee06 (.ident "$inspect" s) .inspect "$inspect" s
  | inspectWith (s : Span) (as : List Es) (o : Bool) (csp msp : Span) :
      Callee06 (.member (.call (.ident "$inspect" s) as o csp) [] (.name "with") msp)
        .inspectWith "$inspect" s

theorem calleeOf06_iff (f : Es) (r : Rune) (n : String) (s : Span) :
    calleeOf06 f = some (r, n, s) ↔ Callee06 f r n s := by
  constructor
  · intro h
    unfold calleeOf06 at h
    split at h
    · split at h
      · rename_i hn; subst hn; cases h; exact .inspect _
      · exact .base ((calleeOf_iff _ _ _ _).mp h)
    · split at h
      · rename_i hn; obtain ⟨rfl, rfl⟩ := hn; cases h; exact .inspectWith _ _ _ _ _
      · cases h
    · exact .base ((calleeOf_iff _ _ _ _).mp h)
  · intro h
    cases h with
    | base h => cases h <;> simp (config := { decide := true }) [calleeOf06, calleeOf]
    | inspect | inspectWith => simp [calleeOf06]

/-- **A call of the rune `r` of chapter 06** in the group `g`: the call occurs in the trees of the
    group with the ancestors `path`, its callee names the rune with the base name at `s`, and that
    identifier is a rune reference (sec-rune-references). -/
structure Call06 (env : PEnv) (g : PlacedGroup) (r : Rune) (s : Span) (args : List Es)
    (path : List PathStep) : Prop where
  occurs : ∃ f o sp, At g.roots (.call f args o sp) path ∧ ∃ n, Callee06 f r n s ∧ env.rune n s = true

/-- The rune calls of package 06-props-01 are calls of chapter 06. -/
theorem of_runeCall {env : PEnv} {g : PlacedGroup} {r : Rune} {s : Span} {args : List Es}
    {path : List PathStep} (h : RuneCall env g r s args path) : Call06 env g r s args path := by
  obtain ⟨f, o, sp, h1, n, h2, h3⟩ := h
  exact ⟨f, o, sp, h1, n, .base h2, h3⟩

theorem mem_callsOf (env : PEnv) (gs : List PlacedGroup) (r : Rune) (s : Span) (args : List Es) :
    (s, args) ∈ callsOf env gs r ↔ ∃ g ∈ gs, ∃ path, Call06 env g r s args path := by
  unfold callsOf
  simp only [List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, ⟨x, path⟩, hx, h⟩
    have hx := (mem_occs_iff _ _ _).mp (List.mem_flatMap.mpr hx)
    unfold callAt at h
    split at h
    · rename_i heq
      cases heq
      split at h
      · rename_i hc
        split at h
        · rename_i hr
          obtain ⟨rfl, hr⟩ := hr
          cases h
          exact ⟨g, hg, path, _, _, _, hx, _, (calleeOf06_iff _ _ _ _).mp hc, hr⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨g, hg, path, f, o, sp, hx, n, hc, hr⟩
    obtain ⟨rt, hrt, hrx⟩ := List.mem_flatMap.mp ((mem_occs_iff _ _ _).mpr hx)
    exact ⟨g, hg, _, ⟨rt, hrt, hrx⟩, by simp [callAt, (calleeOf06_iff _ _ _ _).mpr hc, hr]⟩

theorem mem_argDiags (env : PEnv) (gs : List PlacedGroup) (cd : Code) (s : Span) :
    diag cd s ∈ argDiags env gs ↔
      ∃ g ∈ gs, ∃ r args path, Call06 env g r s args path ∧ cd ∈ argCodes r args := by
  unfold argDiags
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, ⟨x, path⟩, hx, h⟩
    have hx := (mem_occs_iff _ _ _).mp (List.mem_flatMap.mpr hx)
    unfold argOf at h
    split at h
    · rename_i heq
      cases heq
      split at h
      · rename_i hc
        split at h
        · rename_i hr
          obtain ⟨c, hcd, he⟩ := List.mem_map.mp h
          cases he
          exact ⟨g, hg, _, _, path, ⟨_, _, _, hx, _, (calleeOf06_iff _ _ _ _).mp hc, hr⟩, hcd⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨g, hg, r, args, path, ⟨f, o, sp, hx, n, hc, hr⟩, hcd⟩
    obtain ⟨rt, hrt, hrx⟩ := List.mem_flatMap.mp ((mem_occs_iff _ _ _).mpr hx)
    refine ⟨g, hg, _, ⟨rt, hrt, hrx⟩, ?_⟩
    simp only [argOf, (calleeOf06_iff _ _ _ _).mpr hc, hr, ↓reduceIte]
    exact List.mem_map.mpr ⟨cd, hcd, rfl⟩

theorem callee06_rune {f : Es} {r : Rune} {n : String} {s : Span} (h : Callee06 f r n s) :
    r ∈ runes06 := by
  cases h with
  | base h => cases h <;> simp [runes06]
  | inspect | inspectWith => simp [runes06]

theorem Call06.mem_spans {env : PEnv} {gs : List PlacedGroup} {g : PlacedGroup} (hg : g ∈ gs)
    {r : Rune} {s : Span} {args : List Es} {path : List PathStep} (h : Call06 env g r s args path) :
    s ∈ callSpans env gs := by
  obtain ⟨f, o, sp, h1, n, h2, h3⟩ := h
  exact List.mem_flatMap.mpr ⟨r, callee06_rune h2, List.mem_map.mpr ⟨(s, args),
    (mem_callsOf _ _ _ _ _).mpr ⟨g, hg, path, f, o, sp, h1, n, h2, h3⟩, rfl⟩⟩

/-! ## One name, one call -/

/-- The steps from a callee of `Callee06` down to the identifier. -/
def inner : Es → List PathStep
  | .member (.call (.ident n s) as o csp) c k msp =>
    [⟨.call (.ident n s) as o csp, 0⟩, ⟨.member (.call (.ident n s) as o csp) c k msp, 0⟩]
  | .member o c k msp => [⟨.member o c k msp, 0⟩]
  | _ => []

theorem ident_at {roots : List Es} {f : Es} {args : List Es} {o : Bool} {sp : Span}
    {path : List PathStep} (h : At roots (.call f args o sp) path) {r : Rune} {n : String} {s : Span}
    (hc : Callee06 f r n s) : At roots (.ident n s) (inner f ++ ⟨.call f args o sp, 0⟩ :: path) := by
  have h0 : At roots f (⟨.call f args o sp, 0⟩ :: path) := .kid h rfl
  cases hc with
  | base hc =>
    cases hc with
    | props | bindable | host => exact h0
    | propsId | inspectTrace => exact .kid h0 rfl
  | inspect => exact h0
  | inspectWith => exact .kid (.kid h0 rfl) rfl

/-- In well-formed trees (`TreesWF`) an identifier with a given span occurs at one place. -/
theorem ident_unique {gs : List PlacedGroup} (hwf : TreesWF (toGroups gs)) {g g' : PlacedGroup}
    (hg : g ∈ gs) (hg' : g' ∈ gs) {n n' : String} {s : Span} {p p' : List PathStep}
    (h : At g.roots (.ident n s) p) (h' : At g'.roots (.ident n' s) p') : g = g' ∧ n = n' ∧ p = p' := by
  obtain ⟨t, ht, hit⟩ := at_single h
  obtain ⟨t', ht', hit'⟩ := at_single h'
  have hnd : (gs.flatMap (fun g => nameSpansL g.roots)).Nodup := by
    have := hwf.1
    rwa [toGroups, List.flatMap_map] at this
  have hs : ∀ {g : PlacedGroup} {t : Es}, t ∈ g.roots → s ∈ nameSpans t → s ∈ nameSpansL g.roots :=
    fun ht hs => by rw [nameSpansL_eq]; exact List.mem_flatMap.mpr ⟨_, ht, hs⟩
  have hgg := flatMap_same hnd hg hg' (hs ht (at_name hit)) (hs ht' (at_name hit'))
  subst hgg
  have hnd := flatMap_part hnd hg
  rw [nameSpansL_eq] at hnd
  have htt := flatMap_same hnd ht ht' (at_name hit) (at_name hit')
  subst htt
  obtain ⟨h1, h2⟩ := at_ident_unique t (flatMap_part hnd ht) hit hit'
  exact ⟨rfl, h1, h2⟩

/-- `WithCall path as`: the parent of the node is the member `with`, and that is the callee of a call
    with the arguments `as` (inspect.with.early.arguments). -/
def WithCall (path : List PathStep) (as : List Es) : Prop :=
  ∃ c msp o sp rest, path = ⟨.member c [] (.name "with") msp, 0⟩ ::
    ⟨.call (.member c [] (.name "with") msp) as o sp, 0⟩ :: rest

/-- **A name belongs to one rune call**, except that the name of `$inspect(...).with(...)` belongs to
    the inner call of `$inspect` and to the call of `with`. -/
theorem call06_unique {env : PEnv} {gs : List PlacedGroup} (hwf : TreesWF (toGroups gs))
    {g g' : PlacedGroup} (hg : g ∈ gs) (hg' : g' ∈ gs) {r r' : Rune} {s : Span}
    {args args' : List Es} {path path' : List PathStep} (h : Call06 env g r s args path)
    (h' : Call06 env g' r' s args' path') :
    g = g' ∧ ((r = r' ∧ args = args' ∧ path = path') ∨
      (r = .inspect ∧ r' = .inspectWith ∧ WithCall path args') ∨
      (r = .inspectWith ∧ r' = .inspect ∧ WithCall path' args)) := by
  obtain ⟨f, o, sp, hf, n, hc, -⟩ := h
  obtain ⟨f', o', sp', hf', n', hc', -⟩ := h'
  obtain ⟨rfl, hn, hp⟩ := ident_unique hwf hg hg' (ident_at hf hc) (ident_at hf' hc')
  refine ⟨rfl, ?_⟩
  cases hc with
  | base hc =>
    cases hc' with
    | base hc' => cases hc <;> cases hc' <;> simp_all [inner]
    | inspect | inspectWith => cases hc <;> simp_all [inner]
  | inspect =>
    cases hc' with
    | base hc' => cases hc' <;> simp_all [inner]
    | inspect => simp_all [inner]
    | inspectWith =>
      simp only [inner, List.nil_append, List.cons_append, List.cons.injEq] at hp
      exact .inr (.inl ⟨rfl, rfl, _, _, _, _, _, hp.2⟩)
  | inspectWith =>
    cases hc' with
    | base hc' => cases hc' <;> simp_all [inner]
    | inspect =>
      simp only [inner, List.nil_append, List.cons_append, List.cons.injEq] at hp
      exact .inr (.inr ⟨rfl, rfl, _, _, _, _, _, hp.2.symm⟩)
    | inspectWith => simp_all [inner]

/-- The call of `with` around the inner call of `$inspect`. -/
theorem with_of_inner {env : PEnv} {g : PlacedGroup} {s : Span} {args as : List Es}
    {path : List PathStep} (h : Call06 env g .inspect s args path) (hw : WithCall path as) :
    ∃ path', Call06 env g .inspectWith s as path' := by
  obtain ⟨f, o, sp, hf, n, hc, hr⟩ := h
  obtain ⟨c, msp, o', sp', rest, rfl⟩ := hw
  cases hc with
  | base hc => cases hc
  | inspect =>
    cases hf with
    | kid h1 k1 => cases h1 with
      | kid h2 k2 =>
        simp only [Unified.children, List.getElem?_cons_zero, Option.some.injEq] at k1
        subst k1
        exact ⟨rest, _, _, _, h2, _, .inspectWith s args o sp msp, hr⟩

/-- The inner call of `$inspect(as).with(args)`. -/
theorem inner_of_with {env : PEnv} {g : PlacedGroup} {s : Span} {args as : List Es}
    {o o' : Bool} {csp msp sp : Span} {path : List PathStep}
    (h : At g.roots (.call (.member (.call (.ident "$inspect" s) as o csp) [] (.name "with") msp)
      args o' sp) path) (hr : env.rune "$inspect" s = true) :
    ∃ path', Call06 env g .inspect s as path' ∧ WithCall path' args :=
  ⟨_, ⟨_, _, _, .kid (.kid h rfl) (i := 0) rfl, _, .inspect s, hr⟩, _, _, _, _, _, rfl⟩

/-! ## The calls of one rune in document order -/

theorem attach_flatMap {α β : Type} (l : List α) (F : α → List β) :
    l.attach.flatMap (fun x => F x.1) = l.flatMap F := by
  rw [← List.flatMap_map, List.attach_map_subtype_val]

theorem occ_eq (path : List PathStep) (e : Es) : occ path e =
    (e, path) :: (Unified.children e).zipIdx.flatMap (fun p => occ (⟨e, p.2⟩ :: path) p.1) := by
  rw [occ]
  congr 1
  exact attach_flatMap _ (fun (p : Es × Nat) => occ (⟨e, p.2⟩ :: path) p.1)

theorem occ_ident (path : List PathStep) (n : String) (s : Span) :
    occ path (.ident n s) = [(.ident n s, path)] := by
  rw [occ_eq]; rfl

theorem zip_sub {F : Nat → Es → List Span} {G : Es → List Span} : ∀ (l : List Es) (k : Nat),
    (∀ x ∈ l, ∀ i, F i x <+ G x) → (l.zipIdx k).flatMap (fun p => F p.2 p.1) <+ l.flatMap G
  | [], _, _ => by simp
  | x :: l, k, h => by
    simp only [List.zipIdx_cons, List.flatMap_cons]
    exact (h x (List.mem_cons_self ..) k).append
      (zip_sub l (k + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- The names of the calls of `$props()` (or of `$props.id()`) of a tree are name occurrences of the
    tree, each once and in the same order. -/
theorem calls_sub (env : PEnv) {r : Rune} (hr : r = .props ∨ r = .propsId) (e : Es) :
    ∀ path, ((occ path e).filterMap (callAt env r)).map (·.1) <+ nameSpans e := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro path
    have kids : ∀ (l : List Es) (k : Nat), (∀ x ∈ l, x ∈ Unified.children e) →
        (((l.zipIdx k).flatMap (fun p => occ (⟨e, p.2⟩ :: path) p.1)).filterMap (callAt env r)).map
          (·.1) <+ l.flatMap nameSpans := by
      intro l k hl
      rw [List.filterMap_flatMap, List.map_flatMap]
      exact zip_sub (F := fun i x => ((occ (⟨e, i⟩ :: path) x).filterMap (callAt env r)).map (·.1)) l k
        (fun x hx i => ih x (sizeOf_lt_of_mem_children (hl x hx)) _)
    rw [occ_eq, List.filterMap_cons]
    split
    · by_cases hid : ∃ n s, e = .ident n s
      · obtain ⟨n, s, rfl⟩ := hid
        simp [Unified.children]
      · obtain ⟨own, ho⟩ := nameSpans_children e (fun n s h => hid ⟨n, s, h⟩)
        rw [ho]
        exact (kids _ 0 (fun _ h => h)).trans (List.sublist_append_right _ _)
    · rename_i b hb
      unfold callAt at hb
      split at hb
      · rename_i f args o sp p heq
        cases heq
        split at hb
        · rename_i r' n s hc
          split at hb
          · rename_i hcond
            obtain ⟨rfl, -⟩ := hcond
            cases hb
            have hc := (calleeOf06_iff _ _ _ _).mp hc
            have hf : ∀ q, (occ q f).filterMap (callAt env r') = [] := by
              intro q
              cases hc with
              | base hc =>
                cases hc <;> (rw [occ_eq]; simp [Unified.children, occ_ident, callAt])
              | inspect | inspectWith => simp at hr
            have hs : nameSpans f = [s] := by
              cases hc with
              | base hc => cases hc <;> simp [nameSpans, nameSpansL]
              | inspect | inspectWith => simp at hr
            have := kids args 1 (fun x hx => List.mem_cons_of_mem _ hx)
            simp only [Unified.children, List.zipIdx_cons, List.flatMap_cons, List.filterMap_append,
              hf, List.nil_append, List.map_cons, nameSpans, hs, nameSpansL_eq, List.cons_append]
            exact this.cons_cons _
          · cases hb
        · cases hb
      · cases hb

/-- In well-formed trees the calls of `$props()`, and those of `$props.id()`, have distinct names. -/
theorem callsOf_nodup {env : PEnv} {gs : List PlacedGroup} (hwf : TreesWF (toGroups gs)) {r : Rune}
    (hr : r = .props ∨ r = .propsId) : ((callsOf env gs r).map (·.1)).Nodup := by
  have hnd : (gs.flatMap (fun g => nameSpansL g.roots)).Nodup := by
    have := hwf.1
    rwa [toGroups, List.flatMap_map] at this
  refine List.Sublist.nodup ?_ hnd
  unfold callsOf
  rw [List.map_flatMap]
  clear hnd hwf
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    rw [nameSpansL_eq, List.filterMap_flatMap, List.map_flatMap]
    generalize g.roots = l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.flatMap_cons]
      exact (calls_sub env hr x []).append ih

/-- `Before env gs r s₀ s args`: the component has two calls of the rune `r`, one with its name at
    `s₀` and after it in document order one with its name at `s` and the arguments `args`. -/
def Before (env : PEnv) (gs : List PlacedGroup) (r : Rune) (s₀ s : Span) (args : List Es) : Prop :=
  ∃ args₀, [(s₀, args₀), (s, args)] <+ callsOf env gs r

theorem mem_drop_one {α : Type} {x : α} : ∀ {l : List α}, x ∈ l.drop 1 ↔ ∃ y, [y, x] <+ l
  | [] => by simp
  | a :: l => by
    simp only [List.drop_succ_cons, List.drop_zero]
    constructor
    · intro h; exact ⟨a, (List.singleton_sublist.mpr h).cons_cons a⟩
    · rintro ⟨y, h⟩
      cases h with
      | cons _ h => exact h.subset (by simp)
      | cons_cons _ h => exact List.singleton_sublist.mp h

theorem mem_dupDiags (env : PEnv) (gs : List PlacedGroup) (r : Rune) (s : Span) :
    diag .props_duplicate s ∈ dupDiags env gs r ↔
      ∃ s₀ args, Before env gs r s₀ s args ∧ args.any isSpreadArg = false := by
  unfold dupDiags Before
  simp only [List.mem_map, List.mem_filter, mem_drop_one]
  constructor
  · rintro ⟨⟨s', args⟩, ⟨⟨⟨s₀, a₀⟩, h⟩, hs⟩, he⟩
    cases he
    exact ⟨s₀, args, ⟨a₀, h⟩, by simpa using hs⟩
  · rintro ⟨s₀, args, ⟨a₀, h⟩, hs⟩
    exact ⟨(s, args), ⟨⟨_, h⟩, by simp [hs]⟩, rfl⟩

/-- Two members of a list with different keys occur in one order or the other. -/
theorem pair_sublist {α : Type} {x y : α} (hne : x ≠ y) : ∀ {l : List α}, x ∈ l → y ∈ l →
    [x, y] <+ l ∨ [y, x] <+ l
  | a :: l, hx, hy => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact .inl ((List.singleton_sublist.mpr hy').cons_cons x)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact .inr ((List.singleton_sublist.mpr hx').cons_cons y)
      · exact (pair_sublist hne hx' hy').imp (·.cons _) (·.cons _)

theorem Before.calls {env : PEnv} {gs : List PlacedGroup} {r : Rune} {s₀ s : Span} {args : List Es}
    (h : Before env gs r s₀ s args) :
    (∃ g ∈ gs, ∃ a p, Call06 env g r s₀ a p) ∧ ∃ g ∈ gs, ∃ p, Call06 env g r s args p := by
  obtain ⟨a₀, h⟩ := h
  have h1 := (mem_callsOf _ _ _ _ _).mp (h.subset (List.mem_cons_self ..))
  have h2 := (mem_callsOf env gs r s args).mp (h.subset (by simp))
  exact ⟨h1.imp fun g h => ⟨h.1, _, h.2⟩, h2⟩

theorem Before.ne {env : PEnv} {gs : List PlacedGroup} (hwf : TreesWF (toGroups gs)) {r : Rune}
    (hr : r = .props ∨ r = .propsId) {s₀ s : Span} {args : List Es}
    (h : Before env gs r s₀ s args) : s₀ ≠ s := by
  obtain ⟨a₀, h⟩ := h
  have := (h.map (·.1)).nodup (callsOf_nodup hwf hr)
  simpa using this

/-! ## What the two checks have in common -/

/-- What the diagnostics `D` of a check are for the calls of the runes of chapter 06 in the trees of
    the groups `gs`: `once` lists the runes that may be called only once. `component_checked` and
    `module_checked` prove it for the two checks. -/
structure Checked (D : List UDiag) (env : PEnv) (gs : List PlacedGroup) (once : List Rune) :
    Prop where
  arg : ∀ cd s, isArgCode cd = true → s ∈ callSpans env gs →
    (UDiag.ofBase (diag cd s) ∈ D ↔ diag cd s ∈ argDiags env gs)
  place : ∀ cd s, isPlacementCode cd = true →
    (UDiag.ofBase (diag cd s) ∈ D ↔ diag cd s ∈ placeDiags env gs)
  dup : ∀ s, UDiag.ofBase (diag .props_duplicate s) ∈ D ↔
    ∃ r ∈ once, diag .props_duplicate s ∈ dupDiags env gs r
  /-- No code of the other runes, and none of the keypath rules, at a call. -/
  foreign : ∀ cd s, isForeignCode cd = true → s ∈ callSpans env gs → UDiag.ofBase (diag cd s) ∉ D
  /-- `inspect_trace_generator` is reported only as a `Code` (`place`), not as the `NCode` of the same
      name. -/
  alias : ∀ s, (⟨.new .inspect_trace_generator, s⟩ : UDiag) ∉ D

theorem argCodes_isArg {r : Rune} {args : List Es} {cd : Code} (h : cd ∈ argCodes r args) :
    isArgCode cd = true := by
  unfold argCodes at h
  dsimp only at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h <;> split at h <;> simp at h <;> subst h <;> rfl

theorem ofBase_mem {ds : List Diagnostic} {cd : Code} {s : Span} :
    UDiag.ofBase (diag cd s) ∈ ds.map UDiag.ofBase ↔ diag cd s ∈ ds := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨c', s'⟩, hd, he⟩; cases he; exact hd
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_filter_app {P : List UDiag} {q : UDiag → Bool} {ds : List Diagnostic} {cd : Code}
    {s : Span} : UDiag.ofBase (diag cd s) ∈ P.filter (fun d => !q d) ++ ds.map UDiag.ofBase ↔
      (UDiag.ofBase (diag cd s) ∈ P ∧ q (UDiag.ofBase (diag cd s)) = false) ∨ diag cd s ∈ ds := by
  rw [List.mem_append, List.mem_filter, ofBase_mem, Bool.not_eq_true']

theorem not_dup {env : PEnv} {gs : List PlacedGroup} {r : Rune} {cd : Code} {s : Span}
    (h : cd ≠ .props_duplicate) : diag cd s ∉ dupDiags env gs r := by
  unfold dupDiags
  intro hm
  obtain ⟨_, _, he⟩ := List.mem_map.mp hm
  cases he; exact h rfl

theorem not_arg {env : PEnv} {gs : List PlacedGroup} {cd : Code} {s : Span}
    (h : isArgCode cd = false) : diag cd s ∉ argDiags env gs := by
  rw [mem_argDiags]
  rintro ⟨_, _, _, _, _, _, hc⟩
  rw [argCodes_isArg hc] at h; cases h

theorem checkPlaced_alias (u : UInput) (c : Component) (s : Span) :
    (⟨.new .inspect_trace_generator, s⟩ : UDiag) ∉ checkPlaced u c := by
  unfold checkPlaced
  rw [List.mem_append, List.mem_filter, List.mem_map]
  rintro (⟨-, h⟩ | ⟨_, -, h⟩)
  · cases h
  · cases h

theorem checkModulePlaced_alias (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (s : Span) :
    (⟨.new .inspect_trace_generator, s⟩ : UDiag) ∉ checkModulePlaced m side co filtered := by
  unfold checkModulePlaced
  rw [hv, List.mem_append, List.mem_filter, List.mem_map]
  rintro (⟨-, h⟩ | ⟨_, -, h⟩)
  · cases h
  · cases h

theorem filtered_checked {P : List UDiag} {env : PEnv} {gs : List PlacedGroup}
    (once : List Rune) (hp : ∀ cd s, isPlacementCode cd = true →
      (UDiag.ofBase (diag cd s) ∈ P ↔ diag cd s ∈ placeDiags env gs))
    (ha : ∀ s, (⟨.new .inspect_trace_generator, s⟩ : UDiag) ∉ P) :
    Checked (P.filter (fun d => !decided (callSpans env gs) d) ++
      (argDiags env gs ++ once.flatMap (dupDiags env gs)).map UDiag.ofBase) env gs once where
  arg cd s hc hs := by
    have h1 : decided (callSpans env gs) (UDiag.ofBase (diag cd s)) = true := by
      have := List.contains_iff_mem.mpr hs
      cases cd <;> first
        | (exact absurd hc (by decide))
        | (simp only [decided, UDiag.ofBase, diag, isArgCode, isForeignCode, this]; rfl)
    have h2 : ∀ r, diag cd s ∉ dupDiags env gs r := fun _ => not_dup (by rintro rfl; cases hc)
    rw [mem_filter_app, List.mem_append]
    simp [h1, h2]
  place cd s hc := by
    have h1 : decided (callSpans env gs) (UDiag.ofBase (diag cd s)) = false := by
      cases cd <;> first | rfl | cases hc
    have h2 : ∀ r, diag cd s ∉ dupDiags env gs r := fun _ => not_dup (by rintro rfl; cases hc)
    have h3 : diag cd s ∉ argDiags env gs := not_arg (by cases cd <;> first | rfl | cases hc)
    rw [mem_filter_app, List.mem_append]
    simp [h1, h2, h3, hp cd s hc]
  dup s := by
    have h1 : decided (callSpans env gs) (UDiag.ofBase (diag .props_duplicate s)) = true := rfl
    have h3 : diag .props_duplicate s ∉ argDiags env gs := not_arg rfl
    rw [mem_filter_app, List.mem_append]
    simp [h1, h3]
  foreign cd s hc hs := by
    have h1 : decided (callSpans env gs) (UDiag.ofBase (diag cd s)) = true := by
      have := List.contains_iff_mem.mpr hs
      cases cd <;> first
        | (exact absurd hc (by decide))
        | (simp only [decided, UDiag.ofBase, diag, isArgCode, isForeignCode, this]; rfl)
    have h2 : ∀ r, diag cd s ∉ dupDiags env gs r := fun _ => not_dup (by rintro rfl; cases hc)
    have h3 : diag cd s ∉ argDiags env gs := not_arg (by cases cd <;> first | rfl | cases hc)
    rw [mem_filter_app, List.mem_append]
    simp [h1, h2, h3]
  alias s := by
    rw [List.mem_append, List.mem_filter, List.mem_map]
    rintro (⟨h, -⟩ | ⟨_, -, h⟩)
    · exact ha s h
    · cases h

/-- What `checkCalls` reports for the calls of a component. -/
theorem component_checked (u : UInput) (c : Component) :
    Checked (checkCalls u c) (compEnv u c) u.groups [.props, .propsId] := by
  have := filtered_checked [.props, .propsId] (fun cd s h => mem_checkPlaced u c cd s h) (checkPlaced_alias u c)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  exact this

/-- What `checkModuleCalls` reports for the calls of a Svelte module with valid compile options. -/
theorem module_checked (m : ModuleInput) (side : SideTable) (co : OptValue) (filtered : List String)
    {ws : List AnyCode} (hv : validateModule co = .ok ws) :
    Checked (checkModuleCalls m side co filtered) (Pkg06Props01.moduleEnv m.roots side)
      [moduleGroup m] [] := by
  have := filtered_checked [] (fun cd s h => mem_checkModulePlaced m side co filtered hv cd s h)
    (checkModulePlaced_alias m side co filtered hv)
  unfold checkModuleCalls
  rw [hv]
  simpa only [List.flatMap_nil, List.append_nil] using this

/-- **Every other diagnostic is kept, and no other is added**: a diagnostic of a component that is
    not one of those that the trees decide (`decided`): `props_duplicate`, and at the name of a call of a
    rune of chapter 06 the argument codes and the codes of `isForeignCode`. -/
theorem checkCalls_other (u : UInput) (c : Component) (d : UDiag)
    (h : decided (callSpans (compEnv u c) u.groups) d = false) :
    d ∈ checkCalls u c ↔ d ∈ checkPlaced u c := by
  unfold checkCalls
  dsimp only
  rw [List.mem_append, List.mem_filter]
  constructor
  · rintro (h' | h')
    · exact h'.1
    · exfalso
      obtain ⟨⟨cd, s⟩, hd, rfl⟩ := List.mem_map.mp h'
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨g, hg, r, args, path, hc, ha⟩ := (mem_argDiags _ _ _ _).mp hd
        have h1 := argCodes_isArg ha
        have h2 := List.contains_iff_mem.mpr (hc.mem_spans hg)
        have h3 : decided (callSpans (compEnv u c) u.groups) (UDiag.ofBase (diag cd s)) = true := by
          cases cd <;> first
            | (exact absurd h1 (by decide))
            | (simp only [decided, UDiag.ofBase, diag, isArgCode, isForeignCode, h2]; rfl)
        exact absurd (h.symm.trans h3) (by decide)
      · by_cases he : cd = .props_duplicate
        · subst he; cases h
        · exact (List.mem_append.mp hd).elim (not_dup he) (not_dup he)
  · exact fun h' => .inl ⟨h', by simp [h]⟩

end SvelteStatic.Pkg06Props02
