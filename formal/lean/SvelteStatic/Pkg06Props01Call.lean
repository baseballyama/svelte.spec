/-
  Annex D.5 (SvelteStatic), package 06-props-01: the placement rules for one given call, the
  declarations that props.early.placement-unbraced, props.id.early.placement-unbraced and
  props.decl.kinds accept, and what decides whether a component is compiled as a custom element.

  The theorems of `Pkg06Props01Thm.lean` speak about the span at which a code is reported. In trees
  whose name occurrences have distinct spans (`TreesWF`, which every parse of one source text has and
  which the command evaluates on every input) a span belongs to one call, so the code is reported
  for a given call exactly when that call is misplaced (`props_call`, `propsId_call`,
  `bindable_call`, `host_call`, `trace_call`).
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-placement).
-/
import SvelteStatic.Pkg06Props01Thm

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## One span, one call -/

theorem nameSpansL_eq (l : List Es) : nameSpansL l = l.flatMap nameSpans := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [nameSpansL, ih]

/-- The name occurrences of a node are those of its children, after its own ones. -/
theorem nameSpans_children (e : Es) (h : ∀ n s, e ≠ .ident n s) :
    ∃ own, nameSpans e = own ++ (Unified.children e).flatMap nameSpans := by
  cases e with
  | ident n s => exact absurd rfl (h n s)
  | func k nm ps b eb sp => exact ⟨nm.map (·.span), by simp [nameSpans, Unified.children, nameSpansL_eq]⟩
  | cls d nm su ms sp => exact ⟨nm.map (·.span), by simp [nameSpans, Unified.children, nameSpansL_eq]⟩
  | importDecl src specs im sp => exact ⟨specs.map (·.1.span), by simp [nameSpans, Unified.children]⟩
  | _ => exact ⟨[], by simp [nameSpans, Unified.children, nameSpansL_eq]⟩

theorem flatMap_unique {α β : Type} {F : α → List β} {l : List α} (h : (l.flatMap F).Nodup)
    {a b : α} {i j : Nat} (ha : l[i]? = some a) (hb : l[j]? = some b) {x : β} (hxa : x ∈ F a)
    (hxb : x ∈ F b) : i = j := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact Classical.byContradiction fun hij => nodup_flatMap_disj F l i j hi hj hij h x hxa hxb

theorem flatMap_part {α β : Type} {F : α → List β} {l : List α} (h : (l.flatMap F).Nodup) {a : α}
    (ha : a ∈ l) : (F a).Nodup := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact nodup_flatMap_part F l i hi h

theorem flatMap_same {α β : Type} {F : α → List β} {l : List α} (h : (l.flatMap F).Nodup) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) {x : β} (hxa : x ∈ F a) (hxb : x ∈ F b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have := flatMap_unique h (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hxa hxb
  subst this; rfl

theorem at_name {e : Es} {n : String} {s : Span} {p : List PathStep} (h : At [e] (.ident n s) p) :
    s ∈ nameSpans e := by
  suffices ∀ {x : Es} {p : List PathStep}, At [e] x p → ∀ s ∈ nameSpans x, s ∈ nameSpans e from
    this h s (by simp [nameSpans])
  intro x p h
  induction h with
  | root hr => rw [List.mem_singleton.mp hr]; exact fun _ h => h
  | @kid p' x' i path hp hk ih =>
    intro s hs
    refine ih s ?_
    by_cases hid : ∃ n s, p' = .ident n s
    · obtain ⟨n, s', rfl⟩ := hid; simp [Unified.children] at hk
    · obtain ⟨own, ho⟩ := nameSpans_children p' (fun n s h => hid ⟨n, s, h⟩)
      rw [ho]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x', List.mem_of_getElem? hk, hs⟩)

/-- In a tree whose name occurrences have distinct spans, an identifier with a given span occurs at
    one place. -/
theorem at_ident_unique (e : Es) : (nameSpans e).Nodup → ∀ {n n' : String} {s : Span}
    {p p' : List PathStep}, At [e] (.ident n s) p → At [e] (.ident n' s) p' → n = n' ∧ p = p' := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro hnd n n' s p p' h h'
    by_cases hid : ∃ n s, e = .ident n s
    · obtain ⟨m, sp, rfl⟩ := hid
      rcases at_top h with ⟨h1, rfl⟩ | ⟨i, c, q, hc, _⟩
      · rcases at_top h' with ⟨h2, rfl⟩ | ⟨i, c, q, hc, _⟩
        · cases h1; cases h2; exact ⟨rfl, rfl⟩
        · simp [Unified.children] at hc
      · simp [Unified.children] at hc
    · have hne : ∀ n s, e ≠ .ident n s := fun n s h => hid ⟨n, s, h⟩
      obtain ⟨own, ho⟩ := nameSpans_children e hne
      rw [ho] at hnd
      have hnd := (List.nodup_append.mp hnd).2.1
      rcases at_top h with ⟨h1, _⟩ | ⟨i, c, q, hc, hq, rfl⟩
      · exact absurd h1.symm (hne _ _)
      · rcases at_top h' with ⟨h1, _⟩ | ⟨j, c', q', hc', hq', rfl⟩
        · exact absurd h1.symm (hne _ _)
        · have hij := flatMap_unique hnd hc hc' (at_name hq) (at_name hq')
          subst hij
          rw [hc] at hc'
          cases hc'
          have hm := List.mem_of_getElem? hc
          obtain ⟨h1, h2⟩ := ih c (sizeOf_lt_of_mem_children hm) (flatMap_part hnd hm) hq hq'
          exact ⟨h1, by rw [h2]⟩

/-- The identifier of the callee of a rune call, with its path. -/
theorem callee_ident {roots : List Es} {f : Es} {args : List Es} {o : Bool} {sp : Span}
    {path : List PathStep} (h : At roots (.call f args o sp) path) {r : Rune} {n : String} {s : Span}
    (hc : Callee f r n s) : ∃ q, (q = [] ∨ ∃ p msp, q = [⟨.member (.ident n s) [] (.name p) msp, 0⟩]) ∧
      At roots (.ident n s) (q ++ ⟨.call f args o sp, 0⟩ :: path) := by
  have h0 : At roots f (⟨.call f args o sp, 0⟩ :: path) := .kid h rfl
  cases hc with
  | props | bindable | host => exact ⟨[], .inl rfl, h0⟩
  | propsId s msp | inspectTrace s msp => exact ⟨_, .inr ⟨_, _, rfl⟩, .kid h0 rfl⟩

theorem callee_det {f : Es} {r r' : Rune} {n n' : String} {s s' : Span} (h : Callee f r n s)
    (h' : Callee f r' n' s') : r = r' ∧ n = n' ∧ s = s' := by
  have := (calleeOf_iff _ _ _ _).mpr h
  rw [(calleeOf_iff _ _ _ _).mpr h'] at this
  cases this; exact ⟨rfl, rfl, rfl⟩

/-- **A span belongs to one rune call** in well-formed trees (`TreesWF`): two rune calls whose
    names have the same span are the same call, with the same ancestors. -/
theorem runeCall_unique {env : PEnv} {gs : List PlacedGroup} (hwf : TreesWF (toGroups gs))
    {g g' : PlacedGroup} (hg : g ∈ gs) (hg' : g' ∈ gs) {r r' : Rune} {s : Span}
    {args args' : List Es} {path path' : List PathStep} (h : RuneCall env g r s args path)
    (h' : RuneCall env g' r' s args' path') : g = g' ∧ r = r' ∧ args = args' ∧ path = path' := by
  obtain ⟨f, o, sp, hf, n, hc, -⟩ := h
  obtain ⟨f', o', sp', hf', n', hc', -⟩ := h'
  obtain ⟨q, hq, hi⟩ := callee_ident hf hc
  obtain ⟨q', hq', hi'⟩ := callee_ident hf' hc'
  obtain ⟨t, ht, hit⟩ := at_single hi
  obtain ⟨t', ht', hit'⟩ := at_single hi'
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
  obtain ⟨rfl, hp⟩ := at_ident_unique t (flatMap_part hnd ht) hit hit'
  have hcp : (⟨.call f args o sp, 0⟩ :: path : List PathStep) = ⟨.call f' args' o' sp', 0⟩ :: path' := by
    rcases hq with rfl | ⟨p, msp, rfl⟩ <;> rcases hq' with rfl | ⟨p', msp', rfl⟩ <;>
      simp_all
  simp only [List.cons.injEq, PathStep.mk.injEq, Es.call.injEq, and_true] at hcp
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hcp
  exact ⟨rfl, (callee_det hc hc').1, rfl, rfl⟩

/-! ## The requirements, for one given call -/

section
variable {u : UInput} {c : Component} (hwf : TreesWF (toGroups u.groups)) {g : PlacedGroup}
  (hg : g ∈ u.groups) {s : Span} {args : List Es} {path : List PathStep}
include hwf hg

/-- **props.early.placement**, for a given `$props()` call of a component: `props_invalid_placement`
    is reported for it exactly when it is not in the allowed position. -/
theorem props_call (h : RuneCall (compEnv u c) g .props s args path)
    (hs : args.any isSpreadArg = false) :
    UDiag.ofBase (diag .props_invalid_placement s) ∈ checkPlaced u c ↔
      ¬PropsPosition g.place path := by
  rw [props_placement]
  constructor
  · rintro ⟨g', hg', args', path', h', -, hn⟩
    obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' h h'
    exact hn
  · exact fun hn => ⟨g, hg, args, path, h, hs, hn⟩

/-- **props.id.early.placement**, for a given `$props.id()` call of a component. -/
theorem propsId_call (h : RuneCall (compEnv u c) g .propsId s args path)
    (hs : args.any isSpreadArg = false) :
    UDiag.ofBase (diag .props_id_invalid_placement s) ∈ checkPlaced u c ↔
      ¬PropsIdPosition g.place path := by
  rw [propsId_placement]
  constructor
  · rintro ⟨g', hg', args', path', h', -, hn⟩
    obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' h h'
    exact hn
  · exact fun hn => ⟨g, hg, args, path, h, hs, hn⟩

/-- **bindable.early.location**, for a given `$bindable()` call of a component. -/
theorem bindable_call (h : RuneCall (compEnv u c) g .bindable s args path)
    (hs : args.any isSpreadArg = false) :
    UDiag.ofBase (diag .bindable_invalid_location s) ∈ checkPlaced u c ↔
      ¬BindablePosition (compEnv u c) path := by
  rw [bindable_location]
  constructor
  · rintro ⟨g', hg', args', path', h', -, hn⟩
    obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' h h'
    exact hn
  · exact fun hn => ⟨g, hg, args, path, h, hs, hn⟩

/-- **host.early.placement**, for a given `$host()` call of a component, wherever it is: it is
    reported exactly when it is in the module script or the component is not compiled as a custom
    element. The path does not occur in the condition: in the instance script and in the template of a
    custom element component `$host()` may appear anywhere. -/
theorem host_call (hp : ∀ g ∈ u.groups, g.place ≠ .svelteModule)
    (h : RuneCall (compEnv u c) g .host s [] path) :
    UDiag.ofBase (diag .host_invalid_placement s) ∈ checkPlaced u c ↔
      (g.place = .moduleScript ∨ isCE (xctx u c) = false) := by
  rw [host_placement u c hp]
  constructor
  · rintro ⟨g', hg', path', h', hn⟩
    obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' h h'
    exact hn
  · exact fun hn => ⟨g, hg, path, h, hn⟩

/-- **inspect.trace.early.placement**, for a given `$inspect.trace()` call of a component. -/
theorem trace_call (h : RuneCall (compEnv u c) g .inspectTrace s args path)
    (hs : args.any isSpreadArg = false) :
    UDiag.ofBase (diag .inspect_trace_invalid_placement s) ∈ checkPlaced u c ↔
      ¬∃ fsp, TracePosition path fsp := by
  rw [trace_placement]
  constructor
  · rintro ⟨g', hg', args', path', h', -, hn⟩
    obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' h h'
    exact hn
  · exact fun hn => ⟨g, hg, args, path, h, hs, hn⟩

/-- **inspect.trace.early.generator**, for a given `$inspect.trace()` call of a component that is the
    first statement of the block body of the function with span `fsp`: `inspect_trace_generator` is
    reported exactly when that function is a generator function; otherwise neither code is. -/
theorem trace_call_generator (h : RuneCall (compEnv u c) g .inspectTrace s args path)
    (hs : args.any isSpreadArg = false) {fsp : Span} (hf : TracePosition path fsp) :
    (UDiag.ofBase (diag .inspect_trace_generator s) ∈ checkPlaced u c ↔ fsp ∈ u.side.generators) ∧
      UDiag.ofBase (diag .inspect_trace_invalid_placement s) ∉ checkPlaced u c := by
  constructor
  · rw [trace_generator]
    constructor
    · rintro ⟨g', hg', args', path', h', -, fsp', hf', hn⟩
      obtain ⟨rfl, -, -, rfl⟩ := runeCall_unique hwf hg hg' h h'
      rw [(traceFn_iff _ _).mpr hf |>.symm.trans ((traceFn_iff _ _).mpr hf') |> Option.some.inj]
      exact hn
    · exact fun hn => ⟨g, hg, args, path, h, hs, fsp, hf, hn⟩
  · rw [trace_call hwf hg h hs]
    exact fun hn => hn ⟨fsp, hf⟩

end

/-! ## Statements that create no scope (props.early.placement-unbraced) -/

/-- `Unbraced st b q`: the statement `b` is `st` or a statement of `st` that only statements without
    a scope enclose: it is the body of an `if` (also after `else`), `while`, `do` or labelled
    statement without a block, or the declaration of an `export` declaration. A label `$` is left
    out: at the top level of the script it makes a reactive statement, which has a scope. `q` is the path from
    `b` to `st`. -/
inductive Unbraced : Es → Es → List PathStep → Prop
  | here (b : Es) : Unbraced b b []
  | ifThen {st b test : Es} {els : List Es} {sp : Span} {q : List PathStep} : Unbraced st b q →
      Unbraced (.node "IfStatement" (test :: st :: els) sp) b
        (q ++ [⟨.node "IfStatement" (test :: st :: els) sp, 1⟩])
  | ifElse {st b test thn : Es} {sp : Span} {q : List PathStep} : Unbraced st b q →
      Unbraced (.node "IfStatement" [test, thn, st] sp) b
        (q ++ [⟨.node "IfStatement" [test, thn, st] sp, 2⟩])
  | whileBody {st b test : Es} {sp : Span} {q : List PathStep} : Unbraced st b q →
      Unbraced (.node "WhileStatement" [test, st] sp) b
        (q ++ [⟨.node "WhileStatement" [test, st] sp, 1⟩])
  | doBody {st b test : Es} {sp : Span} {q : List PathStep} : Unbraced st b q →
      Unbraced (.node "DoWhileStatement" [st, test] sp) b
        (q ++ [⟨.node "DoWhileStatement" [st, test] sp, 0⟩])
  | labelled {st b : Es} {sp : Span} {q : List PathStep} : Unbraced st b q →
      Unbraced (.labeled false st sp) b (q ++ [⟨.labeled false st sp, 0⟩])
  | exported {st b : Es} {sp : Span} {q : List PathStep} : Unbraced st b q →
      Unbraced (.node "ExportNamedDeclaration" [st] sp) b
        (q ++ [⟨.node "ExportNamedDeclaration" [st] sp, 0⟩])

/-- Such a statement occurs in the script, and no scope lies between it and the script. -/
theorem Unbraced.spec {st b : Es} {q : List PathStep} (h : Unbraced st b q) :
    At [st] b q ∧ chainOf q = [] := by
  induction h with
  | here => exact ⟨.root (List.mem_singleton_self _), rfl⟩
  | ifThen _ ih | ifElse _ ih | whileBody _ ih | doBody _ ih | labelled _ ih | exported _ ih =>
    refine ⟨at_down rfl ih.1, ?_⟩
    have := ih.2
    refine List.append_cancel_right (bs := [outerScope]) ?_
    rw [← chainFrom_outer, chainFrom_append]
    refine Eq.trans ?_ ((chainFrom_outer _).trans (by rw [this]))
    rfl

/-- The occurrence of the initializer of a declarator of a variable declaration that is a statement
    of the script, under statements that create no scope. -/
theorem unbraced_init {roots : List Es} {st : Es} (hst : st ∈ roots) {k : VarKind} {ds : List Es}
    {vsp : Span} {q : List PathStep} (hq : Unbraced st (.varDecl k ds vsp) q) {t e : Es} {i : List Es}
    {dsp : Span} {l j : Nat} (hd : ds[l]? = some (.declarator t i dsp)) (he : i[j]? = some e) :
    At roots e (⟨.declarator t i dsp, j + 1⟩ :: ⟨.varDecl k ds vsp, l⟩ :: q) ∧
      chainOf (⟨.varDecl k ds vsp, l⟩ :: q) = [] := by
  obtain ⟨h1, h2⟩ := hq.spec
  constructor
  · refine .kid (.kid (at_mono (fun r hr => ?_) h1) hd) ?_
    · rw [List.mem_singleton.mp hr]; exact hst
    · simpa [Unified.children] using he
  · exact h2

/-- **props.early.placement-unbraced and props.decl.kinds**: a declaration `k ds` (`var`, `let` or
    `const`, whatever its other declarators and the targets are) that is a statement of the instance
    script, or the body of an `if`, `while`, `do` or labelled statement without a block, at any
    depth, or the declaration of an `export` declaration, and one of whose declarators has the
    initializer `$props()`: the call is in the allowed position and `props_invalid_placement` is not
    reported for it. -/
theorem props_declaration_accepted {u : UInput} {c : Component} (hwf : TreesWF (toGroups u.groups))
    {g : PlacedGroup} (hg : g ∈ u.groups) (hp : g.place = .instanceScript) {st : Es}
    (hst : st ∈ g.roots) {k : VarKind} {ds : List Es} {vsp : Span} {q : List PathStep}
    (hq : Unbraced st (.varDecl k ds vsp) q) {t : Es} {dsp s csp : Span} {l : Nat}
    (hd : ds[l]? = some (.declarator t [.call (.ident "$props" s) [] false csp] dsp))
    (hr : (compEnv u c).rune "$props" s = true) :
    UDiag.ofBase (diag .props_invalid_placement s) ∉ checkPlaced u c := by
  obtain ⟨h1, h2⟩ := unbraced_init hst hq hd (j := 0) rfl
  rw [props_call hwf hg ⟨_, _, _, h1, _, .props s, hr⟩ rfl]
  exact fun hn => hn ⟨hp, _, _, _, _, _, rfl, h2⟩

/-- **props.id.early.placement-unbraced** (and "the declaration MAY contain other declarators" of
    props.id.early.placement): the same for `$props.id()`, when the target of the declarator is a
    `BindingIdentifier`. -/
theorem propsId_declaration_accepted {u : UInput} {c : Component}
    (hwf : TreesWF (toGroups u.groups)) {g : PlacedGroup} (hg : g ∈ u.groups)
    (hp : g.place = .instanceScript) {st : Es} (hst : st ∈ g.roots) {k : VarKind} {ds : List Es}
    {vsp : Span} {q : List PathStep} (hq : Unbraced st (.varDecl k ds vsp) q) {n : String}
    {nsp dsp s msp csp : Span} {l : Nat}
    (hd : ds[l]? = some (.declarator (.ident n nsp)
      [.call (.member (.ident "$props" s) [] (.name "id") msp) [] false csp] dsp))
    (hr : (compEnv u c).rune "$props" s = true) :
    UDiag.ofBase (diag .props_id_invalid_placement s) ∉ checkPlaced u c := by
  obtain ⟨h1, h2⟩ := unbraced_init hst hq hd (j := 0) rfl
  rw [propsId_call hwf hg ⟨_, _, _, h1, _, .propsId s msp, hr⟩ rfl]
  exact fun hn => hn ⟨hp, _, _, _, _, _, _, rfl, h2⟩

theorem chainOf_ne_nil {fr : PathStep} (hs : scopesOf fr ≠ []) : ∀ {rest : List PathStep},
    fr ∈ rest → chainOf rest ≠ []
  | st :: rest, hf => by
    unfold chainOf
    split
    · rename_i h; cases h
    · rename_i h
      cases h
      split
      · simp
      · rename_i he; intro h; rw [h] at he; exact he rfl
    · rename_i h
      cases h
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [hs]
      · simp [chainOf_ne_nil hs hf]

/-- **A scope between the declaration and the script is what is rejected** (props.early.placement:
    "inside a function, a nested block or the head of a `for` statement"): when an ancestor of the
    declarator is a function, a block, a `for`, `for`-`in` or `for`-`of` statement, a `catch` clause,
    a class static block or a class, or a `switch` statement around one of its cases, the position is
    not the allowed one. -/
theorem scope_rejected {p : Es.Place} {d : PathStep} {rest : List PathStep} {fr : PathStep}
    (hf : fr ∈ rest) (hs : scopesOf fr ≠ []) :
    ¬PropsPosition p (d :: rest) ∧ ¬PropsIdPosition p (d :: rest) := by
  have hc : chainOf rest ≠ [] := chainOf_ne_nil hs hf
  constructor
  · rintro ⟨-, t, i, dsp, j, rest', h, h'⟩
    cases h; exact hc h'
  · rintro ⟨-, n, nsp, i, dsp, j, rest', h, h'⟩
    cases h; exact hc h'

/-- Which nodes create a scope (sec-scope-tree items 4 and 6). -/
theorem scopesOf_ne_nil_iff (e : Es) (i : Nat) : scopesOf ⟨e, i⟩ ≠ [] ↔
    (∃ k nm ps b eb sp, e = .func k nm ps b eb sp) ∨ (∃ d nm su ms sp, e = .cls d nm su ms sp) ∨
    (∃ b sp, e = .staticBlock b sp) ∨ (∃ b sp, e = .block b sp) ∨ (∃ h b sp, e = .forStmt h b sp) ∨
    (∃ a l r b sp, e = .forInOf a l r b sp) ∨ (∃ ps b sp, e = .catchClause ps b sp) ∨
    (∃ d cs sp, e = .switchStmt d cs sp ∧ i ≠ 0) := by
  cases e <;> simp [scopesOf]
  split <;> simp

/-! ## Compiled as a custom element (host.early.placement) -/

/-- **When a component is compiled as a custom element** (host.early.placement,
    sec-resolvecomponentoptions step 7): exactly when the `customElement` compile option is `true` or a
    function that returns `true`, or the `svelte:options` element has a `customElement` attribute
    whose value is not `null` (ce.compile.null). -/
theorem isCE_iff (y : XCtx) : isCE y = true ↔
    (y.co.get "customElement" = .bool true ∨ y.co.get "customElement" = .function (.bool true)) ∨
      ∃ a, y.optionsAttr "customElement" = some a ∧
        ¬∃ e sp, a.value.chunkList.head? = some (.expression e sp) ∧
          y.x.syn.bareShape e = .literal .null := by
  unfold isCE
  rw [Bool.or_eq_true]
  refine or_congr ?_ ?_
  · split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
    · rename_i h1 h2
      simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨h1, h2⟩
  · rw [opt_any_iff]
    refine exists_congr fun a => and_congr Iff.rfl ?_
    unfold isNullValue
    split
    · rename_i e sp he
      simp [he]
    · rename_i he
      simp only [Bool.not_false, true_iff]
      rintro ⟨e, sp, h, -⟩
      exact he e sp h

/-! ## Development and production mode (inspect.trace.early.generator) -/

/-- The placement codes depend on the compile options only through `runes`, `customElement` and
    `experimental`. -/
theorem compEnv_options (u : UInput) (c : Component) (co : OptValue)
    (h : ∀ k ∈ ["runes", "customElement", "experimental"], co.get k = u.compileOptions.get k) :
    compEnv { u with compileOptions := co } c = compEnv u c := by
  have h1 := h "runes" (by simp)
  have h2 := h "customElement" (by simp)
  have h3 := h "experimental" (by simp)
  have ho : CheckOptions.ofCompile co = CheckOptions.ofCompile u.compileOptions := by
    simp only [CheckOptions.ofCompile, h1, h2, h3]
  have hx : UInput.ctx { u with compileOptions := co } c = u.ctx c := by
    simp only [UInput.ctx, ho]
  unfold compEnv
  rw [hx]
  have : isCE (xctx { u with compileOptions := co } c) = isCE (xctx u c) := by
    unfold isCE XCtx.optionsAttr xctx
    simp only [hx, h2]
  rw [this]

/-- **The placement codes are the same in development and in production mode**
    (inspect.trace.early.generator: "in development and in production mode"): with any other compile
    options object that has the same `runes`, `customElement` and `experimental` options, in
    particular one with another value of `dev`, the same placement codes are reported. -/
theorem placement_dev (u : UInput) (c : Component) (co : OptValue)
    (h : ∀ k ∈ ["runes", "customElement", "experimental"], co.get k = u.compileOptions.get k)
    (cd : Code) (s : Span) (hc : isPlacementCode cd = true) :
    UDiag.ofBase (diag cd s) ∈ checkPlaced { u with compileOptions := co } c ↔
      UDiag.ofBase (diag cd s) ∈ checkPlaced u c := by
  rw [mem_checkPlaced _ _ _ _ hc, mem_checkPlaced _ _ _ _ hc, compEnv_options u c co h]

/-- The same for a Svelte module: the placement codes do not depend on the compile options, as long
    as they are valid. -/
theorem placement_dev_module (m : ModuleInput) (side : SideTable) (co co' : OptValue)
    (filtered filtered' : List String) {ws ws' : List AnyCode} (hv : validateModule co = .ok ws)
    (hv' : validateModule co' = .ok ws') (cd : Code) (s : Span) (hc : isPlacementCode cd = true) :
    UDiag.ofBase (diag cd s) ∈ checkModulePlaced m side co filtered ↔
      UDiag.ofBase (diag cd s) ∈ checkModulePlaced m side co' filtered' := by
  rw [mem_checkModulePlaced _ _ _ _ hv _ _ hc, mem_checkModulePlaced _ _ _ _ hv' _ _ hc]

/-! ## `$bindable()` in a Svelte module (bindable.early.location) -/

/-- **A Svelte module with a `$bindable()` call is rejected** (bindable.early.location, "in
    modules"): the call is reported with `bindable_invalid_location`, or it is a fallback of a
    pattern that a `$props()` call initializes, and then that `$props()` call is reported with
    `props_invalid_placement` (or, with a spread argument, is not in the allowed form at all). -/
theorem bindable_module_rejected (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) {s : Span}
    {args : List Es} {path : List PathStep}
    (h : RuneCall (moduleEnv m.roots side) (moduleGroup m) .bindable s args path)
    (hs : args.any isSpreadArg = false) :
    UDiag.ofBase (diag .bindable_invalid_location s) ∈ checkModulePlaced m side co filtered ∨
      ∃ s' args' path', RuneCall (moduleEnv m.roots side) (moduleGroup m) .props s' args' path' ∧
        (args'.any isSpreadArg = false → UDiag.ofBase (diag .props_invalid_placement s') ∈
          checkModulePlaced m side co filtered) := by
  by_cases hb : BindablePosition (moduleEnv m.roots side) path
  · right
    obtain ⟨t, v, asp, ke, w, psp, ps, osp, k, pat, s', args', o, csp, dsp, rest, rfl, hr⟩ := hb
    obtain ⟨f, o', sp, hat, -⟩ := h.occurs
    cases hat with
    | kid h1 _ => cases h1 with
      | kid h2 _ => cases h2 with
        | kid h3 _ => cases h3 with
          | kid h4 _ =>
            have h5 : At (moduleGroup m).roots (.call (.ident "$props" s') args' o csp)
                (⟨.declarator pat [.call (.ident "$props" s') args' o csp] dsp, 1⟩ :: rest) :=
              .kid h4 rfl
            have hcall : RuneCall (moduleEnv m.roots side) (moduleGroup m) .props s' args' _ :=
              ⟨_, _, _, h5, _, .props s', hr⟩
            exact ⟨s', args', _, hcall, fun hsp =>
              (props_placement_module m side co filtered hv s').mpr ⟨args', _, hcall, hsp⟩⟩
  · exact .inl ((bindable_location_module m side co filtered hv s).mpr ⟨args, path, h, hs, hb⟩)

end SvelteStatic.Pkg06Props01
