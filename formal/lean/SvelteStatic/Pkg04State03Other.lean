/-
  Annex D.5 (SvelteStatic), package 04-state-03: the performance warnings (state.perf.inline-class,
  state.perf.nested-class) for every class of every source, and the assignments that never cause
  `assignment_value_stale` (state.dev.assignment-value-stale-statement), for every run.
-/
import SvelteStatic.Pkg04State03NonReactive

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding mem_nodes_iff

variable {u : Source} {s b : Span} {ds : List UDiag}

/-! ## Performance warnings -/

/-- The fragment is a **reactive statement** (sec-legacy-reactive-declarations): a top-level
    statement of the instance script with the label `$`. -/
def Reactive (f : Frag) : Prop := f.place = .instanceScript ∧ ∃ b s, f.root = .labeled true b s

/-- The **function depth** of a node `x` of the fragment `f` (sec-state-fields-warnings): the
    function bodies and class static blocks that contain it, plus one in the instance script and in
    the template, and one more in a reactive statement. -/
def FunctionDepth (f : Frag) (x : Es) (n : Nat) : Prop :=
  ∃ d, DepthAt f.root x d ∧ n = (perfPlace f).base + d

theorem perfPlace_reactive {f : Frag} (h : Reactive f) : perfPlace f = .reactiveStatement := by
  obtain ⟨h1, b, s, h2⟩ := h
  simp only [perfPlace, h1, h2]

theorem perfPlace_other {f : Frag} (h : ¬ Reactive f) : perfPlace f = f.place := by
  unfold perfPlace
  split
  · rename_i h1 h2; exact absurd ⟨h1, _, _, h2⟩ h
  · rfl

/-- The addition for the place, in the words of the clause (sec-state-fields-warnings). A source
    has no fragment with the place `reactiveStatement`, which only `perfPlace` gives. -/
theorem functionDepth_iff {f : Frag} {x : Es} {n : Nat} (hp : f.place ≠ .reactiveStatement) :
    FunctionDepth f x n ↔ ∃ d a b, DepthAt f.root x d ∧ n = d + a + b ∧
      ((f.place = .instanceScript ∨ f.place = .template) ∧ a = 1 ∨
        (f.place = .moduleScript ∨ f.place = .svelteModule) ∧ a = 0) ∧
      (Reactive f ∧ b = 1 ∨ ¬ Reactive f ∧ b = 0) := by
  unfold FunctionDepth
  refine exists_congr fun d => ?_
  by_cases h : Reactive f
  · have h1 := h.1
    rw [perfPlace_reactive h]
    constructor
    · rintro ⟨h2, rfl⟩
      exact ⟨1, 1, h2, by simp only [Place.base]; omega, .inl ⟨.inl h1, rfl⟩, .inl ⟨h, rfl⟩⟩
    · rintro ⟨a, b, h2, rfl, h3, h4⟩
      refine ⟨h2, ?_⟩
      rcases h3 with ⟨_, rfl⟩ | ⟨h3 | h3, _⟩
      · rcases h4 with ⟨_, rfl⟩ | ⟨h4, _⟩
        · simp only [Place.base]; omega
        · exact absurd h h4
      all_goals (rw [h1] at h3; cases h3)
  · rw [perfPlace_other h]
    constructor
    · rintro ⟨h2, rfl⟩
      refine ⟨f.place.base, 0, h2, by omega, ?_, .inr ⟨h, rfl⟩⟩
      cases h5 : f.place <;> first | exact absurd h5 hp | simp [Place.base]
    · rintro ⟨a, b, h2, rfl, h3, h4⟩
      refine ⟨h2, ?_⟩
      rcases h4 with ⟨h4, _⟩ | ⟨_, rfl⟩
      · exact absurd h4 h
      · rcases h3 with ⟨h3 | h3, rfl⟩ | ⟨h3 | h3, rfl⟩ <;> rw [h3] <;> simp only [Place.base] <;> omega

theorem perf_iff (hok : check u = .ok ds) {code : ECode}
    (hc : code = .perf_avoid_inline_class ∨ code = .perf_avoid_nested_class) :
    ⟨.es code, s⟩ ∈ ds ↔ ∃ f ∈ u.prog.frags, Found (perfPlace f) code s 0 f.root := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  have hw := Source.ok.prog hu
  simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
  have hwf := hw.1.1.1.1.1
  have key : ∀ f ∈ u.prog.frags, (⟨code, s⟩ ∈ Es.perfDiags (perfPlace f) f.items ↔
      Found (perfPlace f) code s 0 f.root) := by
    intro f hf
    have h1 : perfDepth f.ctx = 0 := by
      simp only [Source.ok, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hu
      simp [perfDepth, hu.1.2 f hf]
    have hm : isDeclMode f.role.wmode = f.role.isPattern := by cases f.role <;> rfl
    have := walk_perf (pl := perfPlace f) (code := code) (s := s) f.root f.role.wmode f.ctx
      (by rw [hm]; exact hwf f hf)
    rw [h1] at this
    exact this
  simp only [Source.diags, List.mem_append, mem_localDiags, mem_nonReactive, mem_perf]
  constructor
  · rintro ((h | h) | ⟨e, h1, f, hf, h⟩)
    · rcases hc with rfl | rfl <;> cases h.1
    · cases h.1
    · cases h1; exact ⟨f, hf, (key f hf).mp h⟩
  · rintro ⟨f, hf, h⟩
    exact .inr ⟨code, rfl, f, hf, (key f hf).mpr h⟩

/-- **[state.perf.inline-class].** `perf_avoid_inline_class` is emitted at the span `s` if and only if
    `s` is a `new` expression whose callee is a class expression and whose function depth is greater
    than 0. -/
theorem inline_class_iff (hok : check u = .ok ds) : ⟨.es .perf_avoid_inline_class, s⟩ ∈ ds ↔
    ∃ f ∈ u.prog.frags, ∃ cn sup ms cs args n,
      FunctionDepth f (.new (.cls false cn sup ms cs) args s) n ∧ 0 < n := by
  rw [perf_iff hok (.inl rfl)]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, d, h, hh⟩
    unfold Hit at hh
    split at hh
    · obtain ⟨h1, rfl, _, h2⟩ := hh
      unfold isClassExpr at h1
      split at h1
      · exact ⟨_, _, _, _, _, _, ⟨d, h, rfl⟩, by simpa using h2⟩
      · cases h1
    · cases hh.2.1
    · cases hh
  · rintro ⟨cn, sup, ms, cs, args, n, ⟨d, h, rfl⟩, h2⟩
    exact ⟨_, d, h, rfl, rfl, rfl, by simpa using h2⟩

/-- **[state.perf.nested-class].** `perf_avoid_nested_class` is emitted at the span `s` if and only if
    `s` is a class declaration (not a class expression) whose function depth is greater than 1 in the
    instance script, in the template or in a Svelte module, or greater than 0 in the module script
    of a component. -/
theorem nested_class_iff (hok : check u = .ok ds) : ⟨.es .perf_avoid_nested_class, s⟩ ∈ ds ↔
    ∃ f ∈ u.prog.frags, ∃ cn sup ms n, FunctionDepth f (.cls true cn sup ms s) n ∧
      ((f.place ≠ .moduleScript ∧ 1 < n) ∨ (f.place = .moduleScript ∧ 0 < n)) := by
  rw [perf_iff hok (.inr rfl)]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  have hlim : ∀ n, nestedLimit (perfPlace f) < n ↔
      ((f.place ≠ .moduleScript ∧ 1 < n) ∨ (f.place = .moduleScript ∧ 0 < n)) := by
    intro n
    by_cases h : Reactive f
    · rw [perfPlace_reactive h, h.1]; simp [nestedLimit]
    · rw [perfPlace_other h]; cases f.place <;> simp [nestedLimit]
  constructor
  · rintro ⟨x, d, h, hh⟩
    unfold Hit at hh
    split at hh
    · cases hh.2.2.1
    · obtain ⟨rfl, _, h2⟩ := hh
      exact ⟨_, _, _, _, ⟨d, h, rfl⟩, (hlim _).mp (by simpa using h2)⟩
    · cases hh
  · rintro ⟨cn, sup, ms, n, ⟨d, h, rfl⟩, h2⟩
    exact ⟨_, d, h, rfl, rfl, by simpa using (hlim _).mpr h2⟩

/-- **[state.perf.inline-class]**, "in particular": every `new class {...}(...)` in the instance
    script or in the template causes the warning, at the top level too. -/
theorem inline_class_component (hok : check u = .ok ds) {f : Frag} {anc : List Es}
    (hp : f.place = .instanceScript ∨ f.place = .template) {cn : List Ident} {sup ms args : List Es}
    {cs : Span} (h : Occ u.prog f (.new (.cls false cn sup ms cs) args s) anc) :
    ⟨.es .perf_avoid_inline_class, s⟩ ∈ ds := by
  obtain ⟨d, hd⟩ := depthAt_of_under h.2
  refine (inline_class_iff hok).mpr ⟨f, h.1, cn, sup, ms, cs, args, _, ⟨d, hd, rfl⟩, ?_⟩
  by_cases hr : Reactive f
  · rw [perfPlace_reactive hr]; simp only [Place.base]; omega
  · rw [perfPlace_other hr]
    rcases hp with hp | hp <;> rw [hp] <;> simp only [Place.base] <;> omega

/-- **[state.perf.nested-class]**: a class declaration directly in a reactive statement
    (`$: { class A {} }`) causes the warning. -/
theorem nested_class_reactive (hok : check u = .ok ds) {f : Frag} {anc : List Es}
    (hr : Reactive f) {cn : List Ident} {sup ms : List Es}
    (h : Occ u.prog f (.cls true cn sup ms s) anc) :
    ⟨.es .perf_avoid_nested_class, s⟩ ∈ ds := by
  obtain ⟨d, hd⟩ := depthAt_of_under h.2
  refine (nested_class_iff hok).mpr ⟨f, h.1, cn, sup, ms, _, ⟨d, hd, rfl⟩, .inl ⟨?_, ?_⟩⟩
  · rw [hr.1]; simp
  · rw [perfPlace_reactive hr]; simp only [Place.base]; omega

/-! ## assignment_value_stale -/

/-- **An assignment in a position of state.dev.assignment-value-stale-statement**: the assignment with
    the ancestors `anc` is the expression of an expression statement, the body of an arrow function
    that is the value of an event attribute (`event`), or the body of an arrow function that is the
    getter or the setter of a `bind:` directive (`bind`). -/
def ExemptPos (event bind : Prop) (anc : List Es) : Prop :=
  (∃ ks sp rest, anc = .node "ExpressionStatement" ks sp :: rest) ∨
  (event ∧ ∃ n ps body sp, anc = [.func .arrow n ps body true sp]) ∨
  (bind ∧ ∃ n ps body sp ks sp', anc =
    [.func .arrow n ps body true sp, .node "SequenceExpression" ks sp'])

theorem exemptAt_iff {ev bi : Bool} {anc : List Es} :
    exemptAt ev bi anc = true ↔ ExemptPos (ev = true) (bi = true) anc := by
  constructor
  · intro h
    unfold exemptAt at h
    split at h
    · exact .inl ⟨_, _, _, rfl⟩
    · exact .inr (.inl ⟨h, _, _, _, _, rfl⟩)
    · exact .inr (.inr ⟨h, _, _, _, _, _, _, rfl⟩)
    · cases h
  · rintro (⟨ks, sp, rest, rfl⟩ | ⟨h, n, ps, body, sp, rfl⟩ | ⟨h, n, ps, body, sp, ks, sp', rfl⟩)
    · rfl
    · simp [exemptAt, h]
    · simp [exemptAt, h]

/-- The assignment `o.k op v` at the span `s` occurs in the source with the ancestors `anc`; `ev` and
    `bi` are whether its fragment is the value of an event attribute and part of a `bind:`
    directive. -/
def AssignAt (u : Source) (s : Span) (op : String) (ev bi : Prop) (anc : List Es) : Prop :=
  ∃ o p kd ms v,
    (∃ f ∈ u.scripts, Under f.root [] (.assign op (.member o p kd ms) v s) anc ∧ (ev ↔ False) ∧
      (bi ↔ f.role = .bind)) ∨
    (∃ t ∈ u.template, Under t.frag.root [] (.assign op (.member o p kd ms) v s) anc ∧
      (ev ↔ t.event = true) ∧ (bi ↔ t.frag.role = .bind))

theorem mem_assignsOf {ev : Bool} {f : Frag} {a : Assign} : a ∈ assignsOf ev f ↔
    ∃ o p kd ms v anc, Under f.root [] (.assign a.op (.member o p kd ms) v a.sp) anc ∧
      a.exempt = exemptAt ev (decide (f.role = .bind)) anc := by
  simp only [assignsOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, anc⟩, h, h1⟩
    split at h1
    · rename_i he
      simp only at he; subst he
      cases h1
      exact ⟨_, _, _, _, _, anc, mem_occs.mp h, rfl⟩
    · cases h1
  · rintro ⟨o, p, kd, ms, v, anc, h, h1⟩
    exact ⟨_, mem_occs.mpr h, by simp [← h1]⟩

theorem mem_written {a : Assign} : a ∈ u.written ↔
    ∃ ev bi anc, AssignAt u a.sp a.op ev bi anc ∧ (a.exempt = true ↔ ExemptPos ev bi anc) := by
  simp only [Source.written, List.mem_append, List.mem_flatMap, mem_assignsOf]
  constructor
  · rintro (⟨f, hf, o, p, kd, ms, v, anc, h, h1⟩ | ⟨t, ht, o, p, kd, ms, v, anc, h, h1⟩)
    · exact ⟨False, f.role = .bind, anc, ⟨o, p, kd, ms, v, .inl ⟨f, hf, h, Iff.rfl, Iff.rfl⟩⟩, by
        rw [h1, exemptAt_iff]; simp⟩
    · exact ⟨t.event = true, t.frag.role = .bind, anc,
        ⟨o, p, kd, ms, v, .inr ⟨t, ht, h, Iff.rfl, Iff.rfl⟩⟩, by rw [h1, exemptAt_iff]; simp⟩
  · rintro ⟨ev, bi, anc, ⟨o, p, kd, ms, v, ⟨f, hf, h, h2, h3⟩ | ⟨t, ht, h, h2, h3⟩⟩, h1⟩
    · refine .inl ⟨f, hf, o, p, kd, ms, v, anc, h, ?_⟩
      rw [Bool.eq_iff_iff, h1, exemptAt_iff, propext h2, propext h3]; simp
    · refine .inr ⟨t, ht, o, p, kd, ms, v, anc, h, ?_⟩
      rw [Bool.eq_iff_iff, h1, exemptAt_iff, propext h2, propext h3]; simp

theorem bindFrags_role {tree : Js → List Es} {ch : List ScopeId} {d : Directive} {f : Frag}
    (hf : f ∈ bindFrags tree ch d) : f.role = .bind := by
  unfold bindFrags at hf
  split at hf
  · cases List.mem_singleton.mp hf; rfl
  · split at hf
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf; rfl
    · cases hf

/-- The assignments of the bindings: those of the `bind:` directives whose expression is a member
    expression. -/
theorem mem_bindWrites {a : Assign} : a ∈ u.bindWrites ↔ a.op = "=" ∧ a.exempt = true ∧
    ∃ t ∈ u.template, t.frag.role = .bind ∧ ∃ o p kd, t.frag.root = .member o p kd a.sp := by
  simp only [Source.bindWrites, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split at h
    · rename_i h1 h2
      cases h
      exact ⟨rfl, rfl, t, ht, h1, _, _, _, h2⟩
    · cases h
  · rintro ⟨h1, h2, t, ht, h3, o, p, kd, h4⟩
    exact ⟨t, ht, by rw [h3, h4]; simp [← h1, ← h2]⟩

theorem find_assign (hu : u.ok = true) {a : Assign} (ha : a ∈ u.assigns) :
    u.assigns.find? (fun x => decide (x.sp = a.sp)) = some a := by
  simp only [Source.ok, Bool.and_eq_true, decide_eq_true_eq] at hu
  cases h : u.assigns.find? (fun x => decide (x.sp = a.sp)) with
  | none => exact absurd (List.find?_eq_none.mp h a ha) (by simp)
  | some x =>
    rw [eq_of_nodup_map hu.2 (List.mem_of_find?_eq_some h) ha (by simpa using List.find?_some h)]

/-- **[state.dev.assignment-value-stale-statement].** Whatever happens at run time (`run`: every
    sequence of evaluations, with every value of the property and of the right operand), and
    whether the source is compiled in development mode or not, an assignment to a property that is
    the expression of an expression statement, the body of an arrow function used as an event
    attribute, or the body of an arrow function that is the getter or the setter of a `bind:`
    directive never emits `assignment_value_stale`. (`binding_never_warns` is the other half: the
    assignment that a `bind:` directive itself performs.) -/
theorem exempt_never_warns (hok : check u = .ok ds) {op : String} {ev bi : Prop} {anc : List Es}
    (h : AssignAt u s op ev bi anc) (he : ExemptPos ev bi anc) (dev : Bool) (run : List Exec) :
    s ∉ u.staleWarnings dev run := by
  obtain ⟨hu, _⟩ := ok_of_check hok
  intro hm
  obtain ⟨e, _, h1⟩ := List.mem_filterMap.mp hm
  have hx := find_assign (a := ⟨s, op, true⟩) hu
    (List.mem_append_left _ (mem_written.mpr ⟨ev, bi, anc, h, by simp [he]⟩))
  split at h1
  · rename_i a ha
    split at h1
    · rename_i h2
      cases h1
      simp only at hx
      rw [hx] at ha; cases ha
      simp at h2
    · cases h1
  · cases h1

/-- **[state.dev.assignment-value-stale-statement]**, bindings: whatever happens at run time, the
    assignment that a `bind:` directive itself performs (`bind:value={o.x}`; `s` is the span of the
    member expression) never emits `assignment_value_stale`. -/
theorem binding_never_warns {tree : Js → List Es} {opt : Option Bool} {c : Component} {bl : Bool}
    {ch : List ScopeId} {el : Element} {d : Directive} {f : Frag} {o : Es} {p : List Es}
    {kd : Es.Key} (hok : check (componentSource tree opt c) = .ok ds)
    (hn : NodeAt (rootPlace c) bl ch (.element el)) (hd : .directive d ∈ el.attributes)
    (hk : d.kind = .bind) (hf : f ∈ bindFrags tree ch d) (hr : f.root = .member o p kd s)
    (dev : Bool) (run : List Exec) : s ∉ (componentSource tree opt c).staleWarnings dev run := by
  obtain ⟨hu, _⟩ := ok_of_check hok
  intro hm
  obtain ⟨e, _, h1⟩ := List.mem_filterMap.mp hm
  have hx := find_assign (a := ⟨s, "=", true⟩) hu (List.mem_append_right _
    (mem_bindWrites.mpr ⟨rfl, rfl, _, bind_mem hn hd hk hf, bindFrags_role hf, _, _, _, hr⟩))
  split at h1
  · rename_i a ha
    split at h1
    · rename_i h2
      cases h1
      simp only at hx
      rw [hx] at ha; cases ha
      simp at h2
    · cases h1
  · cases h1

/-- **Every other assignment to a property is checked** (state.dev.assignment-value-stale): in
    development mode, `assignment_value_stale` is emitted for the assignment at the span `s` in a run
    if and only if it is in none of the positions of state.dev.assignment-value-stale-statement and
    an evaluation of it in the run leaves in the property a state proxy that is not the value of the
    expression. -/
theorem stale_iff (hok : check u = .ok ds) {op : String} {ev bi : Prop} {anc : List Es}
    (h : AssignAt u s op ev bi anc) {dev : Bool} {run : List Exec} :
    s ∈ u.staleWarnings dev run ↔
      dev = true ∧ ¬ ExemptPos ev bi anc ∧ ∃ e ∈ run, e.sp = s ∧ stale op e = true := by
  obtain ⟨hu, _⟩ := ok_of_check hok
  classical
  have hx := find_assign (a := ⟨s, op, decide (ExemptPos ev bi anc)⟩) hu
    (List.mem_append_left _ (mem_written.mpr ⟨ev, bi, anc, h, by simp⟩))
  simp only at hx
  simp only [Source.staleWarnings, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h1⟩
    split at h1
    · rename_i a ha
      split at h1
      · rename_i h2
        cases h1
        rw [hx] at ha; cases ha
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
        exact ⟨h2.1.1, h2.1.2, e, he, rfl, h2.2⟩
      · cases h1
    · cases h1
  · rintro ⟨rfl, h1, e, he, rfl, h2⟩
    exact ⟨e, he, by rw [hx]; simp [h1, h2]⟩

/-- The comparison of state.dev.assignment-value-stale: the warning is for an assignment, by `=` or by
    a logical operator that assigns, of a proxyable object to a property of a state proxy; or, for
    a logical operator that does not assign, never. -/
theorem stale_when {op : String} {e : Exec} : stale op e = true ↔
    op ∈ ["=", "&&=", "||=", "??="] ∧ assignsWhen op e.cur = true ∧ e.inProxy = true ∧
      ∃ i, e.rhs = .obj i := by
  unfold stale evalAssign
  by_cases h1 : ["=", "&&=", "||=", "??="].contains op = true
  · have h1' : op ∈ ["=", "&&=", "||=", "??="] := List.contains_iff_mem.mp h1
    rw [ite_eq_left h1]
    cases h2 : assignsWhen op e.cur
    · simp
    · cases e.rhs <;> cases e.inProxy <;> simp_all [store, Val.isProxy]
  · have h1' : op ∉ ["=", "&&=", "||=", "??="] := fun h => h1 (List.contains_iff_mem.mpr h)
    rw [ite_eq_right h1]
    simp only [Val.isProxy, Bool.false_and, Bool.false_eq_true, h1', false_and]

/-- An assignment that is the body of an arrow function used as an event attribute of an element
    (`onclick={() => (obj.x = {})}`) is in an exempt position, wherever the element is. -/
theorem event_attribute_exempt {tree : Js → List Es} {opt : Option Bool} {c : Component} {bl : Bool}
    {ch : List ScopeId} {el : Element} {a : Attribute} {f : Frag} {n : List Ident}
    {ps : List Es} {fs : Span} {op : String} {o v : Es} {p : List Es} {kd : Es.Key} {ms : Span}
    (hn : NodeAt (rootPlace c) bl ch (.element el)) (ha : .attribute a ∈ el.attributes)
    (hf : hasEvents el.form = true) (hk : SvelteStatic.Ctx.isEventAttribute a = true)
    (hv : f ∈ valueFrags tree ch a.value)
    (hr : f.root = .func .arrow n ps [.assign op (.member o p kd ms) v s] true fs) :
    ∃ ev bi anc, AssignAt (componentSource tree opt c) s op ev bi anc ∧ ExemptPos ev bi anc := by
  refine ⟨True, f.role = .bind, [.func .arrow n ps [.assign op (.member o p kd ms) v s] true fs],
    ⟨o, p, kd, ms, v, .inr ⟨_, event_mem hn ha hf hk hv, ?_, by simp, Iff.rfl⟩⟩,
    .inr (.inl ⟨trivial, _, _, _, _, rfl⟩)⟩
  rw [show (TFrag.frag ⟨f, false, true⟩) = f from rfl, hr]
  exact .kid (by simp [Es.children]) (.refl _ _)

/-- An assignment that is the body of an arrow function used as the getter or the setter of a `bind:`
    directive (`bind:value={() => o.x, (v) => (o.x = v)}`) is in an exempt position, wherever the
    element is. An assignment elsewhere in the expression of the directive is not
    (`stale_iff`). -/
theorem bind_exempt {tree : Js → List Es} {opt : Option Bool} {c : Component} {bl : Bool}
    {ch : List ScopeId} {el : Element} {d : Directive} {f : Frag} {n : List Ident} {ps ks : List Es}
    {fs ss : Span} {op : String} {o v : Es} {p : List Es} {kd : Es.Key} {ms : Span}
    (hn : NodeAt (rootPlace c) bl ch (.element el)) (hd : .directive d ∈ el.attributes)
    (hk : d.kind = .bind) (hf : f ∈ bindFrags tree ch d)
    (hr : f.root = .node "SequenceExpression" ks ss)
    (hm : .func .arrow n ps [.assign op (.member o p kd ms) v s] true fs ∈ ks) :
    ∃ ev bi anc, AssignAt (componentSource tree opt c) s op ev bi anc ∧ ExemptPos ev bi anc := by
  refine ⟨False, True, [.func .arrow n ps [.assign op (.member o p kd ms) v s] true fs,
    .node "SequenceExpression" ks ss], ⟨o, p, kd, ms, v, .inr ⟨_, bind_mem hn hd hk hf, ?_, by simp,
      by simp [bindFrags_role hf]⟩⟩, .inr (.inr ⟨trivial, _, _, _, _, _, _, rfl⟩)⟩
  simp only [hr]
  exact .kid (by simpa [Es.children] using hm) (.kid (by simp [Es.children]) (.refl _ _))

end SvelteStatic.Pkg04State03
