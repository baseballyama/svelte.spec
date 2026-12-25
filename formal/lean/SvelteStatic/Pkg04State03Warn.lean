/-
  Annex D.5 (SvelteStatic), package 04-state-03: `state_referenced_locally` for state variables
  (state.warn.referenced-locally and its exemptions, state.variable.reassigned-export-specifier),
  for every reference in every source that `check` accepts as input.
-/
import SvelteStatic.Pkg04State03Component

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding mem_nodes_iff

variable {u : Source} {f g : Frag} {n m : String} {s b : Span} {k : VarKind} {i anc anc' : List Es}
  {ds : List UDiag} {raw : Bool} {args : List Es}

/-! ## State variables -/

/-- The callee of a rune call of `$state` (`raw` false) or `$state.raw` (`raw` true), whose
    identifier has the span `s` (sec-state-variables). -/
def StateCallee (raw : Bool) (s : Span) (callee : Es) : Prop :=
  (raw = false ∧ callee = .ident "$state" s) ∨
  (raw = true ∧ ∃ ms, callee = .member (.ident "$state" s) [] (.name "raw") ms)

/-- The initializer `i` is a rune call of `$state` or `$state.raw` with the arguments `args`
    (sec-state-variables). -/
def IsStateCall (u : Source) (raw : Bool) (args i : List Es) : Prop :=
  ∃ s callee o cs, i = [.call callee args o cs] ∧ StateCallee raw s callee ∧ u.prog.runeAt s = true

/-- **A state variable** (sec-state-variables): a name, destructured or not, of a declarator whose
    initializer is a rune call of `$state` or `$state.raw`; declared at the span `b` in the
    fragment `g`, where the declarator has the ancestors `anc`. -/
def StateVar (u : Source) (g : Frag) (m : String) (b : Span) (k : VarKind) (raw : Bool)
    (args anc : List Es) : Prop :=
  ∃ i, DeclaredVar u.prog g m b k i anc ∧ IsStateCall u raw args i

theorem stateInit_iff : u.stateInit i = some (raw, args) ↔ IsStateCall u raw args i := by
  constructor
  · intro h
    unfold Source.stateInit at h
    split at h
    · rename_i f args' o cs
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨r, s⟩, h1, h2⟩ := h
      split at h2
      · rename_i hr
        cases h2
        unfold stateCallee at h1
        split at h1
        · cases h1; exact ⟨_, _, _, _, rfl, .inl ⟨rfl, rfl⟩, hr⟩
        · cases h1; exact ⟨_, _, _, _, rfl, .inr ⟨rfl, _, rfl⟩, hr⟩
        · cases h1
      · cases h2
    · cases h
  · rintro ⟨s, callee, o, cs, rfl, ⟨rfl, rfl⟩ | ⟨rfl, ms, rfl⟩, h⟩ <;>
      simp [Source.stateInit, stateCallee, h]

/-! ## Reassignment -/

/-- **A binding is reassigned** (sec-state-variables): it is the target of an assignment expression,
    itself or as an element of a destructuring pattern; the operand of an update expression; the
    expression of a `bind:` directive; or, in runes mode, named by an export specifier of the
    instance script (state.variable.reassigned-export-specifier). -/
inductive Reassigned (u : Source) (b : Span) : Prop
  | assign {f : Frag} {op : String} {t v : Es} {sp s : Span} {anc : List Es} {n : String} :
      Occ u.prog f (.assign op t v sp) anc → (n, s) ∈ boundIds t → Denotes u.prog s b →
      Reassigned u b
  | update {f : Frag} {sp s : Span} {anc : List Es} {n : String} :
      Occ u.prog f (.update (.ident n s) sp) anc → Denotes u.prog s b → Reassigned u b
  | bind {t : TFrag} {n : String} {s : Span} : t ∈ u.template → t.frag.role = .bind →
      t.frag.root = .ident n s → Denotes u.prog s b → Reassigned u b
  | specifier {f : Frag} {ls : List Es} {sp s : Span} {n : String} {d : Decl} : u.runes = true →
      f ∈ u.scripts → f.place = .instanceScript → f.root = .exportNamed ls sp → .ident n s ∈ ls →
      resolveIn u.prog.decls f.ctx.chain n = some d → d.sp = b → Reassigned u b

theorem denotes_iff (hw : u.prog.ok = true) : u.denotes s b = true ↔ Denotes u.prog s b := by
  simp only [Source.denotes, Option.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, h, rfl⟩
    unfold Prog.lookup at h
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨r, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, d, h2, rfl⟩
  · rintro ⟨r, hr, rfl, d, hd, rfl⟩
    exact ⟨d, by rw [lookup_site hw hr, hd], rfl⟩

theorem reassigned_iff (hw : u.prog.ok = true) : u.reassigned b = true ↔ Reassigned u b := by
  simp only [Source.reassigned, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, mem_nodes_iff, Source.specified]
  constructor
  · rintro ((⟨x, ⟨f, anc, h⟩, q, hq, hd⟩ | ⟨t, ht, hr, h⟩) | ⟨hr, f, hf, hp, h⟩)
    · rw [denotes_iff hw] at hd
      unfold writeTargets at hq
      split at hq
      · exact .assign h hq hd
      · simp only [List.mem_singleton] at hq; subst hq; exact .update h hd
      · cases hq
    · split at h
      · rename_i he; exact .bind ht hr he ((denotes_iff hw).mp h)
      · cases h
    · split at h
      · rename_i he
        obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
        split at h
        · simp only [Option.any_eq_true, decide_eq_true_eq] at h
          obtain ⟨d, h1, h2⟩ := h
          exact .specifier hr hf hp he hx h1 h2
        · cases h
      · cases h
  · intro h
    cases h with
    | assign h hq hd =>
      exact .inl (.inl ⟨_, ⟨_, _, h⟩, _, hq, (denotes_iff hw).mpr hd⟩)
    | update h hd =>
      exact .inl (.inl ⟨_, ⟨_, _, h⟩, _, List.mem_singleton.mpr rfl, (denotes_iff hw).mpr hd⟩)
    | bind ht hr he hd =>
      exact .inl (.inr ⟨_, ht, hr, by rw [he]; exact (denotes_iff hw).mpr hd⟩)
    | specifier hr hf hp he hx h1 h2 =>
      refine .inr ⟨hr, _, hf, hp, ?_⟩
      rw [he]
      exact List.any_eq_true.mpr ⟨_, hx, by simp [h1, h2]⟩

/-! ## IsStaticallyNonProxyable -/

/-- IsStaticallyNonProxyable(expression, null) (sec-isstaticallynonproxyable steps 2, 3 and 5). -/
inductive NonProxyable0 : Es → Prop
  | literal (l : JsLiteral) (s : Span) : NonProxyable0 (.lit l s)
  | template (ks : List Es) (s : Span) : NonProxyable0 (.node "TemplateLiteral" ks s)
  | unary (ks : List Es) (s : Span) : NonProxyable0 (.node "UnaryExpression" ks s)
  | binary (ks : List Es) (s : Span) : NonProxyable0 (.node "BinaryExpression" ks s)
  | function (n : List Ident) (ps body : List Es) (eb : Bool) (s : Span) :
      NonProxyable0 (.func .expression n ps body eb s)
  | arrow (n : List Ident) (ps body : List Es) (eb : Bool) (s : Span) :
      NonProxyable0 (.func .arrow n ps body eb s)
  | undefined (s : Span) : NonProxyable0 (.ident "undefined" s)

theorem shape_iff {e : Es} : nonProxyableShape e = true ↔ NonProxyable0 e := by
  constructor
  · intro h
    unfold nonProxyableShape at h
    split at h
    · exact .literal _ _
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (rfl | rfl) | rfl
      · exact .template _ _
      · exact .unary _ _
      · exact .binary _ _
    · exact .function _ _ _ _ _
    · exact .arrow _ _ _ _ _
    · exact .undefined _
    · cases h
  · intro h; cases h <;> simp [nonProxyableShape]

/-- **IsStaticallyNonProxyable(expression, scope)** (sec-isstaticallynonproxyable), with step 4: an
    identifier whose binding `d` is never reassigned and has an initial value (`initOf`: the
    initializer of its declarator or of its const tag) that is an expression for which
    IsStaticallyNonProxyable(that expression, null) holds. -/
inductive NonProxyable (u : Source) : Es → Prop
  | shape {e : Es} : NonProxyable0 e → NonProxyable u e
  | name {n : String} {s : Span} {r : SiteRef} {d : Decl} {x : Es} : r ∈ u.prog.sites → r.sp = s →
      u.prog.resolve r = some d → (d.form = .var_ ∨ d.form = .let_ ∨ d.form = .const_) →
      ¬ Reassigned u d.sp → u.initOf d = [x] → NonProxyable0 x → NonProxyable u (.ident n s)

theorem nonProxyable_iff (hw : u.prog.ok = true) {e : Es} :
    u.nonProxyable e = true ↔ NonProxyable u e := by
  constructor
  · intro h
    simp only [Source.nonProxyable, Bool.or_eq_true] at h
    rcases h with h | h
    · exact .shape (shape_iff.mp h)
    · split at h
      · rename_i n s
        simp only [Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at h
        obtain ⟨d, h1, ⟨h2, h3⟩, h4⟩ := h
        split at h4
        · rename_i x hx
          unfold Prog.lookup at h1
          obtain ⟨r, h5, h6⟩ := Option.bind_eq_some_iff.mp h1
          exact .name (List.mem_of_find?_eq_some h5) (by simpa using List.find?_some h5) h6
            (or_assoc.mp h2) (by rw [← reassigned_iff hw, h3]; simp) hx (shape_iff.mp h4)
        · cases h4
      · cases h
  · intro h
    simp only [Source.nonProxyable, Bool.or_eq_true]
    cases h with
    | shape h => exact .inl (shape_iff.mpr h)
    | name hr hs hd hf hn hi hx =>
      refine .inr ?_
      subst hs
      simp only [Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      refine ⟨_, by rw [lookup_site hw hr, hd], ⟨or_assoc.mpr hf, ?_⟩, ?_⟩
      · rw [← Bool.not_eq_true, reassigned_iff hw]; exact hn
      · rw [hi]; exact shape_iff.mpr hx

/-- Step 4 for a variable of a declarator (sec-isstaticallynonproxyable): an identifier, other than
    `undefined`, that denotes a variable declared with the initializer `x` is statically
    non-proxyable if and only if the variable is never reassigned and `x` is non-proxyable on its
    own. -/
theorem nonProxyable_variable (hw : u.prog.ok = true) {x : Es} (hn : n ≠ "undefined")
    (hv : DeclaredVar u.prog g m b k [x] anc') (hd : Denotes u.prog s b) :
    NonProxyable u (.ident n s) ↔ ¬ Reassigned u b ∧ NonProxyable0 x := by
  obtain ⟨r, d, hr, rfl, hres, _, _, hds, hdf, hdi, _⟩ := hd.decl hw hv
  subst hds
  constructor
  · intro h
    cases h with
    | shape h => cases h; exact absurd rfl hn
    | name hr' hs hres' _ h1 h2 h3 =>
      obtain rfl := site_unique hw hr' hr hs
      rw [hres] at hres'; cases hres'
      simp only [Source.initOf, hdi, List.cons.injEq, and_true] at h2
      subst h2; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact .name hr rfl hres (by rw [hdf]; cases k <;> simp [Es.varForm]) h1
      (by simp [Source.initOf, hdi]) h2

/-- **Locally referenceable** (sec-state-warnings): a raw state variable, a reassigned one, or one
    whose rune call has exactly one argument, not a spread element, that is statically
    non-proxyable. -/
def Referenceable (u : Source) (raw : Bool) (args : List Es) (b : Span) : Prop :=
  raw = true ∨ Reassigned u b ∨ ∃ a, args = [a] ∧ isSpreadArg a = false ∧ NonProxyable u a

theorem referenceable_iff (hw : u.prog.ok = true) :
    u.referenceable raw args b = true ↔ Referenceable u raw args b := by
  simp only [Source.referenceable, Referenceable, Bool.or_eq_true, reassigned_iff hw, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · intro h
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨_, rfl, h.1, (nonProxyable_iff hw).mp h.2⟩
    · cases h
  · rintro ⟨a, rfl, h1, h2⟩
    simp [h1, (nonProxyable_iff hw).mpr h2]

/-! ## The diagnostics -/

theorem ok_of_check (h : check u = .ok ds) : u.ok = true ∧ ds = u.diags := by
  unfold check at h
  split at h
  · exact ⟨by assumption, by cases h; rfl⟩
  · cases h

theorem Source.ok.prog (h : u.ok = true) : u.prog.ok = true := by
  simp only [Source.ok, Bool.and_eq_true] at h; exact h.1.1.1.1

theorem mem_localDiags {c : UCode} : ⟨c, s⟩ ∈ u.localDiags ↔
    c = .es .state_referenced_locally ∧ ∃ f ∈ u.prog.frags, ∃ r ∈ f.sites, r.sp = s ∧
      u.warns f r = true := by
  simp only [Source.localDiags, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, r, hr, h⟩
    split at h
    · rename_i h1
      simp only [Option.some.injEq, UDiag.mk.injEq] at h
      exact ⟨h.1.symm, f, hf, r, hr, h.2, h1⟩
    · cases h
  · rintro ⟨rfl, f, hf, r, hr, rfl, h⟩
    exact ⟨f, hf, r, hr, by rw [ite_eq_left h]⟩

theorem mem_nonReactive {c : UCode} : ⟨c, s⟩ ∈ u.nonReactiveDiags ↔
    c = .base .non_reactive_update ∧ ∃ d ∈ u.prog.decls, d.sp = s ∧ u.runes = true ∧
      u.plain d = true ∧ u.reassigned d.sp = true ∧ u.inTemplate d.sp = true := by
  simp only [Source.nonReactiveDiags, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    split at h
    · rename_i h1
      simp only [Option.some.injEq, UDiag.mk.injEq] at h
      simp only [Bool.and_eq_true] at h1
      exact ⟨h.1.symm, d, hd, h.2, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    · cases h
  · rintro ⟨rfl, d, hd, rfl, h1, h2, h3, h4⟩
    exact ⟨d, hd, by simp [h1, h2, h3, h4]⟩

theorem mem_perf {c : UCode} : ⟨c, s⟩ ∈ u.perfDiags ↔
    ∃ e, c = .es e ∧ ∃ f ∈ u.prog.frags, ⟨e, s⟩ ∈ Es.perfDiags (perfPlace f) f.items := by
  simp only [Source.perfDiags, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨f, hf, d, hd, h⟩
    simp only [UDiag.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, f, hf, hd⟩
  · rintro ⟨e, rfl, f, hf, h⟩
    exact ⟨f, hf, _, h, rfl⟩

theorem perf_code {pl : Es.Place} {A : List Item} {e : ECode} (h : (⟨e, s⟩ : EDiag) ∈ Es.perfDiags pl A) :
    e = .perf_avoid_inline_class ∨ e = .perf_avoid_nested_class := by
  simp only [Es.perfDiags, List.mem_filterMap] at h
  obtain ⟨x, _, h⟩ := h
  split at h
  · split at h
    · simp only [Option.some.injEq, EDiag.mk.injEq] at h; exact .inl h.1.symm
    · cases h
  · split at h <;> (try split at h) <;>
      first | (cases h; done) | (simp only [Option.some.injEq, EDiag.mk.injEq] at h; exact .inr h.1.symm)
  · cases h

/-- `state_referenced_locally` is reported only by the rule of state variables. -/
theorem mem_diags_local : ⟨.es .state_referenced_locally, s⟩ ∈ u.diags ↔
    ∃ f ∈ u.prog.frags, ∃ r ∈ f.sites, r.sp = s ∧ u.warns f r = true := by
  simp only [Source.diags, List.mem_append, mem_localDiags, mem_nonReactive, mem_perf]
  constructor
  · rintro ((h | h) | ⟨e, h1, f, _, h⟩)
    · exact h.2
    · cases h.1
    · cases h1; rcases perf_code h with h | h <;> cases h
  · exact fun h => .inl (.inl ⟨trivial, h⟩)

/-- **[state.warn.referenced-locally].** For every reference `n` at the span `s`, anywhere in a
    Svelte module or a component, that denotes a state variable (destructured or not) declared at
    `b`: the warning `state_referenced_locally` is emitted at the reference if and only if
    * the variable is locally referenceable: raw, reassigned, or with a statically non-proxyable
      argument (state.warn.referenced-locally-object, state.variable.reassigned-export-specifier),
    * the reference reads it: it is not the whole left operand of an assignment nor the operand of an
      update expression,
    * it is not inside an argument of `$derived(...)` or `$inspect(...)`
      (state.warn.referenced-locally-inspect), nor inside a fallback of the pattern of a `$props()`
      declaration (state.warn.referenced-locally-props-fallback),
    * its closest enclosing function is that of the declaration, where the top level counts as one
      function and a class field or static block does not count, and
    * it is not in the template outside every function (state.warn.referenced-locally-closure),
      except in the tags of decl.warn.referenced-locally. -/
theorem referenced_locally_iff (hok : check u = .ok ds) (h : Occ u.prog f (.ident n s) anc)
    (hn : NotSpec anc) (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc)
    (hv : StateVar u g m b k raw args anc') (hd : Denotes u.prog s b) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔
      Referenceable u raw args b ∧
      ¬ Written u.prog s ∧ ¬ InTrackedArgument u.prog s ∧ ¬ InPropsFallback u.prog s ∧
      SameFunction f anc g anc' ∧
      (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨ TagRead u.prog f b) := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  have hw := Source.ok.prog hu
  obtain ⟨i, hv, hi⟩ := hv
  obtain ⟨r, d, hr, hrs, hres, _, hdm, hds, _, hdi, hde⟩ := hd.decl hw hv
  obtain ⟨Q, hQ, hs, hinv⟩ := reach hw h (.inl hn)
  have hsite : ∃ r' ∈ f.sites, r'.sp = s ∧
      r'.ctx.encl.map (·.sp) = funcSpans anc ++ f.ctx.encl.map (·.sp) := by
    cases Q with
    | decl k c e => obtain ⟨_, _, _, h1⟩ := hinv.2.2.2; simp_all [PPos.e]
    | node m st par c e =>
      simp only [PPos.e] at hQ
      subst hQ
      have hm : m ≠ .decl := fun h => hb (hinv.2.2.1 h)
      exact ⟨⟨n, s, c, st, par⟩, hs (by
        cases m <;> first | exact absurd rfl hm | simp [PPos.sites, sw]), rfl, hinv.2.1⟩
  obtain ⟨r', hr', hrs', henc⟩ := hsite
  obtain rfl := site_unique hw (mem_sites.mpr ⟨f, h.1, hr'⟩) hr (by rw [hrs, hrs'])
  obtain ⟨t, dsp, dcls, vsp, rest, hanc', hocc', hbt⟩ := hv
  have hsame := same_iff hw h hocc'
  have hplace : (f.place = .template → (∃ F ∈ anc, isFunc F = true) ∨ TagRead u.prog f b) ↔
      (!decide (f.place = .template) || decide (r'.ctx.encl.length > f.ctx.encl.length) ||
        u.prog.tagReads f d) = true := by
    have hlen : r'.ctx.encl.length = (anc.filter isFunc).length + f.ctx.encl.length := by
      have := congrArg List.length henc
      simpa [funcSpans] using this
    have hfun : (∃ F ∈ anc, isFunc F = true) ↔ r'.ctx.encl.length > f.ctx.encl.length := by
      rw [hlen]
      constructor
      · rintro ⟨F, h1, h2⟩
        have := List.length_pos_of_mem (List.mem_filter.mpr ⟨h1, h2⟩)
        omega
      · intro h1
        obtain ⟨F, hF⟩ := List.exists_mem_of_length_pos (show 0 < (anc.filter isFunc).length by omega)
        exact ⟨F, (List.mem_filter.mp hF).1, (List.mem_filter.mp hF).2⟩
    have htag : TagRead u.prog f b ↔ u.prog.tagReads f d = true := by
      simp only [Prog.tagReads, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨d', hd', h1, h2⟩
        obtain rfl := decl_unique hw hd' hdm (by rw [h1, hds])
        exact h2
      · exact fun h2 => ⟨d, hdm, hds, h2⟩
    rw [hfun, htag]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hp : f.place = .template <;> simp [hp]
  rw [← written_iff, ← inTrackedArg_iff, ← inPropsFallback_iff, ← hsame, hplace, mem_diags_local]
  have hwarn : u.warns f r' = true ↔ (Referenceable u raw args b ∧
      ¬ u.prog.written s = true ∧ ¬ u.prog.inTrackedArg s = true ∧
      ¬ u.prog.inPropsFallback s = true ∧ (funcSpans anc ++ f.ctx.encl.map (·.sp)).head? =
        (funcSpans anc' ++ g.ctx.encl.map (·.sp)).head? ∧
      (!decide (f.place = .template) || decide (r'.ctx.encl.length > f.ctx.encl.length) ||
        u.prog.tagReads f d) = true) := by
    have h1 : u.stateInit d.init = some (raw, args) := by rw [hdi]; exact stateInit_iff.mpr hi
    simp only [Source.warns, hres, h1, henc, hde, hrs', hds, Bool.and_eq_true,
      Bool.not_eq_true', Bool.not_eq_true, decide_eq_true_eq, and_assoc, referenceable_iff hw]
  constructor
  · rintro ⟨f', hf', r, hr1, hr2, h1⟩
    obtain rfl := site_unique hw (mem_sites.mpr ⟨f', hf', hr1⟩) hr (by rw [hr2, hrs])
    obtain rfl := frag_unique hw hf' h.1 hr1 hr'
    exact hwarn.mp h1
  · exact fun h1 => ⟨f, h.1, r', hr', hrs', hwarn.mpr h1⟩

/-- **One warning for each reference** (state.warn.referenced-locally): no two warnings
    `state_referenced_locally` are at the same reference. -/
theorem referenced_locally_once (hok : check u = .ok ds) :
    ((ds.filter (fun d => decide (d.code = .es .state_referenced_locally))).map (·.span)).Nodup := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  have hw := Source.ok.prog hu
  have h1 : u.nonReactiveDiags.filter (fun d => decide (d.code = .es .state_referenced_locally)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    rintro ⟨c, s⟩ h hc
    cases hc; cases (mem_nonReactive.mp h).1
  have h2 : u.perfDiags.filter (fun d => decide (d.code = .es .state_referenced_locally)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    rintro ⟨c, s⟩ h hc
    cases hc; obtain ⟨_, h1, f, _, h⟩ := mem_perf.mp h; cases h1
    rcases perf_code h with h | h <;> cases h
  have h3 : ∀ (f : Frag) (l : List SiteRef), ((l.filterMap (fun r => if u.warns f r then
      some (⟨.es .state_referenced_locally, r.sp⟩ : UDiag) else none)).map (·.span)).Sublist
      (l.map (·.sp)) := by
    intro f l
    induction l with
    | nil => exact .slnil
    | cons r l ih =>
      cases h : u.warns f r
      · simpa [List.filterMap_cons, h] using ih.cons _
      · simpa [List.filterMap_cons, h] using ih
  have h4 : ∀ fs : List Frag, ((fs.flatMap (fun f => f.sites.filterMap (fun r => if u.warns f r then
      some (⟨.es .state_referenced_locally, r.sp⟩ : UDiag) else none))).map (·.span)).Sublist
      ((fs.flatMap Frag.sites).map (·.sp)) := by
    intro fs
    induction fs with
    | nil => exact .slnil
    | cons f fs ih =>
      simp only [List.flatMap_cons, List.map_append]
      exact (h3 f _).append ih
  simp only [Source.diags, List.filter_append, h1, h2, List.append_nil]
  simp only [Prog.ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact ((List.filter_sublist.map _).trans (h4 u.prog.frags)).nodup hw.1.1.1.2

/-- **Only state variables cause it**: every warning of the rule is at a reference that denotes a
    declaration whose initializer is a rune call of `$state` or `$state.raw`
    (state.warn.referenced-locally). -/
theorem referenced_only_state (hok : check u = .ok ds)
    (h : ⟨.es .state_referenced_locally, s⟩ ∈ ds) :
    ∃ r ∈ u.prog.sites, r.sp = s ∧ ∃ d, u.prog.resolve r = some d ∧
      ∃ raw args, IsStateCall u raw args d.init := by
  obtain ⟨_, rfl⟩ := ok_of_check hok
  obtain ⟨f, hf, r, hr, hs, h⟩ := mem_diags_local.mp h
  refine ⟨r, mem_sites.mpr ⟨f, hf, hr⟩, hs, ?_⟩
  unfold Source.warns at h
  split at h
  · cases h
  · rename_i d hd
    split at h
    · cases h
    · rename_i raw args hi
      exact ⟨d, hd, raw, args, stateInit_iff.mp hi⟩

/-- **The declaration itself is not a reference** (state.warn.referenced-locally: "that is not the
    declaration of `v` itself"): no warning is at the name that a declarator declares. -/
theorem declaration_no_warning (hok : check u = .ok ds) (hv : DeclaredVar u.prog g m b k i anc') :
    ⟨.es .state_referenced_locally, b⟩ ∉ ds := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  intro h
  obtain ⟨f, hf, r, hr, hs, _⟩ := mem_diags_local.mp h
  obtain ⟨d, hd, _, h1, _⟩ := hv.decl (Source.ok.prog hu)
  simp only [Source.ok, Bool.and_eq_true, List.all_eq_true] at hu
  have := hu.1.1.1.2 r (mem_sites.mpr ⟨f, hf, hr⟩)
  rw [spanIn_iff.mpr (List.mem_map.mpr ⟨d, hd, by rw [h1, hs]⟩)] at this
  cases this

/-- **An export specifier does not read its variable** (state.warn.referenced-locally): no warning is
    at the local name of an export specifier. -/
theorem specifier_no_warning (hok : check u = .ok ds) {ls : List Es} {sp : Span}
    (h : Occ u.prog f (.exportNamed ls sp) anc) (hl : .ident n s ∈ ls) :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  obtain ⟨hu, rfl⟩ := ok_of_check hok
  intro hm
  obtain ⟨f', hf, r, hr, hs, _⟩ := mem_diags_local.mp hm
  simp only [Source.ok, Bool.and_eq_true, List.all_eq_true] at hu
  have := hu.1.1.2 r (mem_sites.mpr ⟨f', hf, hr⟩) _ (mem_nodes_iff.mpr ⟨_, _, h⟩)
  simp only [hs] at this
  rw [spanIn_iff.mpr (mem_identSpans.mpr ⟨_, hl, n, .refl _⟩)] at this
  cases this

section Exemptions

variable (hok : check u = .ok ds) (h : Occ u.prog f (.ident n s) anc) (hn : NotSpec anc)
  (hb : ¬ BindPos (f.role.isPattern = true) (.ident n s) anc)
  (hv : StateVar u g m b k raw args anc') (hd : Denotes u.prog s b)
include hok h hn hb hv hd

/-- **[state.warn.referenced-locally-closure]**, nested functions: when the closest function around
    a reference (`F`) does not contain the declaration of the state variable, there is no
    warning. -/
theorem closure_no_warning {F : Es} (hF : (anc.filter isFunc).head? = some F) (ho : F ∉ anc') :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [referenced_locally_iff hok h hn hb hv hd]
  rintro ⟨_, _, _, _, h1, _⟩
  unfold SameFunction at h1
  rw [hF] at h1
  cases hG : (anc'.filter isFunc).head? with
  | none => rw [hG] at h1; exact h1
  | some G =>
    rw [hG] at h1
    simp only at h1
    subst h1
    exact ho ((List.mem_filter.mp (List.mem_of_head? hG)).1)

/-- **[state.warn.referenced-locally-closure]**, the template: a reference in the template outside
    every function causes no warning, in every place but the tags that
    decl.warn.referenced-locally names. -/
theorem template_no_warning (hp : f.place = .template) (hF : ∀ F ∈ anc, isFunc F = false)
    (ht : ¬ TagRead u.prog f b) : ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [referenced_locally_iff hok h hn hb hv hd]
  rintro ⟨_, _, _, _, _, h1⟩
  rcases h1 hp with ⟨F, h2, h3⟩ | h1
  · rw [hF F h2] at h3; cases h3
  · exact ht h1

/-- **[state.warn.referenced-locally-object].** A reference to a variable of `$state` that is never
    reassigned, and whose rune call has no argument or an argument that is not statically
    non-proxyable, causes no warning. -/
theorem object_no_warning (hr : raw = false) (hre : ¬ Reassigned u b)
    (ha : args = [] ∨ ∃ a, args = [a] ∧ ¬ NonProxyable u a) :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [referenced_locally_iff hok h hn hb hv hd]
  rintro ⟨h1 | h1 | ⟨a, h1, _, h2⟩, _⟩
  · rw [hr] at h1; cases h1
  · exact hre h1
  · rcases ha with rfl | ⟨a', rfl, h3⟩
    · cases h1
    · cases h1; exact h3 h2

/-- **[state.warn.referenced-locally-props-fallback].** A reference inside a fallback value of the
    pattern of a `$props()` declaration causes no warning. (A fallback of the pattern of another
    declaration is a read like any other: `referenced_locally_iff`.) -/
theorem props_fallback_no_warning (hf : InPropsFallback u.prog s) :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [referenced_locally_iff hok h hn hb hv hd]
  exact fun h1 => h1.2.2.2.1 hf

/-- **[state.warn.referenced-locally-inspect].** A reference inside an argument of a rune call
    `$inspect(...)` (that of `$inspect(...).with(fn)` included) causes no warning. -/
theorem inspect_no_warning {g' : Frag} {s' cs : Span} {as : List Es} {o : Bool} {ac : List Es}
    {a : Es} (hr : u.prog.runeAt s' = true)
    (hc : Occ u.prog g' (.call (.ident "$inspect" s') as o cs) ac) (ha : a ∈ as)
    (hs : Sub (.ident n s) a) : ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [referenced_locally_iff hok h hn hb hv hd]
  exact fun h1 => h1.2.2.1 ⟨g', _, s', as, o, cs, ac, a, n, .inr rfl, hr, hc, ha, hs⟩

/-- **[state.variable.reassigned-export-specifier]**, `state_referenced_locally`: a state variable
    that an export specifier `export { v }` or `export { v as w }` of the instance script names, in
    runes mode, counts as reassigned: a read of it in the function of its declaration warns whatever
    the argument of `$state` is, although nothing assigns the variable. (For a read that precedes
    the specifier the result is implementation-defined; the model warns.) -/
theorem specifier_referenced {f' : Frag} {ls : List Es} {sp s' : Span} {l : String} {d : Decl}
    (hru : u.runes = true) (hf : f' ∈ u.scripts) (hp : f'.place = .instanceScript)
    (he : f'.root = .exportNamed ls sp) (hl : .ident l s' ∈ ls)
    (hres : resolveIn u.prog.decls f'.ctx.chain l = some d) (hds : d.sp = b)
    (hw : ¬ Written u.prog s) (ht : ¬ InTrackedArgument u.prog s) (hpf : ¬ InPropsFallback u.prog s)
    (hsf : SameFunction f anc g anc') (hpl : f.place ≠ .template) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds :=
  (referenced_locally_iff hok h hn hb hv hd).mpr
    ⟨.inr (.inl (.specifier hru hf hp he hl hres hds)), hw, ht, hpf, hsf, fun h => absurd h hpl⟩

end Exemptions

/-- The arguments that state.warn.referenced-locally-object names are not statically non-proxyable:
    an object literal, an array literal, a call, a `new` expression, and a member access. -/
theorem not_nonProxyable {e : Es} (h : (∃ ks s, e = .node "ObjectExpression" ks s) ∨
    (∃ ks s, e = .node "ArrayExpression" ks s) ∨ (∃ f as o s, e = .call f as o s) ∨
    (∃ f as s, e = .new f as s) ∨ ∃ o p k s, e = .member o p k s) : ¬ NonProxyable u e := by
  rintro (h' | _)
  · rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ <;> simp [← shape_iff, nonProxyableShape] at h'
  · rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
      cases h

end SvelteStatic.Pkg04State03
