/-
  Annex D.5 (SvelteStatic), package 06-props-03: the theorems about `state_referenced_locally` for
  the bindings of a props declaration and for reassigned state variables
  (props.warn.referenced-locally, props.warn.referenced-locally-inspect,
  inspect.no-referenced-locally), for every reference of every input that `check` accepts.
-/
import SvelteStatic.Pkg06Props03Errors

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01
open SvelteStatic.Unified hiding isFunc

variable {y : XCtx} {keys : List KeyEntry} {p : Prog} {f g : Frag} {n m : String} {s b : Span}
  {t : Es} {i anc rest : List Es} {ds : List UDiag} {k : VarKind} {vk : BindKind}

/-! ## The declarations -/

theorem boundIdsL_mem : ∀ {es : List Es} {e : Es}, e ∈ es → (n, b) ∈ boundIds e → (n, b) ∈ boundIdsL es
  | c :: es, e, h, h' => by
    simp only [boundIdsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl h'
    · exact .inr (boundIdsL_mem h h')

/-- A binding of a props declaration is a name that its pattern binds (ECMA-262 BoundNames). -/
theorem BindsAs.bound (h : BindsAs p t b vk) : ∃ n, (n, b) ∈ boundIds t := by
  cases vk with
  | whole => obtain ⟨n, rfl⟩ := h; exact ⟨n, .head _⟩
  | rest =>
    obtain ⟨ps, sp, n, rsp, rfl, h⟩ := h
    exact ⟨n, boundIdsL_mem h (by simp [boundIds])⟩
  | prop =>
    obtain ⟨ps, sp, ke, v, psp, n, rfl, h, rfl | ⟨d, dsp, rfl, _⟩⟩ := h
    · exact ⟨n, boundIdsL_mem h (by simp [boundIds])⟩
    · exact ⟨n, boundIdsL_mem h (by simp [boundIds])⟩
  | bindable =>
    obtain ⟨ps, sp, ke, v, psp, n, rfl, h, d, dsp, rfl, _⟩ := h
    exact ⟨n, boundIdsL_mem h (by simp [boundIds])⟩

theorem ScriptDecl.declared (h : ScriptDecl p g k t i rest) (hb : (n, b) ∈ boundIds t) :
    ∃ dcls vsp, DeclaredVar p g n b k i (.varDecl k dcls vsp :: rest) := by
  obtain ⟨_, dcls, vsp, dsp, hocc, hd⟩ := h
  exact ⟨dcls, vsp, t, dsp, dcls, vsp, rest, rfl,
    ⟨hocc.1, hocc.2.trans (.kid (y := .declarator t i dsp) hd (.refl _ _))⟩, hb⟩

/-! ## Reassigned state variables -/

/-- The identifier at the span `s` is an assigned name (sec-assignednames), or it is the expression of
    a `bind:` directive. -/
def WrittenId (p : Prog) (s : Span) : Prop := AssignedName p s ∨ Bound p s

/-- The variable declared at `b` is reassigned (sec-state-variables): an assignment or a binding
    denotes it. -/
def Reassigned (p : Prog) (b : Span) : Prop := ∃ s, WrittenId p s ∧ Denotes p s b

theorem mem_writtenIds : s ∈ writtenIds p ↔ WrittenId p s := by
  simp only [writtenIds, List.mem_append, List.mem_filterMap]
  refine or_congr mem_assignedNames ⟨?_, ?_⟩
  · rintro ⟨f, hf, h⟩
    split at h
    · rename_i n s' hr he; cases h; exact ⟨f, hf, n, hr, he⟩
    · cases h
  · rintro ⟨f, hf, n, hr, he⟩
    exact ⟨f, hf, by simp [hr, he]⟩

theorem isReassigned_iff (hw : p.ok = true) : isReassigned p b = true ↔ Reassigned p b := by
  simp only [isReassigned, List.any_eq_true, mem_writtenIds, lookup_iff hw, decide_eq_true_eq]
  exact Iff.rfl

theorem mem_stateBinds : b ∈ stateBinds p ↔ ∃ g k t i rest n, ScriptDecl p g k t i rest ∧
    IsRuneInit p "$state" i ∧ (n, b) ∈ boundIds t := by
  simp only [stateBinds, List.mem_flatMap]
  constructor
  · rintro ⟨⟨t, i⟩, h1, h2⟩
    dsimp only at h2
    split at h2
    · rename_i h3
      obtain ⟨⟨n, b'⟩, h4, rfl⟩ := List.mem_map.mp h2
      obtain ⟨g, k, rest, h⟩ := mem_scriptDeclarators.mp h1
      exact ⟨g, k, t, i, rest, n, h, runeInit_iff.mp h3, h4⟩
    · cases h2
  · rintro ⟨g, k, t, i, rest, n, h, h1, h2⟩
    refine ⟨(t, i), mem_scriptDeclarators.mpr ⟨g, k, rest, h⟩, ?_⟩
    dsimp only
    rw [ite_eq_left (runeInit_iff.mpr h1)]
    exact List.mem_map.mpr ⟨_, h2, rfl⟩

/-! ## Which variables the warning is about -/

/-- For a binding of a props declaration, the variable is one of the rule exactly when it is not a
    bindable prop (props.warn.referenced-locally). -/
theorem isLocal_props (hw : okInput keys p = true) (hv : PropsDecl p g k t rest)
    (ht : BindsAs p t b vk) : isLocal p b = true ↔ vk ≠ .bindable := by
  have hm : (b, vk) ∈ propsBinds p := mem_propsBinds.mpr ⟨g, k, t, rest, hv, ht⟩
  have hnd := List.nodup_append.mp (ok_binds hw)
  simp only [isLocal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    spanIn_iff, bne_iff_ne]
  constructor
  · rintro (⟨x, hx, rfl, h⟩ | ⟨h, _⟩)
    · have := eq_of_nodup_map hnd.1 hm hx rfl
      rw [← this] at h; exact h
    · exact absurd rfl (hnd.2.2 b (List.mem_map.mpr ⟨_, hm, rfl⟩) b h)
  · exact fun h => .inl ⟨_, hm, rfl, h⟩

/-- For a state variable of the instance script, the variable is one of the rule as this package
    states it exactly when it is reassigned (inspect.no-referenced-locally). -/
theorem isLocal_state (hw : okInput keys p = true) (hv : ScriptDecl p g k t i rest)
    (hi : IsRuneInit p "$state" i) (ht : (m, b) ∈ boundIds t) :
    isLocal p b = true ↔ Reassigned p b := by
  have hm : b ∈ stateBinds p := mem_stateBinds.mpr ⟨g, k, t, i, rest, m, hv, hi, ht⟩
  have hnd := List.nodup_append.mp (ok_binds hw)
  simp only [isLocal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    spanIn_iff, bne_iff_ne, isReassigned_iff (ok_prog hw)]
  constructor
  · rintro (⟨x, hx, rfl, h⟩ | ⟨_, h⟩)
    · exact absurd rfl (hnd.2.2 _ (List.mem_map.mpr ⟨_, hx, rfl⟩) _ hm)
    · exact h
  · exact fun h => .inr ⟨hm, h⟩

/-! ## The warning -/

/-- Where the warning is reported, whatever the reference is. -/
theorem warn_mem (hok : check y keys p = .ok ds) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔ ∃ r ∈ p.sites, r.sp = s ∧ warns p r = true := by
  obtain ⟨hw, rfl⟩ := ok_of_check hok
  rw [mem_diags, mem_memberDiags (ok_prog hw), mem_idDiags, mem_customElementDiags, mem_localDiags]
  simp only [mem_targetDiags]
  constructor
  · rintro (⟨f, k, t, r, h, h1 | ⟨ps, sp, ke, v, rfl, h2, h1 | h1⟩⟩ | h |
      ⟨d, _, _, h | h⟩ | h | h)
    · cases h1.1
    · cases h1.1
    · cases h1.1
    · cases h.1
    · cases h.1
    · cases h.2
    · cases h.1
    · exact h.2
  · exact fun h => .inr (.inr (.inr (.inr ⟨trivial, h⟩)))

/-- The warning at a reference to a variable of a declarator of the instance script. -/
theorem warn_iff (hok : check y keys p = .ok ds) (h : Occ p f (.ident n s) anc) (hn : NotSpec anc)
    (hb : ¬BindPos (f.role.isPattern = true) (.ident n s) anc) (hv : ScriptDecl p g k t i rest)
    (ht : (m, b) ∈ boundIds t) (hd : Denotes p s b) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔ isLocal p b = true ∧ ¬Written p s ∧
      ¬InArgument p (.ident n s :: anc) ∧ ¬InPropsFallback p s ∧ SameFunction f anc g rest := by
  obtain ⟨hw, _⟩ := ok_of_check hok
  have hp := ok_prog hw
  obtain ⟨dcls, vsp, hv⟩ := hv.declared ht
  obtain ⟨r, d, hr, hrs, hres, _, _, hds, _, _, hde⟩ := hd.decl hp hv
  -- the site of the occurrence
  obtain ⟨Q, hQ, hs, hinv⟩ := reach hp h (.inl hn)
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
  obtain rfl := site_unique hp (mem_sites.mpr ⟨f, h.1, hr'⟩) hr (by rw [hrs, hrs'])
  obtain ⟨t', dsp, dcls', vsp', rest', hanc', hocc', _⟩ := hv
  have hsame : (funcSpans anc ++ f.ctx.encl.map (·.sp)).head? =
      (funcSpans (.varDecl k dcls vsp :: rest) ++ g.ctx.encl.map (·.sp)).head? ↔
        SameFunction f anc g rest := by
    rw [same_iff hp h hocc']
    exact Iff.rfl
  rw [warn_mem hok, ← written_iff, ← inArgument_iff (ok_idents hw) h, ← inTrackedArg_iff,
    ← inPropsFallback_iff, ← hsame]
  have hwarn : warns p r' = true ↔ (isLocal p b = true ∧ ¬p.written s = true ∧
      ¬p.inTrackedArg s = true ∧ ¬p.inPropsFallback s = true ∧
      (funcSpans anc ++ f.ctx.encl.map (·.sp)).head? =
        (funcSpans (.varDecl k dcls vsp :: rest) ++ g.ctx.encl.map (·.sp)).head?) := by
    simp only [warns, hres, henc, hde, hrs', hds, Bool.and_eq_true, Bool.not_eq_true',
      Bool.not_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨r, hr1, hr2, h1⟩
    obtain rfl := site_unique hp hr1 hr (by rw [hr2, hrs])
    exact hwarn.mp h1
  · exact fun h1 => ⟨r', hr, hrs', hwarn.mpr h1⟩

/-- **[props.warn.referenced-locally].** For every reference, anywhere in the component, that denotes
    a binding of a props declaration (a prop, a bindable prop, the rest binding, or the binding of
    the identifier form): `state_referenced_locally` is reported at the reference exactly when
    * the binding is not that of a bindable prop,
    * the reference is a read: not the left operand of an assignment nor the operand of an update
      expression,
    * it is not inside an argument of a rune call `$derived(...)` or `$inspect(...)`, that is, none of
      its ancestors, and not itself, is an argument of such a call,
    * it is not inside a fallback expression of a props declaration, and
    * the innermost function around it is the innermost function around the declaration, or both are
      at the top level of the same script. -/
theorem props_referenced_locally_iff (hok : check y keys p = .ok ds) (h : Occ p f (.ident n s) anc)
    (hn : NotSpec anc) (hb : ¬BindPos (f.role.isPattern = true) (.ident n s) anc)
    (hv : PropsDecl p g k t rest) (ht : BindsAs p t b vk) (hd : Denotes p s b) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔ vk ≠ .bindable ∧ ¬Written p s ∧
      ¬InArgument p (.ident n s :: anc) ∧ ¬InPropsFallback p s ∧ SameFunction f anc g rest := by
  obtain ⟨i, hsd, hi⟩ := id hv
  obtain ⟨m, hm⟩ := ht.bound
  rw [warn_iff hok h hn hb hsd hm hd, isLocal_props (ok_of_check hok).1 hv ht]

/-- The rule for a reassigned state variable of the instance script (inspect.no-referenced-locally,
    state.warn.referenced-locally): the same conditions on the reference. Without an `$inspect` call
    around it, such a read at the top level of the script does cause the warning. -/
theorem state_referenced_locally_iff (hok : check y keys p = .ok ds) (h : Occ p f (.ident n s) anc)
    (hn : NotSpec anc) (hb : ¬BindPos (f.role.isPattern = true) (.ident n s) anc)
    (hv : ScriptDecl p g k t i rest) (hi : IsRuneInit p "$state" i) (ht : (m, b) ∈ boundIds t)
    (hr : Reassigned p b) (hd : Denotes p s b) :
    ⟨.es .state_referenced_locally, s⟩ ∈ ds ↔ ¬Written p s ∧
      ¬InArgument p (.ident n s :: anc) ∧ ¬InPropsFallback p s ∧ SameFunction f anc g rest := by
  rw [warn_iff hok h hn hb hv ht hd, isLocal_state (ok_of_check hok).1 hv hi ht]
  exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

/-! ## `$inspect` -/

/-- **[inspect.no-referenced-locally] and [props.warn.referenced-locally-inspect].** No identifier
    inside an argument of a rune call `$inspect(...)`, at any depth and wherever the call is, causes
    `state_referenced_locally`: neither a prop nor a reassigned state variable. The call of the `.with`
    form is such a call too (`inspect_with_argument`). -/
theorem inspect_argument (hok : check y keys p = .ok ds) {is : Span} {args : List Es} {o : Bool}
    {cs : Span} {a : Es} (h : Occ p f (.call (.ident "$inspect" is) args o cs) anc)
    (hr : p.runeAt is = true) (ha : a ∈ args) (hs : Sub (.ident n s) a) :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds := by
  rw [warn_mem hok]
  rintro ⟨r, _, rfl, h1⟩
  have h2 : p.inTrackedArg r.sp = true :=
    inTrackedArg_iff.mpr ⟨f, _, is, args, o, cs, anc, a, n, .inr rfl, hr, h, ha, hs⟩
  unfold warns at h1
  split at h1
  · cases h1
  · simp [h2] at h1

/-- The call `$inspect(...args).with(...cbs)` (sec-inspect-rune). -/
def withForm (is : Span) (args cbs : List Es) (o o' : Bool) (cs ms ws : Span) : Es :=
  .call (.member (.call (.ident "$inspect" is) args o cs) [] (.name "with") ms) cbs o' ws

/-- **[props.warn.referenced-locally-inspect]**, the first sentence for the `.with` form: no
    identifier inside an argument of the `$inspect` call of `$inspect(...).with(...)` causes
    `state_referenced_locally`. -/
theorem inspect_with_argument (hok : check y keys p = .ok ds) {is : Span} {args cbs : List Es}
    {o o' : Bool} {cs ms ws : Span} {a : Es} (h : Occ p f (withForm is args cbs o o' cs ms ws) anc)
    (hr : p.runeAt is = true) (ha : a ∈ args) (hs : Sub (.ident n s) a) :
    ⟨.es .state_referenced_locally, s⟩ ∉ ds :=
  inspect_argument hok ⟨h.1, h.2.trans (.kid (.head _) (.kid (.head _) (.refl _ _)))⟩ hr ha hs

/-- **[props.warn.referenced-locally-inspect]**, the second sentence: the callback expression of the
    `.with` form is not exempt. For a node inside the callback expression, `inner` being the path from
    the node up to the callback expression, the call of `.with` adds no exemption: the node is inside
    an argument of `$derived` or `$inspect` exactly when there is such a call inside the callback
    expression itself, or around the whole `.with` call. -/
theorem with_callback_not_exempt {is : Span} {args cbs : List Es} {o o' : Bool} {cs ms ws : Span}
    {inner : List Es} : InArgument p (inner ++ withForm is args cbs o o' cs ms ws :: rest) ↔
      InArgument p inner ∨ InArgument p (withForm is args cbs o o' cs ms ws :: rest) := by
  constructor
  · rintro ⟨a, k, s', args', o1, sp, hk, hr, ha, pre, post, hp⟩
    have hp' : pre ++ ([a, .call (.ident k s') args' o1 sp] ++ post) =
        inner ++ withForm is args cbs o o' cs ms ws :: rest := by simpa using hp.symm
    rcases List.append_eq_append_iff.mp hp' with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
    · -- the pair is after `pre`; `inner = pre ++ q`
      match q, h1, h2 with
      | [], h1, h2 =>
        exact .inr ⟨a, k, s', args', o1, sp, hk, hr, ha, [], post, by simpa using h2.symm⟩
      | [c], h1, h2 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        exact absurd h2.2.1 (by simp [withForm])
      | c :: c' :: q, h1, h2 =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl, _⟩ := h2
        exact .inl ⟨_, k, s', args', o1, sp, hk, hr, ha, pre, q, h1⟩
    · exact .inr ⟨a, k, s', args', o1, sp, hk, hr, ha, q, post, by simpa using h2⟩
  · rintro (⟨a, k, s', args', o1, sp, hk, hr, ha, pre, post, hp⟩ |
      ⟨a, k, s', args', o1, sp, hk, hr, ha, pre, post, hp⟩)
    · exact ⟨a, k, s', args', o1, sp, hk, hr, ha, pre,
        post ++ withForm is args cbs o o' cs ms ws :: rest, by rw [hp]; simp⟩
    · exact ⟨a, k, s', args', o1, sp, hk, hr, ha, inner ++ pre, post, by rw [hp]; simp⟩

mutual

theorem fallbacks_sub : ∀ {t v : Es}, v ∈ fallbacks t → Sub v t
  | .objectPat ps _, v, h => by
    obtain ⟨e, he, h⟩ := fallbacksL_sub (es := ps) (by simpa [fallbacks] using h)
    exact .child (by simpa [Unified.children] using he) h
  | .arrayPat ps _, v, h => by
    obtain ⟨e, he, h⟩ := fallbacksL_sub (es := ps) (by simpa [fallbacks] using h)
    exact .child (by simpa [Unified.children] using he) h
  | .property ke e _, v, h =>
    .child (c := e) (by simp [Unified.children]) (fallbacks_sub (by simpa [fallbacks] using h))
  | .defaultVal t e _, v, h => by
    simp only [fallbacks, List.mem_cons] at h
    rcases h with rfl | h
    · exact .child (c := v) (by simp [Unified.children]) (.refl _)
    · exact .child (c := t) (by simp [Unified.children]) (fallbacks_sub h)
  | .rest a _, v, h =>
    .child (c := a) (by simp [Unified.children]) (fallbacks_sub (by simpa [fallbacks] using h))
  | .ident .., _, h | .leaf .., _, h | .lit .., _, h | .node .., _, h
  | .call .., _, h | .new .., _, h | .member .., _, h
  | .assign .., _, h | .update .., _, h | .await .., _, h
  | .func .., _, h | .cls .., _, h | .field .., _, h
  | .method .., _, h | .staticBlock .., _, h
  | .varDecl .., _, h | .declarator .., _, h
  | .block .., _, h | .forStmt .., _, h | .forInOf .., _, h
  | .catchClause .., _, h | .switchStmt .., _, h
  | .labeled .., _, h | .importDecl .., _, h
  | .exportNamed .., _, h => by simp [fallbacks] at h

theorem fallbacksL_sub : ∀ {es : List Es} {v : Es}, v ∈ fallbacksL es → ∃ e ∈ es, Sub v e
  | [], _, h => by simp [fallbacksL] at h
  | e :: es, v, h => by
    simp only [fallbacksL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, .head _, fallbacks_sub h⟩
    · obtain ⟨e', he, h⟩ := fallbacksL_sub h
      exact ⟨e', .tail _ he, h⟩

end

theorem sub_trans {a c e : Es} (h : Sub a c) (h' : Sub c e) : Sub a e := by
  obtain ⟨_, h1⟩ := under_of_sub h' []
  obtain ⟨_, h2⟩ := under_of_sub h _
  exact (h1.trans h2).sub

/-- A reference whose ancestors are neither assignments, updates nor declarators is a read outside
    every fallback (props.warn.referenced-locally). -/
theorem plain_read (hnd : (p.frags.flatMap (fun f => idents f.root)).Nodup)
    (h : Occ p f (.ident n s) anc) (h1 : ∀ op t v sp, .assign op t v sp ∉ anc)
    (h2 : ∀ t sp, .update t sp ∉ anc) (h3 : ∀ t i sp, .declarator t i sp ∉ anc) :
    ¬Written p s ∧ ¬InPropsFallback p s := by
  have key : ∀ {a C : Es}, StepIn (.ident n s :: anc) a C → C ∈ anc := by
    rintro a C ⟨pre, post, hp⟩
    cases pre with
    | nil => cases hp; exact .head _
    | cons q pre => cases hp; simp
  constructor
  · rintro ⟨g, x, anc', m, ho, ⟨op, v, sp, rfl⟩ | ⟨sp, rfl⟩⟩
    · exact h1 _ _ _ _ (key (path_unique hnd h ho (a := .ident m s) (by simp [Es.children]) (.refl _)))
    · exact h2 _ _ (key (path_unique hnd h ho (a := .ident m s) (by simp [Es.children]) (.refl _)))
  · rintro ⟨g, t, s', args, o, cs, dsp, anc', v, m, _, ho, hv, hs⟩
    exact h3 _ _ _ (key (path_unique hnd h ho (a := t) (by simp [Es.children])
      (sub_trans hs (fallbacks_sub hv))))

/-- **[props.warn.referenced-locally-inspect]**, the second sentence for a callback expression that is
    an identifier: in the statement `$inspect(...).with(x)` at the top level of the script that declares
    the props, where `x` denotes a prop that is not bindable, the rest binding or the binding of the
    identifier form, the warning is reported at `x`. -/
theorem with_callback_warns (hok : check y keys p = .ok ds) {is : Span} {args cbs : List Es}
    {o o' : Bool} {cs ms ws es : Span} (hf : f ∈ p.frags)
    (he : f.root = .node "ExpressionStatement" [withForm is args cbs o o' cs ms ws] es)
    (hc : .ident n s ∈ cbs) (hv : PropsDecl p g k t rest) (ht : BindsAs p t b vk)
    (hvk : vk ≠ .bindable) (hd : Denotes p s b) (hrest : ∀ F ∈ rest, isFunc F = false)
    (htop : f.ctx.encl = g.ctx.encl) : ⟨.es .state_referenced_locally, s⟩ ∈ ds := by
  have hocc : Occ p f (.ident n s) [withForm is args cbs o o' cs ms ws, f.root] :=
    ⟨hf, .kid (y := withForm is args cbs o o' cs ms ws) (by rw [he]; exact .head _)
      (.kid (.tail _ hc) (.refl _ _))⟩
  have hread := plain_read (ok_idents (ok_of_check hok).1) hocc
    (by rw [he]; simp [withForm]) (by rw [he]; simp [withForm]) (by rw [he]; simp [withForm])
  refine (props_referenced_locally_iff hok hocc (by simp [NotSpec, withForm])
    (by simp [BindPos, withForm]) hv ht hd).mpr ⟨hvk, hread.1, ?_, hread.2, ?_⟩
  · have := (with_callback_not_exempt (p := p) (is := is) (args := args) (cbs := cbs) (o := o)
      (o' := o') (cs := cs) (ms := ms) (ws := ws) (inner := [.ident n s]) (rest := [f.root]))
    rw [show [Es.ident n s] ++ withForm is args cbs o o' cs ms ws :: [f.root] =
      .ident n s :: [withForm is args cbs o o' cs ms ws, f.root] from rfl] at this
    rw [this]
    rintro (⟨a, _, _, _, _, _, _, _, _, pre, post, hp⟩ | ⟨a, _, _, _, _, _, _, _, _, pre, post, hp⟩)
    · have := congrArg List.length hp; simp at this; omega
    · rw [he] at hp
      match pre, hp with
      | [], hp => simp at hp
      | [_], hp => simp at hp
      | _ :: _ :: _, hp => have := congrArg List.length hp; simp at this
  · have h1 : rest.filter isFunc = [] := by
      rw [List.filter_eq_nil_iff]; intro F hF; rw [hrest F hF]; simp
    unfold SameFunction
    rw [h1, he, htop]
    simp [withForm, isFunc]

/-! ## Components -/

/-- **A props declaration of a component** (sec-props-rune-syntax): a declarator of a variable
    declaration that is a statement of the instance script, whose initializer is a rune call
    `$props()`, is a props declaration of the program that `checkComponent` checks, at the top level.
    TypeScript syntax in the declaration (`$props() as T`) is erased first (props.decl.kinds). -/
theorem component_props_decl {tree : Js → List Es} {opt : Option Bool} {c : Component} {sc : Script}
    {e : Es} {dcls : List Es} {vsp dsp : Span} (hs : instanceScript c = some sc)
    (he : e ∈ tree sc.content) (hx : erase e = .varDecl k dcls vsp)
    (hd : .declarator t i dsp ∈ dcls)
    (hi : IsRuneInit (componentProg tree opt c).erase "$props" i) :
    ∃ g, g.place = .instanceScript ∧ PropsDecl (componentProg tree opt c).erase g k t [] := by
  have hf := erase_frag ((script_frag (opt := opt) he).2 hs)
  refine ⟨_, rfl, i, ⟨rfl, dcls, vsp, dsp, ⟨hf, ?_⟩, hd⟩, hi⟩
  dsimp only
  rw [hx]
  exact .refl _ _

end SvelteStatic.Pkg06Props03
