/-
  Annex D.3 (SvelteStatic), package 13-transitions-01: `await` in the parameters expression of a
  transition or animate directive (transition.await, animate.await), stated for `check`.

  `illegal_await_iff` says for which expressions `check` reports `illegal_await_expression`, in both
  directions; `params_await` is the rule for the directives of this package, and
  `params_await_without_option` the remark of the clause about `experimental_async`. Whether an
  expression contains an `await` expression that is not inside a nested function is the answer of the
  syntax oracle (`JsSyntax.topLevelAwait`, sec-containstoplevelawait).
-/
import SvelteStatic.Pkg13Transitions01

namespace SvelteStatic.Pkg13Transitions01

open SvelteCore
open SvelteStatic.Pkg15Components02 (InTemplate mem_fragVisits_iff)

/-- The kinds of directives whose expression must not contain a suspending `await`
    (async.enable.illegal-directive): the directives of this package, `use:` and `bind:`. -/
def NoAwait (k : DirectiveKind) : Prop := IsMotion k ∨ k = .use ∨ k = .bind

/-- `bind:x={get, set}` with an arrow function that has an `await` directly in its body
    (bind.early.await, async.enable.illegal-directive), whose expression is `ex`. -/
def ArrowAwait (syn : JsSyntax) (st : JsStatic) (d : Directive) (ex : Js) : Prop :=
  d.kind = .bind ∧ d.value.bind (·.singleExpression?) = some ex ∧
    ∃ ops op, syn.shape (eraseTs syn ex) = .sequence ops ∧ op ∈ ops ∧
      st.arrowBodyAwait (match syn.shape (eraseTs syn op) with
        | .paren inner => eraseTs syn inner
        | _ => eraseTs syn op) = true

/-- The expressions, by their spans, for which `illegal_await_expression` is an error
    (transition.await, animate.await, use.await, attach.await, bind.early.await). -/
inductive AwaitAt (syn : JsSyntax) (st : JsStatic) (c : Component) : Span → Prop where
  /-- transition.await, animate.await, use.await: an expression of the value of a directive -/
  | directive {e : Element} {d : Directive} {v : AttrValue} {ex : Js} : InTemplate c e →
      .directive d ∈ e.attributes → NoAwait d.kind → d.value = some v → ex ∈ valueExprs v →
      syn.topLevelAwait ex = true → AwaitAt syn st c ex.span
  /-- attach.await -/
  | attach {e : Element} {ex : Js} {sp : Span} : InTemplate c e → .attach ex sp ∈ e.attributes →
      syn.topLevelAwait ex = true → AwaitAt syn st c ex.span
  /-- bind.early.await -/
  | arrow {e : Element} {d : Directive} {ex : Js} : InTemplate c e →
      .directive d ∈ e.attributes → ArrowAwait syn st d ex → AwaitAt syn st c ex.span

/-- The fragments of the values of directives and of attach tags are those of the start tags of the
    elements of the visited fragments (sec-element-directives). -/
theorem role_of_nodeFrags {st : JsStatic} {env : Env} {anc : List Anc} {n : Node} {f : FragOcc}
    (h : f ∈ nodeFrags st env anc n) :
    (∀ k nm, f.role = .directive k nm → ∃ e d v, n = .element e ∧ .directive d ∈ e.attributes ∧
      d.kind = k ∧ d.value = some v ∧ f.js ∈ valueExprs v) ∧
    (f.role = .attach → ∃ e sp, n = .element e ∧ .attach f.js sp ∈ e.attributes) := by
  cases n with
  | element e =>
    simp only [nodeFrags, List.mem_flatMap] at h
    obtain ⟨i, hi, h⟩ := h
    cases i with
    | «attribute» a =>
      simp only [attrFrags, List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
    | spread ex sp =>
      simp only [attrFrags, List.mem_singleton] at h
      subst h; exact ⟨fun _ _ h => (by cases h), fun h => by cases h⟩
    | attach ex sp =>
      simp only [attrFrags, List.mem_singleton] at h
      subst h; exact ⟨fun _ _ h => (by cases h), fun _ => ⟨e, sp, rfl, hi⟩⟩
    | directive d =>
      simp only [attrFrags] at h
      split at h
      · cases h
      · obtain ⟨ex, hx, rfl⟩ := List.mem_map.mp h
        refine ⟨fun k nm hr => ?_, fun h => by cases h⟩
        cases hr
        cases hv : d.value with
        | none => rw [hv] at hx; cases hx
        | some v => rw [hv] at hx; exact ⟨e, d, v, rfl, hi, rfl, hv, hx⟩
  | awaitBlock b =>
    obtain ⟨expr, p, th, ca, sp⟩ := b
    refine ⟨fun k nm hr => ?_, fun hr => ?_⟩ <;> cases th <;> cases ca <;>
      simp only [nodeFrags, Option.elim, List.append_nil, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false, Option.mem_toList] at h <;> grind
  | _ =>
    refine ⟨fun k nm hr => ?_, fun hr => ?_⟩ <;>
      simp only [nodeFrags, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        Option.mem_toList] at h <;>
      (try cases h) <;> grind

/-- A fragment of the value of a directive other than `let:` is a fragment of the component
    (sec-element-directives). -/
theorem mem_fragOccs_directive (st : JsStatic) {c : Component} {e : Element} (he : InTemplate c e)
    {d : Directive} (hd : .directive d ∈ e.attributes) (hk : d.kind ≠ .let_) {v : AttrValue}
    (hv : d.value = some v) {ex : Js} (hx : ex ∈ valueExprs v) :
    ∃ f ∈ fragOccs st c, f.js = ex ∧ f.place = .template ∧ f.role = .directive d.kind d.name := by
  obtain ⟨w, hw, he⟩ := (mem_fragVisits_iff st c e).mpr he
  refine ⟨⟨ex, w.env, .template, .directive d.kind d.name, w.ancestors⟩, ?_, rfl, rfl, rfl⟩
  unfold fragOccs
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, List.mem_flatMap.mpr ⟨_, he, ?_⟩⟩)
  simp only [nodeFrags, List.mem_flatMap]
  refine ⟨_, hd, ?_⟩
  simp only [attrFrags]
  rw [ite_eq_right (by rw [kind_beq]; exact hk), hv]
  exact List.mem_map.mpr ⟨ex, hx, rfl⟩

/-- The expression of an attach tag is a fragment of the component (sec-attach-tag-syntax). -/
theorem mem_fragOccs_attach (st : JsStatic) {c : Component} {e : Element} (he : InTemplate c e)
    {ex : Js} {sp : Span} (hd : .attach ex sp ∈ e.attributes) :
    ∃ f ∈ fragOccs st c, f.js = ex ∧ f.place = .template ∧ f.role = .attach := by
  obtain ⟨w, hw, he⟩ := (mem_fragVisits_iff st c e).mpr he
  refine ⟨⟨ex, w.env, .template, .attach, w.ancestors⟩, ?_, rfl, rfl, rfl⟩
  unfold fragOccs
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, List.mem_flatMap.mpr ⟨_, he, ?_⟩⟩)
  simp only [nodeFrags, List.mem_flatMap]
  exact ⟨_, hd, List.mem_singleton.mpr rfl⟩

/-- The converse: a fragment of the template with the role of a directive or of an attach tag is an
    expression of the start tag of an element of the template. -/
theorem fragOccs_role (st : JsStatic) {c : Component} {f : FragOcc} (hf : f ∈ fragOccs st c)
    (ht : f.place = .template) :
    (∀ k nm, f.role = .directive k nm → ∃ e d v, InTemplate c e ∧ .directive d ∈ e.attributes ∧
      d.kind = k ∧ d.value = some v ∧ f.js ∈ valueExprs v) ∧
    (f.role = .attach → ∃ e sp, InTemplate c e ∧ .attach f.js sp ∈ e.attributes) := by
  unfold fragOccs at hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_append.mp hf with hf | hf <;>
      (obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; cases ht)
  · obtain ⟨w, hw, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨n, hn, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨h1, h2⟩ := role_of_nodeFrags hf
    constructor
    · intro k nm hr
      obtain ⟨e, d, v, rfl, hd, hk, hv, hx⟩ := h1 k nm hr
      exact ⟨e, d, v, (mem_fragVisits_iff st c e).mp ⟨w, hw, hn⟩, hd, hk, hv, hx⟩
    · intro hr
      obtain ⟨e, sp, rfl, hd⟩ := h2 hr
      exact ⟨e, sp, (mem_fragVisits_iff st c e).mp ⟨w, hw, hn⟩, hd⟩

/-- The `bind:` directives that the rules see are those of the elements of the template
    (sec-bind-directive). -/
theorem mem_binds_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Directive) :
    (∃ b ∈ (mkCtx syn st o c).binds, b.d = d) ↔
      ∃ e, InTemplate c e ∧ .directive d ∈ e.attributes ∧ d.kind = .bind := by
  unfold Ctx.binds
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨n, hn, hb⟩ := List.mem_flatMap.mp hb
    split at hb
    · rename_i e
      obtain ⟨i, hi, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · split at hb
        · rename_i hk
          cases hb
          exact ⟨e, (mem_fragVisits_iff st c e).mp ⟨w, hw, hn⟩, hi, (kind_beq _ _).mp hk⟩
        · cases hb
      · cases hb
    · cases hb
  · rintro ⟨e, he, hd, hk⟩
    obtain ⟨w, hw, he⟩ := (mem_fragVisits_iff st c e).mpr he
    refine ⟨⟨d, w.env, w.ancestors, e⟩, List.mem_flatMap.mpr ⟨w, hw,
      List.mem_flatMap.mpr ⟨_, he, List.mem_filterMap.mpr ⟨_, hd, ?_⟩⟩⟩, rfl⟩
    simp [hk, kind_beq]

/-- The third group of `Ctx.checkAwait`: the spans of the function bindings with an arrow function
    that has an `await` directly in its body (bind.early.await). -/
theorem arrow_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (sp : Span) :
    sp ∈ (mkCtx syn st o c).binds.filterMap (fun b =>
      (b.d.value.bind (·.singleExpression?)).bind (fun e =>
        match syn.shape (eraseTs syn e) with
        | .sequence ops =>
          if ops.any (fun o' => st.arrowBodyAwait ((mkCtx syn st o c).arrowOperand o')) then
            some e.span else none
        | _ => none)) ↔
      ∃ e d ex, InTemplate c e ∧ .directive d ∈ e.attributes ∧ ArrowAwait syn st d ex ∧
        ex.span = sp := by
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
    obtain ⟨e, he, hd, hk⟩ := (mem_binds_iff syn st o c b.d).mp ⟨b, hb, rfl⟩
    cases hx : b.d.value.bind (·.singleExpression?) with
    | none => rw [hx] at h; cases h
    | some ex =>
      rw [hx] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i ops hs
        split at h
        · rename_i ha
          cases h
          obtain ⟨op, hop, ha⟩ := List.any_eq_true.mp ha
          exact ⟨e, b.d, ex, he, hd, ⟨hk, hx, ops, op, hs, hop, ha⟩, rfl⟩
        · cases h
      · cases h
  · rintro ⟨e, d, ex, he, hd, ⟨hk, hx, ops, op, hs, hop, ha⟩, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (mem_binds_iff syn st o c d).mpr ⟨e, he, hd, hk⟩
    refine List.mem_filterMap.mpr ⟨b, hb, ?_⟩
    rw [hx]
    simp only [Option.bind_some, hs]
    exact ite_eq_left (List.any_eq_true.mpr ⟨op, hop, ha⟩)

/-- `Ctx.checkAwait` reports `illegal_await_expression` exactly for the expressions of `AwaitAt`, with
    the `experimental.async` option. -/
theorem mem_checkAwait_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) :
    diag .illegal_await_expression sp ∈ (mkCtx syn st o c).checkAwait ↔
      o.experimentalAsync = true ∧ AwaitAt syn st c sp := by
  unfold Ctx.checkAwait
  dsimp only
  cases ho : o.experimentalAsync with
  | false =>
    rw [ite_eq_left (by simp [mkCtx, ho])]
    constructor
    · intro h; obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · rintro ⟨h, -⟩; cases h
  | true =>
    rw [ite_eq_right (by simp [mkCtx, ho])]
    simp only [List.mem_append, true_and]
    constructor
    · rintro ((h | h) | h)
      · split at h
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
        · cases h
      · obtain ⟨f, hf, h⟩ := List.mem_filterMap.mp h
        obtain ⟨hf, hp⟩ := List.mem_filter.mp hf
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hp, ha⟩ := hp
        have ht : f.place = .template := by
          cases hq : f.place <;> rw [hq] at hp <;> first | rfl | (cases hp; done) | (simp at hp; done)
        obtain ⟨h1, h2⟩ := fragOccs_role st hf ht
        have dir : ∀ k nm, f.role = .directive k nm → NoAwait k → AwaitAt syn st c f.js.span := by
          intro k nm hr hk
          obtain ⟨e, d, v, he, hd, rfl, hv, hx⟩ := h1 k nm hr
          exact .directive he hd hk hv hx ha
        split at h
        all_goals first
          | (cases h; done)
          | (cases h
             rename_i hr
             first
               | exact dir _ _ hr (by simp [NoAwait, IsMotion, IsTransition])
               | (obtain ⟨e, sp, he, hd⟩ := h2 hr; exact .attach he hd ha))
      · obtain ⟨sp', h, hy⟩ := List.mem_map.mp h
        cases hy
        obtain ⟨e, d, ex, he, hd, ha, rfl⟩ := (arrow_iff syn st o c sp).mp h
        exact .arrow he hd ha
    · intro h
      cases h with
      | @directive e d v ex he hd hk hv hx ha =>
        obtain ⟨f, hf, rfl, ht, hr⟩ := mem_fragOccs_directive st he hd
          (by rintro h; rw [h] at hk; simp [NoAwait, IsMotion, IsTransition] at hk) hv hx
        refine .inl (.inr (List.mem_filterMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩))
        · simp only [Bool.and_eq_true]; exact ⟨by rw [ht]; first | rfl | exact ⟨rfl, by rw [hr]; rfl⟩, ha⟩
        · rw [hr]
          rcases hk with ((h | h | h) | h) | h | h <;> rw [h]
      | @attach e ex sp he hd ha =>
        obtain ⟨f, hf, rfl, ht, hr⟩ := mem_fragOccs_attach st he hd
        refine .inl (.inr (List.mem_filterMap.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩))
        · simp only [Bool.and_eq_true]; exact ⟨by rw [ht]; first | rfl | exact ⟨rfl, by rw [hr]; rfl⟩, ha⟩
        · rw [hr]
      | @arrow e d ex he hd ha =>
        exact .inr (List.mem_map.mpr ⟨_, (arrow_iff syn st o c _).mpr
          ⟨e, d, ex, he, hd, ha, rfl⟩, rfl⟩)

/-- **`illegal_await_expression`, both directions and for the whole of `check`**
    (async.enable.illegal-directive, with transition.await and animate.await): for every component,
    all options and all answers of the oracles, `check` reports the code at a span exactly when the
    `experimental.async` option is set and there is, at that span, an expression of the value of a
    `transition:`, `in:`, `out:`, `animate:`, `use:` or `bind:` directive or of an attach tag that
    contains an `await` expression outside nested functions, or a function binding with an arrow
    function that has one directly in its body. So an `await` inside a function nested in the
    parameters expression of a transition directive is not an error of this kind. -/
theorem illegal_await_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) :
    diag .illegal_await_expression sp ∈ check syn st o c ↔
      o.experimentalAsync = true ∧ AwaitAt syn st c sp := by
  have hm : ∀ r, diag .illegal_await_expression sp ∈ ((mkCtx syn st o c).withRef r).checkAwait →
      diag .illegal_await_expression sp ∈ (mkCtx syn st o c).checkAwait := by
    intro r h
    unfold Ctx.checkAwait at h ⊢
    dsimp only at h ⊢
    change _ ∈ (if !(mkCtx syn st o c).opts.experimentalAsync then _ else _) at h
    split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · rename_i ho
      rw [ite_eq_right ho]
      simp only [List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · split at h
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
        · cases h
      · exact .inl (.inr h)
      · exact .inr h
  rw [mem_check_iff_base syn st o c _ rfl hm, mem_base_iff _ _ rfl, ← mem_checkAwait_iff syn st o c sp,
    mem_checkOptionsElement_iff _ _ rfl]
  constructor
  · rintro (⟨v, -, e, -, h⟩ | ⟨e, -, d, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | h)
    · generalize hy : diag Code.illegal_await_expression sp = y at h
      cases h <;> cases hy
    · cases h
    · cases h
    · exact h
  · exact fun h => .inr (.inr h)

/-- The parameters expression of a directive is an expression of its value
    (sec-transition-directive-syntax). -/
theorem params_mem {v : AttrValue} {ex : Js} (h : v.singleExpression? = some ex) :
    ex ∈ valueExprs v := by
  unfold AttrValue.singleExpression? at h
  split at h <;> cases h <;> simp [valueExprs, AttrValue.chunkList]

/-- **transition.await and animate.await**: with the `experimental.async` option, a transition or
    animate directive of an element of the template whose parameters expression `ex` contains an
    `await` expression that is not inside a nested function is rejected with
    `illegal_await_expression`, in both modes. -/
theorem params_await (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (ho : o.experimentalAsync = true) (e : Element) (he : InTemplate c e) (d : Directive)
    (hd : .directive d ∈ e.attributes) (hk : IsMotion d.kind) (v : AttrValue)
    (hv : d.value = some v) (ex : Js) (hx : v.singleExpression? = some ex)
    (ha : syn.topLevelAwait ex = true) :
    diag .illegal_await_expression ex.span ∈ check syn st o c :=
  (illegal_await_iff syn st o c ex.span).mpr
    ⟨ho, .directive he hd (.inl hk) hv (params_mem hx) ha⟩

/-- **transition.await and animate.await, for a component whose only expressions in directives and
    attach tags are those of transition and animate directives**: it has an
    `illegal_await_expression` error exactly when one of their parameters expressions contains an
    `await` expression that is not inside a nested function. In particular, with every `await`
    inside a nested function there is no such error. -/
theorem params_await_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (ho : o.experimentalAsync = true)
    (hm : ∀ e, InTemplate c e → ∀ i ∈ e.attributes, (∀ d, i = .directive d →
      IsMotion d.kind ∧ ∀ v, d.value = some v → ∃ ex, v.singleExpression? = some ex) ∧
      ∀ ex sp, i ≠ .attach ex sp) :
    (∃ sp, diag .illegal_await_expression sp ∈ check syn st o c) ↔
      ∃ e d v ex, InTemplate c e ∧ .directive d ∈ e.attributes ∧ d.value = some v ∧
        v.singleExpression? = some ex ∧ syn.topLevelAwait ex = true := by
  constructor
  · rintro ⟨sp, h⟩
    obtain ⟨-, h⟩ := (illegal_await_iff syn st o c sp).mp h
    cases h with
    | @directive e d v ex he hd hk hv hx ha =>
      obtain ⟨ex', hs⟩ := ((hm e he _ hd).1 d rfl).2 v hv
      refine ⟨e, d, v, ex, he, hd, hv, ?_, ha⟩
      unfold AttrValue.singleExpression? at hs ⊢
      split at hs <;> simp_all [valueExprs, AttrValue.chunkList]
    | attach he hd ha => exact ((hm _ he _ hd).2 _ _ rfl).elim
    | arrow he hd ha =>
      have := ((hm _ he _ hd).1 _ rfl).1
      rw [ha.1] at this; simp [IsMotion, IsTransition] at this
  · rintro ⟨e, d, v, ex, he, hd, hv, hx, ha⟩
    exact ⟨_, params_await syn st o c ho e he d hd ((hm e he _ hd).1 d rfl).1 v hv ex hx ha⟩

/-- **transition.await, the remark in parentheses** (also for animate.await): without the
    `experimental.async` option, such an expression is rejected with `experimental_async`. -/
theorem params_await_without_option (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (ho : o.experimentalAsync = false) (e : Element) (he : InTemplate c e)
    (d : Directive) (hd : .directive d ∈ e.attributes) (hk : IsMotion d.kind) (v : AttrValue)
    (hv : d.value = some v) (ex : Js) (hx : v.singleExpression? = some ex)
    (ha : syn.topLevelAwait ex = true) :
    diag .experimental_async ex.span ∈ check syn st o c := by
  obtain ⟨f, hf, rfl, ht, hr⟩ := mem_fragOccs_directive st he hd
    (by rintro h; rw [h] at hk; simp [IsMotion, IsTransition] at hk) hv (params_mem hx)
  have h : diag .experimental_async f.js.span ∈ (mkCtx syn st o c).checkAwait := by
    unfold Ctx.checkAwait
    dsimp only
    rw [ite_eq_left (by simp [mkCtx, ho])]
    refine List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, ?_⟩, rfl⟩)), rfl⟩
    simp only [Bool.and_eq_true]; exact ⟨by rw [ht]; first | rfl | exact ⟨rfl, by rw [hr]; rfl⟩, ha⟩
  exact mem_check_of_base (by simp only [Ctx.base, List.mem_append, h, true_or, or_true]) rfl

end SvelteStatic.Pkg13Transitions01
