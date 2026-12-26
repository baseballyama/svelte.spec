/-
  Annex D.12 (SvelteElements), package "00-front-07": when `compile` selects legacy mode, and what the
  compiled component then does (conformance.profile.legacy).

  `LegacyMode` is the condition of the requirement, stated on the syntax trees. `legacy_mode` and
  `legacy_mode_iff` relate it to the mode of `compile`; `legacy_profile` combines it with the
  behaviour of `Pkg00Front07LegacyRun`.

  See spec/93-annex-d-formal/12-elements.md.
-/
import SvelteElements.Pkg00Front07LegacyStmt
import SvelteStatic.Pkg01SourceText01Scripts

namespace SvelteElements.Pkg00Front07

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteLegacy.Pkg91AnnexBLegacy04 (Comp Cfg Reach MState RFrame Op Event Stmt)

/-- The answers about the JavaScript of the component, computed from its syntax trees. -/
abbrev synOf (u : UInput) : JsSyntax := uSyn u.groups u.syntax
/-- The scope facts of the component. -/
abbrev stOf (u : UInput) : JsStatic := uSt u.groups u.syntax u.static
/-- The compile options of `u` as the static semantics read them. -/
abbrev optsOf (u : UInput) : CheckOptions := CheckOptions.ofCompile u.compileOptions

/-- **When DetermineComponentMode returns legacy** (sec-determinecomponentmode,
    conformance.profile.legacy):

    * `element`: the `runes` attribute of `<svelte:options>` is `false`, whatever the option is;
    * `option`: there is no attribute, and the `runes` compile option is `false`;
    * `neither`: neither is set, no `await` of the instance script or of the template is outside
      every function, and the component has no free rune reference. -/
inductive LegacyMode (u : UInput) (c : Component) : Prop where
  | element (h : ElementRunes (synOf u) c false)
  | option (h : ¬HasRunesAttribute c) (ho : (optsOf u).runes = some false)
  | neither (h : ¬HasRunesAttribute c) (ho : (optsOf u).runes = none)
      (hi : ¬AwaitInstance u.groups c) (ht : ¬AwaitTemplate u.groups (stOf u) c)
      (hr : ¬RuneReference u.groups (synOf u) (stOf u) c)

theorem undecided_eq {syn : JsSyntax} {c : Component} (h : ¬HasRunesAttribute c) (st : JsStatic)
    {o : CheckOptions} (ho : o.runes = none) :
    (compileMode syn st o c .absent "").2 = .ok (componentMode syn st o c) := by
  unfold compileMode resolveRunes
  rw [runesAttribute_none h]
  show Except.ok (componentMode syn st { o with runes := none } c) = _
  rw [← ho]

theorem legacy_component {u : UInput} {c : Component} (hr : Ready u.groups u.syntax u.static c)
    (h : LegacyMode u c) : componentMode (synOf u) (stOf u) (optsOf u) c = .legacy := by
  cases h with
  | element h =>
    obtain ⟨v, hv, hb⟩ := runesAttribute_value h
    rw [componentMode_option (b := false) (by simp [effectiveRunes_eq, hv, hb])]; rfl
  | option h ho =>
    rw [componentMode_option (b := false) (by rw [effectiveRunes_eq, runesAttribute_none h, ho])]; rfl
  | neither h ho hi ht hf =>
    have := default_legacy hr (optsOf u) (undecided_absent (synOf u) h "") hi ht hf
    rw [undecided_eq h _ ho] at this
    exact Except.ok.inj this

/-- **Legacy mode is selected** (conformance.profile.legacy, sec-determinecomponentmode): under the
    condition of the requirement, `compile` compiles the component in legacy mode. -/
theorem legacy_mode {u : UInput} {c : Component} (hr : Ready u.groups u.syntax u.static c)
    (h : LegacyMode u c) : (compile u c).mode = .legacy :=
  determineMode_legacy (legacy_component hr h)

/-- **Only then** (conformance.profile.legacy). `hv`: the `runes` attribute, when present, has a
    Boolean value (another value is an early error, options.element.boolean); `hcls`: no class
    expression is named as a free rune (it is an early error, scope.dollar.class-expression). -/
theorem legacy_mode_iff {u : UInput} {c : Component} (hr : Ready u.groups u.syntax u.static c)
    (hv : HasRunesAttribute c → ∃ b, ElementRunes (synOf u) c b)
    (hcls : ∀ r ∈ classRefOccs (synOf u) (stOf u) c, r.isFreeRune (synOf u) (stOf u) c = false) :
    (compile u c).mode = .legacy ↔ LegacyMode u c := by
  refine ⟨fun h => ?_, legacy_mode hr⟩
  have hm : componentMode (synOf u) (stOf u) (optsOf u) c = .legacy :=
    (componentMode_eq _ _ _ _ hcls).trans h
  by_cases ha : HasRunesAttribute c
  · obtain ⟨b, hb⟩ := hv ha
    cases b
    · exact .element hb
    · obtain ⟨v, h1, h2⟩ := runesAttribute_value hb
      rw [componentMode_option (b := true) (by simp [effectiveRunes_eq, h1, h2])] at hm
      cases hm
  · cases ho : (optsOf u).runes with
    | some b =>
      cases b
      · exact .option ha ho
      · rw [componentMode_option (b := true) (by rw [effectiveRunes_eq, runesAttribute_none ha, ho])] at hm
        cases hm
    | none =>
      have hi := mode_iff hr (optsOf u) (undecided_absent (synOf u) ha "")
      rw [undecided_eq ha _ ho, hm] at hi
      simp only [Except.ok.injEq, reduceCtorEq, false_iff, not_or] at hi
      exact .neither ha ho hi.1 hi.2.1 hi.2.2

/-- The program of an accepted component of the fragment in legacy mode is the component itself in
    the semantics of Annex B (`Cfg`): every theorem of the packages of Annex B about `Cfg` is a
    theorem about it. -/
theorem program_legacy {u : UInput} {c : Component} (ha : Accepted u c)
    (hm : (compile u c).mode = .legacy) {k : Comp} (hk : lower u c = some k) :
    program u c = some { c := k } := by
  have ha' : (compile u c).accepted = true := ha
  unfold program
  rw [ha', hk, hm]
  rfl

/-- **The legacy profile** (conformance.profile.legacy). Let the condition of the requirement hold
    for an accepted component of the fragment. The component is compiled in legacy mode, and its
    program follows Annex B: in every state that it reaches, the DOM shows the values of its
    expressions for the current values of its bindings, although no declaration uses a rune
    (sec-legacy-state, sec-legacy-template-expressions); and a click gives the bindings that no
    reactive statement assigns the values that the handler gives them in ECMAScript
    (sec-legacyassign). -/
theorem legacy_profile {u : UInput} {c : Component} (hr : Ready u.groups u.syntax u.static c)
    (h : LegacyMode u c) (ha : Accepted u c) {k : Comp} (hk : lower u c = some k) :
    (compile u c).mode = .legacy ∧ ∃ g : Cfg, program u c = some g ∧ g.c = k ∧
      ∀ m, Reach g m →
        shown m.dom = (tags k.tpl).map (js (values m)) ∧
        ∀ (i : Nat) (fs : List RFrame) (ops : List Op),
          (SvelteLegacy.Pkg91AnnexBLegacy04.controls k.tpl [0] [] m.dom)[i]? = some (fs, ops) →
          (g.fire m (.click i)).ok = true →
          ∀ n, (∀ s ∈ k.stmts, n ∉ s.reactiveRefs.targets) →
            values (g.step m (.click i)) n = jsRun (values m) ops n := by
  have hm := legacy_mode hr h
  have hf := Flat.of (lower_flat hk)
  refine ⟨hm, _, program_legacy ha hm hk, rfl, fun m hm => ⟨legacy_shown (g := { c := k }) rfl hf hm, ?_⟩⟩
  intro i fs ops hx hok n hn
  exact (legacy_click (g := { c := k }) rfl hf hm hx hok).1 n hn

/-- **The reactive statements in the legacy profile** (conformance.profile.legacy,
    sec-legacy-reactive-client). With the hypotheses of `legacy_profile`, let `$: x = e` be a statement
    of the component. After `mount` the binding `x` has the value of `e` in ECMAScript. After every event
    in every state that the program reaches, `x` again has the value of `e` when a binding that `e`
    reads changed; and after a click that invalidates none of them `x` has the value that the handler
    gives it. (`hS`: the statements have an order, no two of them assign the same binding, and none reads
    the binding that it assigns.) -/
theorem legacy_statements {u : UInput} {c : Component} (hr : Ready u.groups u.syntax u.static c)
    (h : LegacyMode u c) (ha : Accepted u c) {k : Comp} (hk : lower u c = some k) (hS : Ordered k) :
    ∃ g : Cfg, program u c = some g ∧ g.c = k ∧ ∀ x e, Stmt.assign x e ∈ k.stmts →
      values g.mount x = (js (values g.mount) e).getD .undef ∧
      ∀ m, Reach g m →
        (∀ ev, (∃ n ∈ e.refs, g.Invalidated m ev n ∨ values (g.step m ev) n ≠ values m n) →
          values (g.step m ev) x = (js (values (g.step m ev)) e).getD .undef) ∧
        ∀ (i : Nat) (fs : List RFrame) (ops : List Op),
          (SvelteLegacy.Pkg91AnnexBLegacy04.controls k.tpl [0] [] m.dom)[i]? = some (fs, ops) →
          (g.fire m (.click i)).ok = true → (∀ n ∈ e.refs, ¬g.Invalidated m (.click i) n) →
          values (g.step m (.click i)) x = jsRun (values m) ops x := by
  have hf := lower_flat hk
  refine ⟨_, program_legacy ha (legacy_mode hr h) hk, rfl, fun x e hs => ?_⟩
  refine ⟨statements_mount (g := { c := k }) rfl hf hS hs, fun m hm => ⟨fun ev hn => ?_, ?_⟩⟩
  · refine (statements_step (g := { c := k }) rfl hf hS hm ev hs).1 ?_
    obtain ⟨n, hn, h | h⟩ := hn
    · exact ⟨n, hn, h⟩
    · exact ⟨n, hn, invalidated_of_changed (g := { c := k }) rfl hf m ev hs hn h⟩
  · intro i fs ops hx hok hn
    exact (congrArg Prod.fst ((statements_step (g := { c := k }) rfl hf hS hm _ hs).2 hn)).trans
      (click_fire (g := { c := k }) rfl (Flat.of hf) m hx hok x)

theorem variables_ok {k : Comp} (h : flat k = true) (hs : k.stmts = []) : Variables (variables k) := by
  have hf := Flat.of h
  simp only [flat, Bool.and_eq_true] at h
  refine ⟨hf.tpl, hs, List.isEmpty_iff.mp h.1.1.1.1.1.1.2, fun n d hd => ?_⟩
  have := List.mem_of_find?_eq_some hd
  obtain ⟨d0, _, rfl⟩ := List.mem_map.mp this
  rfl

/-- **The same source text in runes mode** (conformance.profile.legacy, sec-determinecomponentmode):
    when `compile` selects runes mode, the DOM of the program never changes, so that the two modes
    differ on every component whose handlers change a value that the template shows. -/
theorem runes_profile {u : UInput} {c : Component} (hm : (compile u c).mode = .runes) {g : Cfg}
    (hp : program u c = some g) {m : MState} (h : Reach g m) : m.dom = g.mount.dom := by
  unfold program at hp
  split at hp
  · obtain ⟨k, hk, hg⟩ := Option.bind_eq_some_iff.mp hp
    rw [hm] at hg
    unfold programOf at hg
    dsimp only at hg
    split at hg
    · rename_i hc
      cases hg
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      exact runes_fixed (g := { c := variables k }) rfl (variables_ok (lower_flat hk) hc.1) h
    · cases hg
  · cases hp

end SvelteElements.Pkg00Front07
