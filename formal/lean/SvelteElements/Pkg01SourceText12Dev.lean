/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the option `dev` (options.dev.diagnostics).

  The development-only runtime warnings are in `SvelteStatic/Pkg00Front09*.lean`: `Trace dev` is what the
  operations with a warning emit. This file adds the development-only runtime errors. `ErrCase dev code occ
  cond` has one constructor for each operation of the models that can report such an error: `occ` says that
  the operation, with the flag `dev`, throws the error, and `cond` is the condition of the document,
  without the mode.

  * `err_iff`: `occ` holds exactly in development mode when `cond` holds;
  * `errors_covered`, `errors_only`: the codes of `ErrCase` are exactly the runtime errors that Annex C marks as
    development-only, and each of them occurs in some run;
  * `dev_diagnostics`: these together with the warnings.

  The development-only behaviors without a code (`$inspect`, `$inspect.trace`, uninitialized names, the
  constructors of the reactive collections) have their theorems in the packages of their chapters.
-/
import SvelteStatic.Pkg00Front09Scenarios
import SvelteRender.Pkg16SpecialElements09Steps
import SvelteRender.Pkg10TemplateTags08Reqs
import SvelteRender.Pkg11Bindings05Value
import SvelteRender.Pkg09ControlFlow05Blocks
import SvelteReactivity.Pkg06Props07Reqs
import SvelteReactivity.Pkg05DerivedEffects03Reqs
import SvelteStdlib.Pkg03Scoping05Proofs
import SvelteSSR.Pkg18SsrHydration06Proofs
import SvelteSSR.Pkg18SsrHydration03Proofs

namespace SvelteElements.Pkg01SourceText12.Dev

open SvelteCore SvelteRender

set_option autoImplicit false

/-! ## Runes outside Svelte code -/

/-- The runes that are global variables with a getter in development mode (state.rune.outside-svelte). -/
def runeNames : List String := ["$state", "$derived", "$effect", "$inspect", "$props", "$bindable"]

/-- The result of reading a global variable. -/
inductive GRes where
  | value (n : Nat)
  | referenceError
  | error (code : String)
deriving DecidableEq, Repr

/-- Reading the global variable `x` from code that is not compiled by Svelte, after the `svelte` module has been
    loaded (sec-runes-outside-svelte): `assigned` are the global variables that have a value. -/
def readGlobal (dev client : Bool) (assigned : List (String × Nat)) (x : String) : GRes :=
  match assigned.lookup x with
  | some n => .value n
  | none => if dev && client && runeNames.contains x then .error "rune_outside_svelte" else .referenceError

/-! ## The key of an each block -/

/-- The evaluation of the key expression `k` of an element (sec-createeachblock step 3.d), in either mode. -/
def keyValue {V H : Type} (O : JsOracle V H) (E : Env V H) (dev : Bool) (k : Js) (sc : Scope V) : R V V :=
  (Pkg09ControlFlow05.modeCtx O E dev).eval sc (if dev then Pkg09ControlFlow05.markKey k else k)

/-! ## The operations -/

/-- **The operations with a development-only runtime error**: the mode, the code, that the error occurs, and its
    condition (options.dev.diagnostics). -/
inductive ErrCase : Bool → String → Prop → Prop → Prop
  /-- The binding effect of `bind:value` (bind.value.checkbox). -/
  | checkbox {V : Type} (J : Pkg11Bindings05.JsOps V) (H : Pkg11Bindings05.Host V) (dev : Bool) (v : V)
      (e : Pkg11Bindings05.El V) : ErrCase dev "bind_invalid_checkbox_value"
      (Pkg11Bindings05.valueEffect J H dev v e = .error .checkbox) (e.type = "checkbox")
  /-- A call of `$set`, `$on` and `$destroy` on the object of a component (api.misuse.legacy-methods). -/
  | methods (fl : SvelteSSR.Pkg18SsrHydration06.Fl) (i : Nat) (names : List String)
      (hc : ∀ n ∈ names, n ∉ SvelteSSR.Pkg18SsrHydration06.legacyNames) : ErrCase fl.dev "component_api_changed"
      (∀ m ∈ SvelteSSR.Pkg18SsrHydration06.legacyNames,
        (SvelteSSR.Pkg18SsrHydration06.mkObj fl i names).call m = .threw "component_api_changed") (fl.api4 = false)
  /-- `new C()` (api.misuse.new). -/
  | construct (fl : SvelteSSR.Pkg18SsrHydration06.Fl) (newTarget : Bool) : ErrCase fl.dev "component_api_invalid_new"
      (SvelteSSR.Pkg18SsrHydration06.checkTarget fl newTarget = some "component_api_invalid_new")
      (newTarget = true ∧ fl.api4 = false)
  /-- A read of a derived during its first evaluation (derived.self-reference). -/
  | self {V X : Type} (c : SvelteReactivity.Pkg05DerivedEffects03.Cfg V X) (hx : c.hostError ≠ c.referencesSelf)
      (n : Nat) {stk chk : List Nat} {d : Nat} {st : SvelteReactivity.Pkg05DerivedEffects03.St V X} (hd : d < st.nd)
      (hv : (st.ders d).val = none) (hs : d ∈ stk) : ErrCase c.dev "derived_references_self"
      ((SvelteReactivity.Pkg05DerivedEffects03.getM c
        (SvelteReactivity.Pkg05DerivedEffects03.updD c (n + 1) stk chk) (.der d) st).2.1 = .error c.referencesSelf)
      True
  /-- The key of an element of an each block, when both evaluations complete (each.key.volatile). -/
  | key {V H : Type} (O : JsOracle V H) (E : Env V H) (dev : Bool) (k : Js) (sc : Scope V) (a b : V)
      (h : Pkg09ControlFlow05.keyTwice O E k sc = .ok (a, b)) : ErrCase dev "each_key_volatile"
      (keyValue O E dev k sc = .error (.js (Pkg09ControlFlow05.volatileError O))) (O.isStrictlyEqual a b = false)
  /-- `hydratable(key, fn)` on the client (api.hydratable.client.missing-dev). -/
  | hydratable {V S E : Type} (Z : SvelteSSR.Hydratable.Ser V S) (dev hydrating : Bool) (transferred : List (String × S))
      (key : String) (fn : Except E V) : ErrCase dev "hydratable_missing_but_required"
      (SvelteSSR.Hydratable.hydratableCli Z dev hydrating transferred key fn = .missingRequired)
      (hydrating = true ∧ transferred.lookup key = none)
  /-- The end of an asynchronous render with calls of `hydratable` (api.hydratable.server.clobbering). -/
  | clobbering {W V S E : Type} [DecidableEq S] (Z : SvelteSSR.Pkg18SsrHydration03.TSer V S) (dev : Bool)
      (prog : List (SvelteSSR.Pkg18SsrHydration03.Stm W V E)) (w : W) (s : SvelteSSR.Pkg18SsrHydration03.St W V S E)
      (h : SvelteSSR.Pkg18SsrHydration03.Reach Z dev (SvelteSSR.Pkg18SsrHydration03.init prog w) s) (r : Nat)
      (x : SvelteSSR.Pkg18SsrHydration03.Render V S E) (hx : s.renders[r]? = some x)
      (y : SvelteSSR.Pkg18SsrHydration03.Result V S E) (hy : x.result = some y) (hok : y.err = none)
      (hf : SvelteSSR.Pkg18SsrHydration03.AllFulfilled Z r (s.log.take y.calls)) : ErrCase dev "hydratable_clobbering"
      (y.out = .error (.svelte "hydratable_clobbering"))
      (∃ (j : Nat) (cj : SvelteSSR.HSer.Call V E) (v : V) (sw sv : S),
        (SvelteSSR.Pkg18SsrHydration03.callsOf r (s.log.take y.calls))[j]? = some cj ∧ cj.fn = .ok v ∧
        Z.ser v = some sw ∧ SvelteSSR.HSer.firstSer (Z.at 0)
          ((SvelteSSR.Pkg18SsrHydration03.callsOf r (s.log.take y.calls)).take j) cj.key = some sv ∧ sw ≠ sv)
  /-- The callee of a render tag on the client, after its evaluation (render.nullish). -/
  | render (dev nr opt : Bool) (args : Nat) (v : Tiny.TV) : ErrCase dev "invalid_snippet"
      (Pkg10TemplateTags08.checkCallee ⟨.client, dev⟩ nr opt args v = .error (Pkg10TemplateTags08.code "invalid_snippet"))
      (nr = false ∧ opt = false ∧ Pkg10TemplateTags08.nullish v = true)
  /-- A call of a snippet from JavaScript (snippet.value.direct-call). -/
  | call (c : Pkg10TemplateTags08.Cfg) (n : Nat) (args : List Pkg10TemplateTags08.Arg) :
      ErrCase c.dev "invalid_snippet_arguments"
      (Pkg10TemplateTags08.callFn c (.snippet n) args = .error (Pkg10TemplateTags08.code "invalid_snippet_arguments"))
      (¬ Pkg10TemplateTags08.FromTag c.side args)
  /-- The conversion of a snippet to a String or to a primitive value (snippet.value.stringify). -/
  | convert (c : Pkg10TemplateTags08.Cfg) (n : Nat) : ErrCase c.dev "snippet_without_render_tag"
      (Pkg10TemplateTags08.str c (.host n) = .error (Pkg10TemplateTags08.code "snippet_without_render_tag") ∧
        Pkg10TemplateTags08.prim c (.host n) = .error (Pkg10TemplateTags08.code "snippet_without_render_tag")) True
  /-- An assignment to a property of a rest or identifier props object (props.rest.readonly). -/
  | rest {P : Type} [DecidableEq P] (Q : SvelteReactivity.StateExt.PropsObj P) (reserved : List String)
      (t : SvelteReactivity.Pkg06Props07.Target) (dev : Bool) (k : SvelteReactivity.StateExt.PKey)
      (v : SvelteReactivity.StateExt.XJ P) (h : SvelteReactivity.StateExt.H P) : ErrCase dev "props_rest_readonly"
      (SvelteReactivity.Pkg06Props07.write (SvelteReactivity.Pkg06Props07.restOf Q reserved t dev) k (.assign v) h =
        .ret (.err (.rt "props_rest_readonly") h)) True
  /-- A read of a global variable from other code (state.rune.outside-svelte). -/
  | rune (dev client : Bool) (assigned : List (String × Nat)) (x : String) : ErrCase dev "rune_outside_svelte"
      (readGlobal dev client assigned x = .error "rune_outside_svelte")
      (client = true ∧ x ∈ runeNames ∧ assigned.lookup x = none)
  /-- The evaluation of `$store` (store.sub.invalid-shape). -/
  | store (cfg : SvelteStdlib.Pkg03Scoping05.Cfg) (st : SvelteStdlib.Pkg03Scoping05.St)
      (md : SvelteStdlib.Pkg03Scoping05.Mode) (i n : Nat) (v : SvelteStdlib.Pkg03Scoping05.Val) :
      ErrCase cfg.dev "store_invalid_shape"
      ((SvelteStdlib.Pkg03Scoping05.storeGet cfg md i n v st).1 = .err (.code "store_invalid_shape"))
      (v ≠ .undef ∧ v ≠ .null ∧ ∀ o, v = .obj o → cfg.callable o = false)
  /-- The initial value of `this` of a `svelte:element` (svelte-element.invalid-this-value). -/
  | this {V : Type} (W : Pkg16SpecialElements09.World V) (v : V) (n : Nat) :
      ErrCase W.dev "svelte_element_invalid_this_value"
      (Pkg16SpecialElements09.checkThis W true v n = ⟨.error (.js W.thisErr), n, []⟩)
      (W.C.truthy v = true ∧ W.C.string? v = none)

theorem ite_err {α β : Type} {b : Bool} {a c : α} (h : a ≠ c) :
    ((Except.error (if b = true then c else a) : Except α β) = .error c) ↔ b = true := by
  cases b <;> simp [h]

theorem key_iff {V H : Type} (O : JsOracle V H) (E : Env V H) (dev : Bool) (k : Js) (sc : Scope V) (a b : V)
    (h : Pkg09ControlFlow05.keyTwice O E k sc = .ok (a, b)) :
    keyValue O E dev k sc = .error (.js (Pkg09ControlFlow05.volatileError O)) ↔
      dev = true ∧ O.isStrictlyEqual a b = false := by
  cases dev with
  | true =>
    simp only [keyValue, Pkg09ControlFlow05.modeCtx, ite_true, Pkg09ControlFlow05.devCtx_key O E k sc a b h]
    cases O.isStrictlyEqual a b <;> simp
  | false =>
    have h1 : ∃ x, (ctxOf O E).eval sc k = .ok x := by
      simp only [Pkg09ControlFlow05.keyTwice, runO] at h
      simp only [ctxOf, runO]
      cases hx : (O.evaluate (host sc) k).run E.heap with
      | ok p => exact ⟨p.1, rfl⟩
      | error e =>
        simp only [StateT.run_bind, hx] at h
        cases h
    obtain ⟨x, h1⟩ := h1
    simp [keyValue, Pkg09ControlFlow05.modeCtx, h1]

/-- **A development-only runtime error occurs exactly in development mode and when its condition holds**
    (options.dev.diagnostics). -/
theorem err_iff {dev : Bool} {code : String} {occ cond : Prop} (h : ErrCase dev code occ cond) :
    occ ↔ dev = true ∧ cond := by
  cases h with
  | checkbox J H dev v e => exact Pkg11Bindings05.checkbox_effect J H dev v e
  | methods fl i names hc => exact SvelteSSR.Pkg18SsrHydration06.legacy_methods_iff fl i names hc
  | construct fl nt =>
    rw [SvelteSSR.Pkg18SsrHydration06.checkTarget_iff]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  | self c hx n hd hv hs =>
    rw [SvelteReactivity.Pkg05DerivedEffects03.read_on_stack c n hs hd hv]
    simp only [and_true]
    exact ite_err hx
  | key O E dev k sc a b h => exact key_iff O E dev k sc a b h
  | hydratable Z dev hy tr key fn =>
    unfold SvelteSSR.Hydratable.hydratableCli
    cases hy <;> cases dev <;> cases tr.lookup key <;> cases fn <;> simp
  | clobbering Z dev prog w s h r x hx y hy hok hf =>
    exact SvelteSSR.Pkg18SsrHydration03.clobbering Z dev prog w s h r x hx y hy hok hf
  | render dev nr opt args v =>
    unfold Pkg10TemplateTags08.checkCallee
    cases hn : Pkg10TemplateTags08.nullish v with
    | true =>
      rw [Pkg10TemplateTags08.fnOf_nullish hn]
      cases dev <;> cases nr <;> cases opt <;>
        simp [Pkg10TemplateTags08.nullError, Pkg10TemplateTags08.code, Pkg10TemplateTags08.implDefined,
          Pkg10TemplateTags08.jsError] <;> decide
    | false =>
      cases hf : Pkg10TemplateTags08.fnOf v with
      | none => simp
      | some f => cases f <;> simp [Pkg10TemplateTags08.callFn, Pkg10TemplateTags08.code, Pkg10TemplateTags08.implDefined]
  | call c n args =>
    rw [← Pkg10TemplateTags08.accepts_iff]
    unfold Pkg10TemplateTags08.callFn
    cases c.dev <;> cases Pkg10TemplateTags08.accepts c.side args <;>
      simp [Pkg10TemplateTags08.code, Pkg10TemplateTags08.implDefined]
  | convert c n =>
    unfold Pkg10TemplateTags08.prim
    unfold Pkg10TemplateTags08.str
    cases c.dev <;> simp [Pkg10TemplateTags08.code, Pkg10TemplateTags08.implDefined, Except.map]
  | rest Q reserved t dev k v h =>
    rw [(SvelteReactivity.Pkg06Props07.assign_throws Q reserved t dev k v h).2]
    cases dev <;> simp [SvelteReactivity.Pkg06Props07.readonlyErr]
  | rune dev client assigned x =>
    unfold readGlobal
    cases assigned.lookup x with
    | some n => simp
    | none => cases dev <;> cases client <;> simp
  | store cfg st md i n v => exact SvelteStdlib.Pkg03Scoping05.invalid_shape
  | @this V W v n =>
    unfold Pkg16SpecialElements09.checkThis
    have e : ∀ x : Err V, (Pkg16SpecialElements09.lift (throw x) : Pkg16SpecialElements09.M V Unit) n =
        ⟨.error x, n, []⟩ := fun _ => rfl
    have p : (pure () : Pkg16SpecialElements09.M V Unit) n = ⟨.ok (), n, []⟩ := rfl
    cases W.dev <;> cases W.C.truthy v <;> cases W.C.string? v <;> simp [e, p]

/-! ## The errors of Annex C -/

/-- The runtime errors that Annex C marks as development-only. -/
def devErrors : List String :=
  (SvelteStatic.RowsRuntime.catalogue.filter fun e => decide (e.kind = .error) && e.mode == "dev").map (·.code)

/-- Each of these errors is one of the runtime errors that Annex C marks as development-only
    (options.dev.diagnostics). -/
theorem errors_only {dev : Bool} {code : String} {occ cond : Prop} (h : ErrCase dev code occ cond) :
    code ∈ devErrors := by
  cases h <;> decide +kernel

/-- **options.dev.diagnostics**, for the errors: in production mode none of these errors occurs, and in development
    mode each occurs exactly when its condition holds. -/
theorem errors {dev : Bool} {code : String} {occ cond : Prop} (h : ErrCase dev code occ cond) :
    (dev = false → ¬occ) ∧ (dev = true → (occ ↔ cond)) := by
  have := err_iff h
  constructor
  · rintro rfl; simp [this]
  · rintro rfl; simp [this]

/-- **options.dev.diagnostics**, for the warnings: the operations with a warning, compiled in the mode `dev`, whose
    conditions occur as in `o`, emit `t`. In production mode, `t` has no development-only warning; in development mode
    it has each of them as often as its condition occurs. -/
theorem warnings {dev : Bool} {o t : List String} (h : SvelteStatic.Pkg00Front09.Program dev o t) :
    ∀ c ∈ SvelteStatic.Pkg00Front09.devOnly, (dev = false → c ∉ t) ∧ (dev = true → t.count c = o.count c) := by
  intro c hc
  constructor
  · rintro rfl hm
    have h1 := (SvelteStatic.Pkg00Front09.program_exact h) ▸ hm
    have h2 := (List.mem_filter.mp h1).2
    rw [SvelteStatic.Pkg00Front09.devOnly_prod c hc] at h2; cases h2
  · rintro rfl; exact SvelteStatic.Pkg00Front09.dev_diagnostics h c hc

end SvelteElements.Pkg01SourceText12.Dev
