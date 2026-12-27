/-
  Annex D.12 (SvelteElements), work package 01-source-text-11, part 3: lemmas about the options object of a
  project (`PVal`), about `Run`, and about when `resolve` throws. The requirements are in
  `Pkg01SourceText11Reqs.lean` and `Pkg01SourceText11Combine.lean`.
-/
import SvelteElements.Pkg01SourceText11

namespace SvelteElements.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteElements.Pkg22CustomRenderers01 (callArg optAttr a11yOption validate_object_congr)

/-! ## The options object -/

theorem find_at (a : OptValue) (k : String) : ∀ ps : List PProp,
    ((ps.find? (·.key == k)).elim (PVal.value .undefined) (·.value)).at a =
      ((atProps a ps).find? (·.key == k)).elim .undefined (·.value)
  | [] => rfl
  | ⟨k', v⟩ :: ps => by
    have ih := find_at a k ps
    simp only [atProps, List.find?_cons]
    cases h : (k' == k)
    · simpa using ih
    · rfl

/-- Reading a property and giving the functions by their results commute. -/
theorem at_get (a : OptValue) (o : PVal) (k : String) : (o.get k).at a = (o.at a).get k := by
  cases o with
  | value v => rfl
  | fn f => rfl
  | object ps => exact find_at a k ps

theorem at_of_asFn {v : PVal} {f : OptValue → OptValue} (h : v.asFn = some f) (a : OptValue) :
    v.at a = .function (f a) := by
  unfold PVal.asFn at h
  split at h <;> cases h <;> rfl

theorem at_not_function {v : PVal} (h : v.asFn = none) (a r : OptValue) : v.at a ≠ .function r := by
  cases v with
  | value v => rintro h'; rw [show v = .function r from h'] at h; cases h
  | fn f => cases h
  | object ps => intro h'; cases h'

/-- The keys of an ordinary object, in the order of EnumerateObjectProperties. -/
def PVal.keys : PVal → Option (List String)
  | .object ps => some (ps.map (·.key))
  | .value (.object ps) => some (ps.map (·.key))
  | _ => none

theorem keys_atProps (a : OptValue) : ∀ ps : List PProp, (atProps a ps).map (·.key) = ps.map (·.key)
  | [] => rfl
  | ⟨_, _⟩ :: ps => by simp [atProps, keys_atProps a ps]

theorem keys_at (a : OptValue) (o : PVal) (ks : List String) :
    o.keys = some ks ↔ ∃ ps, o.at a = .object ps ∧ ps.map (·.key) = ks := by
  cases o with
  | value v => cases v <;> simp [PVal.keys, PVal.at]
  | fn f => simp [PVal.keys, PVal.at]
  | object ps => simp [PVal.keys, PVal.at, keys_atProps]

/-! ## Computations with calls -/

section run
variable {α β : Type}

theorem bind_ok {m : Run α} {a : α} (h : m.result = .ok a) (f : α → Run β) :
    m.bind f = ⟨m.calls ++ (f a).calls, (f a).result⟩ := by
  unfold Run.bind; rw [h]

theorem bind_error {m : Run α} {e : XCode} (h : m.result = .error e) (f : α → Run β) :
    m.bind f = ⟨m.calls, .error e⟩ := by
  unfold Run.bind; rw [h]

/-- The calls of the option `n`. -/
def callsOf (n : String) (l : List Call) : List OptValue :=
  (l.filter (fun k => k.option == n)).map (·.arg)

theorem callsOf_append (n : String) (l l' : List Call) :
    callsOf n (l ++ l') = callsOf n l ++ callsOf n l' := by
  simp [callsOf, List.filter_append]

end run

/-- What `evaluate` reads: the result of the call, the value, or the default. -/
def input (v : PVal) (d arg : OptValue) : OptValue :=
  match v.asFn with
  | some f => f arg
  | none => orElse (v.at arg) d

/-- EvaluateFunctionOption (sec-evaluatefunctionoption): the call of a function, with the argument, and nothing
    else; the result is the value read, or `options_invalid_value`. -/
theorem evaluate_eq {α : Type} (n : String) (v : PVal) (d arg : OptValue) (read : OptValue → Option α) :
    evaluate n v d arg read =
      ⟨match v.asFn with | some _ => [⟨n, arg⟩] | none => [],
       match read (input v d arg) with | some x => .ok x | none => .error .options_invalid_value⟩ := by
  unfold evaluate input
  cases h : v.asFn with
  | some f =>
    rw [bind_ok (a := f arg) rfl]
    dsimp only [Run.call]
    cases read (f arg) <;> rfl
  | none =>
    rw [bind_ok (a := orElse (v.at arg) d) rfl]
    dsimp only [Run.ret]
    cases read (orElse (v.at arg) d) <;> rfl

/-! ## When the options are not accepted for the component -/

/-- The value of `css` or the result of its function is not accepted, and there is no `css` attribute
    (options.compile.css-value, options.compile.css-function). -/
def CssBad (o : PVal) (arg : OptValue) (c : Component) : Prop :=
  optAttr c "css" = none ∧ cssMode (input (o.get "css") (.string "external") arg) = none

/-- The result of the `customElement` function is not a Boolean (options.compile.custom-element-function). -/
def CeBad (o : PVal) (arg : OptValue) : Prop :=
  asBool (input (o.get "customElement") (.bool false) arg) = none

/-- The result of the `experimental.customRenderer` function is neither a String nor null, and there is no
    `customRenderer` attribute (options.compile.custom-renderer-function). -/
def RendererBad (o : PVal) (arg : OptValue) (c : Component) : Prop :=
  optAttr c "customRenderer" = none ∧ ∃ f, ((o.get "experimental").get "customRenderer").asFn = some f ∧
    (∀ s, f arg ≠ .string s) ∧ f arg ≠ .null

theorem resolveCss_result (o : PVal) (arg : OptValue) (c : Component) :
    (CssBad o arg c ∧ (resolveCss o arg c).result = .error .options_invalid_value) ∨
      (¬CssBad o arg c ∧ ∃ m, (resolveCss o arg c).result = .ok m) := by
  unfold resolveCss CssBad
  cases h : optAttr c "css" with
  | some a => exact .inr ⟨(fun h => by cases h.1), _, rfl⟩
  | none =>
    dsimp only
    rw [evaluate_eq]
    cases hr : cssMode (input (o.get "css") (.string "external") arg) with
    | none => exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    | some m => exact .inr ⟨(fun h => by cases h.2), m, rfl⟩

theorem resolveRunes_result (syn : JsSyntax) (o : PVal) (arg : OptValue) (c : Component) :
    ∃ r, (resolveRunes syn o arg c).result = .ok r := by
  unfold resolveRunes
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem resolveCe_result (o : PVal) (arg : OptValue) :
    (CeBad o arg ∧ (resolveCe o arg).result = .error .options_invalid_value) ∨
      (¬CeBad o arg ∧ ∃ b, (resolveCe o arg).result = .ok b) := by
  unfold resolveCe CeBad
  rw [evaluate_eq]
  cases hr : asBool (input (o.get "customElement") (.bool false) arg) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some m => exact .inr ⟨(fun h => by cases h), m, rfl⟩

theorem resolveRenderer_result (o : PVal) (arg : OptValue) (c : Component) :
    (RendererBad o arg c ∧ (resolveRenderer o arg c).result = .error .options_invalid_value) ∨
      (¬RendererBad o arg c ∧ ∃ v, (resolveRenderer o arg c).result = .ok v) := by
  unfold resolveRenderer RendererBad
  dsimp only
  cases hf : ((o.get "experimental").get "customRenderer").asFn with
  | none => exact .inr ⟨(by rintro ⟨_, f, h, _⟩; cases h), _, rfl⟩
  | some f =>
    dsimp only
    cases h : optAttr c "customRenderer" with
    | some a => exact .inr ⟨(fun h => by cases h.1), _, rfl⟩
    | none =>
      dsimp only
      rw [bind_ok (a := f arg) rfl]
      cases hr : f arg
      case string s => exact .inr ⟨(by rintro ⟨_, g, hg, h1, _⟩; cases hg; exact h1 s hr), _, rfl⟩
      case null => exact .inr ⟨(by rintro ⟨_, g, hg, _, h2⟩; cases hg; exact h2 hr), _, rfl⟩
      all_goals exact .inl ⟨⟨rfl, f, rfl, (fun s h' => by rw [hr] at h'; cases h'),
        (fun h' => by rw [hr] at h'; cases h')⟩, rfl⟩

/-! ## The whole resolution -/

/-- The calls of each step. -/
theorem css_calls (o : PVal) (arg : OptValue) (c : Component) : (resolveCss o arg c).calls =
    if optAttr c "css" = none ∧ ((o.get "css").asFn).isSome then [⟨"css", arg⟩] else [] := by
  unfold resolveCss
  cases h : optAttr c "css" with
  | some a => simp [Run.ret]
  | none =>
    dsimp only
    rw [evaluate_eq]
    cases (o.get "css").asFn <;> simp

theorem runes_calls (syn : JsSyntax) (o : PVal) (arg : OptValue) (c : Component) :
    ∀ k ∈ (resolveRunes syn o arg c).calls, k = ⟨"runes", arg⟩ := by
  unfold resolveRunes
  split
  · intro k hk; cases hk
  · split
    · intro k hk; simpa [Run.bind, Run.call, Run.ret] using hk
    · intro k hk; cases hk

theorem ce_calls (o : PVal) (arg : OptValue) : (resolveCe o arg).calls =
    if ((o.get "customElement").asFn).isSome then [⟨"customElement", arg⟩] else [] := by
  unfold resolveCe
  rw [evaluate_eq]
  cases (o.get "customElement").asFn <;> simp

theorem renderer_calls (o : PVal) (arg : OptValue) (c : Component) : (resolveRenderer o arg c).calls =
    if optAttr c "customRenderer" = none ∧
        (((o.get "experimental").get "customRenderer").asFn).isSome then
      [⟨"experimental.customRenderer", arg⟩] else [] := by
  unfold resolveRenderer
  dsimp only
  cases hf : ((o.get "experimental").get "customRenderer").asFn with
  | none => simp [Run.ret]
  | some f =>
    dsimp only
    cases h : optAttr c "customRenderer" with
    | some a => simp [Run.ret]
    | none =>
      dsimp only
      rw [bind_ok (a := f arg) rfl]
      cases hr : f arg <;> simp [Run.call, Run.ret, Run.throw]

theorem callsOf_runes (n : String) (hn : n ≠ "runes") (syn : JsSyntax) (o : PVal) (arg : OptValue)
    (c : Component) : callsOf n (resolveRunes syn o arg c).calls = [] := by
  unfold callsOf
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro k hk h
  rw [runes_calls syn o arg c k hk] at h
  exact hn (by simpa using h : "runes" = n).symm

/-- What ResolveComponentOptions does: it throws `options_invalid_value` exactly when one of the three function
    options is not accepted; it calls `css`, then `customElement` if `css` is accepted, then
    `experimental.customRenderer` if both are, each at most once and with `{ filename }`; and its record has
    the results. -/
theorem resolve_spec (syn : JsSyntax) (o : PVal) (filename : String) (c : Component) :
    let arg := callArg filename
    let r := resolve syn o filename c
    callsOf "css" r.calls = callsOf "css" (resolveCss o arg c).calls ∧
    (¬CssBad o arg c → callsOf "customElement" r.calls = callsOf "customElement" (resolveCe o arg).calls) ∧
    (¬CssBad o arg c → ¬CeBad o arg → callsOf "experimental.customRenderer" r.calls =
      callsOf "experimental.customRenderer" (resolveRenderer o arg c).calls) ∧
    ((CssBad o arg c ∨ CeBad o arg ∨ RendererBad o arg c) ∧ r.result = .error .options_invalid_value ∨
      ¬(CssBad o arg c ∨ CeBad o arg ∨ RendererBad o arg c) ∧ ∃ css runes ce renderer,
        (resolveCss o arg c).result = .ok css ∧ (resolveRunes syn o arg c).result = .ok runes ∧
        (resolveCe o arg).result = .ok ce ∧ (resolveRenderer o arg c).result = .ok renderer ∧
        r.result = .ok
          { css, runes, «namespace» := pickNs syn c ((o.get "namespace").at arg),
            immutable := pickBool syn c "immutable" ((o.get "immutable").at arg),
            accessors := pickBool syn c "accessors" ((o.get "accessors").at arg),
            preserveWhitespace := pickBool syn c "preserveWhitespace" ((o.get "preserveWhitespace").at arg),
            customElement := ce, async := optionBool (((o.get "experimental").get "async").at arg),
            customRenderer := renderer }) := by
  intro arg r
  have hc1 : callsOf "css" (resolveRunes syn o arg c).calls = [] := callsOf_runes _ (by decide) ..
  have hc2 : callsOf "css" (resolveCe o arg).calls = [] := by rw [ce_calls]; split <;> rfl
  have hc3 : callsOf "css" (resolveRenderer o arg c).calls = [] := by rw [renderer_calls]; split <;> rfl
  have he0 : callsOf "customElement" (resolveCss o arg c).calls = [] := by rw [css_calls]; split <;> rfl
  have he1 : callsOf "customElement" (resolveRunes syn o arg c).calls = [] := callsOf_runes _ (by decide) ..
  have he3 : callsOf "customElement" (resolveRenderer o arg c).calls = [] := by
    rw [renderer_calls]; split <;> rfl
  have hr0 : callsOf "experimental.customRenderer" (resolveCss o arg c).calls = [] := by
    rw [css_calls]; split <;> rfl
  have hr1 : callsOf "experimental.customRenderer" (resolveRunes syn o arg c).calls = [] :=
    callsOf_runes _ (by decide) ..
  have hr2 : callsOf "experimental.customRenderer" (resolveCe o arg).calls = [] := by
    rw [ce_calls]; split <;> rfl
  have hr : r = resolve syn o filename c := rfl
  unfold resolve at hr
  dsimp only at hr
  rw [show callArg filename = arg from rfl] at hr
  rcases resolveCss_result o arg c with ⟨hb, hx⟩ | ⟨hb, css, hx⟩
  · rw [bind_error hx] at hr
    rw [hr]
    exact ⟨rfl, fun h => absurd hb h, fun h => absurd hb h, .inl ⟨.inl hb, rfl⟩⟩
  · obtain ⟨runes, hu⟩ := resolveRunes_result syn o arg c
    rw [bind_ok hx, bind_ok hu] at hr
    rcases resolveCe_result o arg with ⟨hb', hx'⟩ | ⟨hb', ce, hx'⟩
    · rw [bind_error hx'] at hr
      rw [hr]
      refine ⟨?_, fun _ => ?_, fun _ h => absurd hb' h, .inl ⟨.inr (.inl hb'), rfl⟩⟩
      · simp [callsOf_append, hc1, hc2]
      · simp [callsOf_append, he0, he1]
    · rw [bind_ok hx'] at hr
      rcases resolveRenderer_result o arg c with ⟨hb'', hx''⟩ | ⟨hb'', v, hx''⟩
      · rw [bind_error hx''] at hr
        rw [hr]
        refine ⟨?_, fun _ => ?_, fun _ _ => ?_, .inl ⟨.inr (.inr hb''), rfl⟩⟩
        · simp [callsOf_append, hc1, hc2, hc3]
        · simp [callsOf_append, he0, he1, he3]
        · simp [callsOf_append, hr0, hr1, hr2]
      · rw [bind_ok hx''] at hr
        rw [hr]
        refine ⟨?_, fun _ => ?_, fun _ _ => ?_, .inr ⟨?_, css, runes, ce, v, hx, hu, hx', hx'', rfl⟩⟩
        · simp [callsOf_append, hc1, hc2, hc3, Run.ret]
        · simp [callsOf_append, he0, he1, he3, Run.ret]
        · simp [callsOf_append, hr0, hr1, hr2, Run.ret]
        · rintro (h | h | h)
          · exact hb h
          · exact hb' h
          · exact hb'' h

/-! ## The diagnostics of a compilation -/

/-- The options object has no fault (sec-compile-options-errors). -/
def Valid (i : Input) : Prop := ∀ k, ¬Fault component i.object k

theorem isOption_ext {k : XCode} (h : optionCode (.ext k) = true) : isOptionDiag (optionDiag (.ext k)) = true := by
  unfold isOptionDiag optionDiag
  simp only [h, Bool.true_or]

theorem mem_rest_not (i : Input) (e : Effective) (c : Component) {d : UDiag} (h : d ∈ rest i e c) :
    isOptionDiag d = false := by
  simpa using (List.mem_filter.mp h).2

/-- A diagnostic of the compile options comes from the validation or from the resolution. -/
theorem option_mem (i : Input) (c : Component) (hv : Valid i) {d : UDiag} (hd : isOptionDiag d = true) :
    d ∈ (compile i c).diagnostics ↔ passes i.options i.extra d = true ∧
      (d ∈ (removedWs i.object ++ Options.otherWarnings i.object).map optionDiag ∨
        d = optionDiag (.ext .options_invalid_value) ∧ (CssBad i.options (callArg i.filename) c ∨
          CeBad i.options (callArg i.filename) ∨ RendererBad i.options (callArg i.filename) c)) := by
  unfold compile
  rw [validate_ok hv]
  dsimp only
  obtain ⟨_, _, _, ⟨hb, hr⟩ | ⟨hb, _, _, _, _, _, _, _, _, hr⟩⟩ := resolve_spec i.syn i.options i.filename c
  · rw [hr]
    simp only [List.mem_filter, List.mem_append, List.mem_singleton, hb, and_true]
    exact and_comm
  · rw [hr]
    simp only [List.mem_filter, List.mem_append, hb, and_false, or_false]
    constructor
    · rintro ⟨h | h, hp⟩
      · exact ⟨hp, h⟩
      · rw [mem_rest_not i _ c h] at hd; cases hd
    · rintro ⟨hp, h⟩; exact ⟨.inl h, hp⟩

end SvelteElements.Pkg01SourceText11
