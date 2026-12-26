/-
  Annex D.6 (SvelteRender), work package 14-element-directives-05: what one computation of ApplyAction
  does (`applyUse`, `reevalUse`, `tearUse`), for every oracle: which events it makes, in which order,
  and with which result.
-/
import SvelteRender.Pkg14ElementDirectives05Names

namespace SvelteRender.Pkg14ElementDirectives05

open SvelteCore

variable {V H : Type} (O : JsOracle V H) (hst : JsHost (HM V H) V H)

/-! ## The monad -/

theorem bind_js_ok {α β : Type} {x : HM V H α} {f : α → UM V H β} {h h1 : H} {a : α}
    (hx : x h = (.ok a, h1)) : (js x >>= f) h = f a h1 := by
  show (match js x h with
    | ⟨.ok a, h1, e1⟩ => let o := f a h1; (⟨o.res, o.heap, e1 ++ o.evs⟩ : Out V H β)
    | ⟨.error e, h1, e1⟩ => ⟨.error e, h1, e1⟩) = _
  simp [js, hx]

theorem bind_js_error {α β : Type} {x : HM V H α} {f : α → UM V H β} {h h1 : H} {e : Err V}
    (hx : x h = (.error e, h1)) : (js x >>= f) h = ⟨.error e, h1, []⟩ := by
  show (match js x h with
    | ⟨.ok a, h1, e1⟩ => let o := f a h1; (⟨o.res, o.heap, e1 ++ o.evs⟩ : Out V H β)
    | ⟨.error e, h1, e1⟩ => ⟨.error e, h1, e1⟩) = _
  simp [js, hx]

theorem bind_emit {β : Type} {e : Ev V} {f : Unit → UM V H β} (h : H) :
    (emit e >>= f) h = ⟨(f () h).res, (f () h).heap, e :: (f () h).evs⟩ := rfl

theorem bind_pure {α β : Type} (a : α) (f : α → UM V H β) (h : H) :
    ((pure a : UM V H α) >>= f) h = f a h := rfl

theorem pure_evs {α : Type} (a : α) (h : H) : ((pure a : UM V H α) h).evs = [] := rfl

/-- A computation that ended, followed by another one. -/
theorem bind_ok {α β : Type} {x : UM V H α} {f : α → UM V H β} {h h1 : H} {a : α} {e1 : List (Ev V)}
    (hx : x h = ⟨.ok a, h1, e1⟩) :
    (x >>= f) h = ⟨(f a h1).res, (f a h1).heap, e1 ++ (f a h1).evs⟩ := by
  show (match x h with
    | ⟨.ok a, h1, e1⟩ => let o := f a h1; (⟨o.res, o.heap, e1 ++ o.evs⟩ : Out V H β)
    | ⟨.error e, h1, e1⟩ => ⟨.error e, h1, e1⟩) = _
  simp [hx]

theorem bind_error {α β : Type} {x : UM V H α} {f : α → UM V H β} {h h1 : H} {e : Err V} {e1 : List (Ev V)}
    (hx : x h = ⟨.error e, h1, e1⟩) : (x >>= f) h = ⟨.error e, h1, e1⟩ := by
  show (match x h with
    | ⟨.ok a, h1, e1⟩ => let o := f a h1; (⟨o.res, o.heap, e1 ++ o.evs⟩ : Out V H β)
    | ⟨.error e, h1, e1⟩ => ⟨.error e, h1, e1⟩) = _
  simp [hx]

/-- All events of a computation satisfy `P`. -/
def All (P : Ev V → Prop) {α : Type} (x : UM V H α) : Prop := ∀ h, ∀ e ∈ (x h).evs, P e

variable {P : Ev V → Prop}

theorem all_pure {α : Type} (a : α) : All P (pure a : UM V H α) := by intro h e he; cases he

theorem all_js {α : Type} (x : HM V H α) : All P (js x) := by intro h e he; cases he

theorem all_emit {e : Ev V} (he : P e) : All P (emit e : UM V H Unit) := by
  intro h x hx; rw [List.mem_singleton.mp hx]; exact he

theorem all_bind {α β : Type} {x : UM V H α} {f : α → UM V H β} (hx : All P x) (hf : ∀ a, All P (f a)) :
    All P (x >>= f) := by
  intro h e he
  cases hr : x h with
  | mk r h1 e1 =>
    have h0 := hx h
    rw [hr] at h0
    cases r with
    | ok a =>
      rw [bind_ok hr] at he
      rcases List.mem_append.mp he with h' | h'
      · exact h0 e h'
      · exact hf a h1 e h'
    | error x => rw [bind_error hr] at he; exact h0 e he

theorem all_ite {α : Type} {c : Prop} [Decidable c] {x y : UM V H α} (hx : All P x) (hy : All P y) :
    All P (if c then x else y) := by split <;> assumption

theorem all_callL {f t : V} {args : List V} {e : V → V → List V → Ev V} (he : P (e f t args)) :
    All P (callL O hst e f t args) := by
  intro h x hx
  unfold callL at hx
  split at hx
  · exact all_bind (all_emit he) (fun _ => all_js _) h x hx
  · cases hx

/-! ## The parts of the user effect -/

/-- An event of the first run of the `render` effect. -/
def IsFirst : Ev V → Prop
  | .first _ => True
  | _ => False

theorem all_flag (p : V) (k : String) : All P (flag O hst p k) :=
  all_ite (all_bind (all_js _) (fun _ => all_pure _)) (all_pure _)

/-- After the call, the user effect makes no call and no Invoke: it only evaluates the parameter
    expression in the first run of the `render` effect (steps 1.b to 1.d of sec-applyaction). -/
theorem settle_events (payload : V) (param : Option Js) : All IsFirst (settle O hst payload param) := by
  unfold settle
  refine all_bind ?_ (fun _ => all_bind (all_flag O hst _ _) (fun _ => all_pure _))
  unfold watchUse
  cases param with
  | none => exact all_pure _
  | some e =>
    refine all_bind (all_flag O hst _ _) (fun b => ?_)
    exact all_ite (all_bind (all_js _) (fun _ => all_bind (all_emit trivial) (fun _ => all_pure _)))
      (all_pure _)

/-- An event of the user effect of ApplyAction: not a re-evaluation, and no Invoke. -/
def IsApply : Ev V → Prop
  | .param _ | .first _ | .act _ _ _ => True
  | _ => False

theorem isApply_of_first {e : Ev V} (h : IsFirst e) : IsApply e := by
  cases e <;> first | trivial | cases h

theorem applyUse_events (d : Directive) (el : V) : All IsApply (applyUse O hst d el) := by
  unfold applyUse
  refine all_bind ?_ (fun args => all_bind ?_ (fun p => fun h e he =>
    isApply_of_first (settle_events O hst p _ h e he)))
  · unfold argsOf
    cases paramOf d with
    | none => exact all_pure _
    | some e => exact all_bind (all_js _) (fun _ => all_bind (all_emit trivial) (fun _ => all_pure _))
  · unfold callUse
    exact all_bind (all_js _) (fun _ => all_ite (all_pure _) (all_callL O hst trivial))

/-- The property `key` of the payload as `flag` reads it: falsy for a falsy payload. -/
theorem flag_falsy {p : V} (hp : O.toBoolean p = false) (key : String) (h : H) :
    flag O hst p key h = ⟨.ok false, h, []⟩ := by
  unfold flag; simp only [hp, Bool.false_eq_true, ite_false]; rfl

theorem flag_get {p : V} (hp : O.toBoolean p = true) {key : String} {h h1 : H} {w : V}
    (hg : (O.get hst p key : HM V H V) h = (.ok w, h1)) :
    flag O hst p key h = ⟨.ok (O.toBoolean w), h1, []⟩ := by
  unfold flag; simp only [hp, ite_true]; rw [bind_js_ok hg]; rfl

/-- What the user effect returned (steps 1.c and 1.d of sec-applyaction), when it ran to its end. -/
theorem settle_ok {payload : V} {param : Option Js} {h : H} {a : Applied V}
    (ha : (settle O hst payload param h).res = .ok a) :
    a.payload = payload ∧ a.prev = none ∧ (param = none → a.watch = false) ∧
      (∀ e, param = some e → (flag O hst payload "update" h).res = .ok a.watch) ∧
      ∃ h', (flag O hst payload "destroy" h').res = .ok a.destroys ∧
        ((param = none ∨ (flag O hst payload "update" h).res = .ok false) →
          h' = if param.isSome then (flag O hst payload "update" h).heap else h) := by
  unfold settle at ha
  unfold watchUse at ha
  -- the last part
  have tail : ∀ (u : Bool) (h1 : H) (a : Applied V),
      ((flag O hst payload "destroy" >>= fun dst => (pure ⟨payload, u, none, dst⟩ : UM V H (Applied V))) h1).res
        = .ok a → a.payload = payload ∧ a.prev = none ∧ a.watch = u ∧
          (flag O hst payload "destroy" h1).res = .ok a.destroys := by
    intro u h1 a h2
    cases hr : flag O hst payload "destroy" h1 with
    | mk r h3 e3 =>
      cases r with
      | ok w => rw [bind_ok hr] at h2; cases h2; exact ⟨rfl, rfl, rfl, rfl⟩
      | error e => rw [bind_error hr] at h2; cases h2
  cases param with
  | none =>
    obtain ⟨h1, h2, h3, h4⟩ := tail false h a ha
    exact ⟨h1, h2, fun _ => h3, fun e he => (by cases he), h, h4, fun _ => rfl⟩
  | some e =>
    cases hr : flag O hst payload "update" h with
    | mk r h1 e1 =>
      cases r with
      | error x =>
        rw [bind_error (e := x) (h1 := h1) (e1 := e1) (bind_error hr)] at ha; cases ha
      | ok u =>
        cases u with
        | false =>
          have h0 := bind_ok (f := fun (b : Bool) => (if b then (do
              let v ← js (O.evaluate hst e); emit (.first v); pure true) else pure false : UM V H Bool)) hr
          rw [bind_ok h0] at ha
          obtain ⟨h2, h3, h4, h5⟩ := tail false h1 a ha
          exact ⟨h2, h3, fun h => (by cases h), fun e' _ => by rw [h4], h1, h5, fun _ => rfl⟩
        | true =>
          cases hv : (O.evaluate hst e : HM V H V) h1 with
          | mk rv h2 =>
            have h0 := bind_ok (f := fun (b : Bool) => (if b then (do
              let v ← js (O.evaluate hst e); emit (.first v); pure true) else pure false : UM V H Bool)) hr
            simp only [ite_true] at h0
            cases rv with
            | error x =>
              rw [bind_js_error hv] at h0
              rw [bind_error h0] at ha; cases ha
            | ok v =>
              rw [bind_js_ok hv] at h0
              rw [bind_ok h0] at ha
              obtain ⟨h3, h4, h5, h6⟩ := tail true _ a ha
              refine ⟨h3, h4, fun h => (by cases h), fun e' _ => by rw [h5], _, h6, fun h => ?_⟩
              rcases h with h | h <;> cases h

/-! ## The user effect with the call of the action -/

/-- The arguments (use.call): without a value the element, and with one the element and the value of
    the parameter expression, which is evaluated once; `h1` is the heap after it. -/
inductive Args (el : V) : Option Js → H → List V → List (Ev V) → H → Prop
  | none (h : H) : Args el none h [el] [] h
  | some {e : Js} {h h1 : H} {v : V} (he : (O.evaluate hst e : HM V H V) h = (.ok v, h1)) :
    Args el (some e) h [el, v] [.param v] h1

theorem argsOf_eq {el : V} {param : Option Js} {h h1 : H} {args : List V} {e1 : List (Ev V)}
    (ha : Args O hst el param h args e1 h1) : argsOf O hst el param h = ⟨.ok args, h1, e1⟩ := by
  cases ha with
  | none => rfl
  | some he => unfold argsOf; simp only; rw [bind_js_ok he]; rfl

theorem applyUse_eq {d : Directive} {el : V} {h h1 : H} {args : List V} {e1 : List (Ev V)}
    (ha : Args O hst el (paramOf d) h args e1 h1) :
    applyUse O hst d el h =
      let o := (callUse O hst d.name args >>= fun p => settle O hst p (paramOf d)) h1
      ⟨o.res, o.heap, e1 ++ o.evs⟩ := by
  unfold applyUse; exact bind_ok (argsOf_eq O hst ha)

/-- The call of a callable action reference. -/
theorem callUse_callable {name : String} {args : List V} {h h1 : H} {t f : V}
    (hr : (refOf O hst name : HM V H (V × V)) h = (.ok (t, f), h1)) (hn : isNullish O f = false)
    (hc : O.isCallable h1 f = true) :
    callUse O hst name args h =
      ⟨((O.call hst f t args : HM V H V) h1).1, ((O.call hst f t args : HM V H V) h1).2, [.act f t args]⟩ := by
  unfold callUse
  rw [bind_js_ok hr]
  simp only [hn, Bool.false_eq_true, ite_false]
  unfold callL
  simp only [hc, ite_true]
  rfl

/-- **The run of the user effect when the action reference is callable** (use.call): the parameter
    expression is evaluated first, if there is one; then the function is called once, with the this
    value of the reference, the element and that value; after it nothing is called, and the parameter
    expression is evaluated at most in the first run of the `render` effect. If the call throws, the
    effect throws the same value. -/
theorem applyUse_callable {d : Directive} {el : V} {h h1 h2 : H} {args : List V} {e1 : List (Ev V)}
    {t f : V} (ha : Args O hst el (paramOf d) h args e1 h1)
    (hr : (refOf O hst d.name : HM V H (V × V)) h1 = (.ok (t, f), h2)) (hn : isNullish O f = false)
    (hc : O.isCallable h2 f = true) :
    ∃ rest, (applyUse O hst d el h).evs = e1 ++ .act f t args :: rest ∧ (∀ x ∈ rest, IsFirst x) ∧
      (∀ x, ((O.call hst f t args : HM V H V) h2).1 = .error x → (applyUse O hst d el h).res = .error x) ∧
      (∀ p, ((O.call hst f t args : HM V H V) h2).1 = .ok p → (applyUse O hst d el h).res =
        (settle O hst p (paramOf d) ((O.call hst f t args : HM V H V) h2).2).res) := by
  rw [applyUse_eq O hst ha]
  have hcall := callUse_callable O hst (args := args) hr hn hc
  cases hr' : ((O.call hst f t args : HM V H V) h2) with
  | mk r h3 =>
    rw [hr'] at hcall
    cases r with
    | error x =>
      refine ⟨[], ?_, by simp, fun y hy => ?_, fun p hp => by cases hp⟩
      · simp only [bind_error hcall]
      · cases hy; simp only [bind_error hcall]
    | ok p =>
      refine ⟨(settle O hst p (paramOf d) h3).evs, ?_, settle_events O hst _ _ _,
        ⟨fun y hy => (by cases hy), fun q hq => ?_⟩⟩
      · simp only [bind_ok hcall]; rfl
      · cases hq; simp only [bind_ok hcall]

/-- The run of the user effect when the action reference is undefined or null (use.nullish). -/
theorem applyUse_nullish {d : Directive} {el : V} {h h1 h2 : H} {args : List V} {e1 : List (Ev V)}
    {t f : V} (hu : O.toBoolean O.undefined = false) (ha : Args O hst el (paramOf d) h args e1 h1)
    (hr : (refOf O hst d.name : HM V H (V × V)) h1 = (.ok (t, f), h2)) (hn : isNullish O f = true) :
    applyUse O hst d el h = ⟨.ok ⟨O.undefined, false, none, false⟩, h2, e1⟩ := by
  rw [applyUse_eq O hst ha]
  have hcall : callUse O hst d.name args h1 = ⟨.ok O.undefined, h2, []⟩ := by
    unfold callUse; rw [bind_js_ok hr]; simp only [hn, ite_true]; rfl
  have hset : settle O hst O.undefined (paramOf d) h2 = ⟨.ok ⟨O.undefined, false, none, false⟩, h2, []⟩ := by
    unfold settle
    have h1 := flag_falsy O hst hu "destroy" h2
    cases paramOf d with
    | none => rw [bind_ok (x := watchUse O hst O.undefined none) (h1 := h2) (e1 := []) rfl, bind_ok h1]; rfl
    | some e =>
      have h2' := flag_falsy O hst hu "update" h2
      rw [bind_ok (h1 := h2) (a := false) (e1 := []) (by
        show (flag O hst O.undefined "update" >>= _) h2 = _
        rw [bind_ok h2']; rfl), bind_ok h1]; rfl
  simp only [bind_ok hcall, hset, List.append_nil]

/-- The run of the user effect when the action reference is neither callable nor nullish
    (use.not-callable). -/
theorem applyUse_not_callable {d : Directive} {el : V} {h h1 h2 : H} {args : List V} {e1 : List (Ev V)}
    {t f : V} (ha : Args O hst el (paramOf d) h args e1 h1)
    (hr : (refOf O hst d.name : HM V H (V × V)) h1 = (.ok (t, f), h2)) (hn : isNullish O f = false)
    (hc : O.isCallable h2 f = false) :
    applyUse O hst d el h = ⟨.error (.js (O.intrinsic "TypeError")), h2, e1⟩ := by
  rw [applyUse_eq O hst ha]
  have hcall : callUse O hst d.name args h1 = ⟨.error (.js (O.intrinsic "TypeError")), h2, []⟩ := by
    unfold callUse; rw [bind_js_ok hr]
    simp only [hn, Bool.false_eq_true, ite_false]
    unfold callL
    simp only [hc, Bool.false_eq_true, ite_false]
    rfl
  simp only [bind_error hcall, List.append_nil]

/-- An exception of the parameter expression: nothing is called (use.call). -/
theorem applyUse_param_throws {d : Directive} {el : V} {h h1 : H} {e : Js} {x : Err V}
    (hp : paramOf d = some e) (he : (O.evaluate hst e : HM V H V) h = (.error x, h1)) :
    applyUse O hst d el h = ⟨.error x, h1, []⟩ := by
  unfold applyUse
  refine bind_error ?_
  rw [hp]; unfold argsOf; simp only; exact bind_js_error he

/-- An exception of the action reference: nothing is called (use.call). -/
theorem applyUse_ref_throws {d : Directive} {el : V} {h h1 h2 : H} {args : List V} {e1 : List (Ev V)}
    {x : Err V} (ha : Args O hst el (paramOf d) h args e1 h1)
    (hr : (refOf O hst d.name : HM V H (V × V)) h1 = (.error x, h2)) :
    applyUse O hst d el h = ⟨.error x, h2, e1⟩ := by
  rw [applyUse_eq O hst ha]
  have hcall : callUse O hst d.name args h1 = ⟨.error x, h2, []⟩ := bind_js_error hr
  simp only [bind_error hcall, List.append_nil]

/-! ## Re-evaluations and teardowns -/

/-- What Invoke does: its event, then the call of the property with the object as the this value, if
    the property is callable (ECMA-262 7.3.20). -/
theorem invokeL_evs (obj : V) (key : String) (args : List V) (h : H) :
    (invokeL O hst obj key args h).evs = [.invoke key obj args] ∨
      ∃ f h1, (O.get hst obj key : HM V H V) h = (.ok f, h1) ∧ O.isCallable h1 f = true ∧
        (invokeL O hst obj key args h).evs = [.invoke key obj args, .fn f obj args] := by
  unfold invokeL
  rw [bind_emit]
  cases hg : (O.get hst obj key : HM V H V) h with
  | mk r h1 =>
    cases r with
    | error x => left; simp only [bind_js_error hg]
    | ok f =>
      rw [bind_js_ok hg]
      unfold callL
      cases hc : O.isCallable h1 f with
      | false => left; simp only [Bool.false_eq_true, ite_false]; rfl
      | true => right; exact ⟨f, h1, rfl, hc, by simp only [ite_true]; rfl⟩

/-- Invoke of a callable property (ECMA-262 7.3.20). -/
theorem invokeL_callable {obj f : V} {key : String} {args : List V} {h h1 : H}
    (hg : (O.get hst obj key : HM V H V) h = (.ok f, h1)) (hc : O.isCallable h1 f = true) :
    invokeL O hst obj key args h =
      ⟨((O.call hst f obj args : HM V H V) h1).1, ((O.call hst f obj args : HM V H V) h1).2,
        [.invoke key obj args, .fn f obj args]⟩ := by
  unfold invokeL
  rw [bind_emit, bind_js_ok hg]
  unfold callL
  simp only [hc, ite_true]
  rfl

/-- The events of a re-evaluation (step 1.c.iii of sec-applyaction, use.update.comparison): none if the
    expression throws; otherwise the re-evaluation, alone when the value is SafeEquals to the one of the
    previous `update` call, and followed by the events of Invoke of `update` with the value (`hc`) when it
    is not. -/
inductive ReEvs (a : Applied V) : List (Ev V) → Applied V → Prop
  | threw : ReEvs a [] a
  | same {v : V} (hs : a.prev.any (fun q => safeEq O q v) = true) : ReEvs a [.reval v] a
  | update {v : V} (hs : a.prev.any (fun q => safeEq O q v) = false) (tl : List (Ev V))
      (ht : tl = [] ∨ ∃ f, tl = [.fn f a.payload [v]])
      (hc : ∃ (sc : Scope V) (h : H), .invoke "update" a.payload [v] :: tl =
        (invokeL O (hostH sc) a.payload "update" [v] h).evs) :
      ReEvs a (.reval v :: .invoke "update" a.payload [v] :: tl) { a with prev := some v }

theorem reeval_evs (sc : Scope V) (d : Directive) (a : Applied V) (h : H) :
    ∃ b x, (reevalUse O (hostH sc) d a h).res = .ok (b, x) ∧ ReEvs O a (reevalUse O (hostH sc) d a h).evs b := by
  generalize hh : (hostH sc : JsHost (HM V H) V H) = hst
  unfold reevalUse
  cases paramOf d with
  | none => exact ⟨a, none, rfl, .threw⟩
  | some e =>
    simp only
    cases hv : (O.evaluate hst e : HM V H V) h with
    | mk r h1 =>
      have hc : completion (js (O.evaluate hst e)) h = (⟨.ok r, h1, []⟩ : Out V H _) := by
        unfold completion js; rw [hv]
      rw [bind_ok hc]
      cases r with
      | error x => exact ⟨a, some x, rfl, .threw⟩
      | ok v =>
        simp only [bind_emit, List.nil_append]
        cases hs : a.prev.any (fun q => safeEq O q v) with
        | true =>
          simp only [ite_true]
          exact ⟨a, none, rfl, .same hs⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have hi : completion (invokeL O hst a.payload "update" [v]) h1 =
              (⟨.ok (invokeL O hst a.payload "update" [v] h1).res,
                (invokeL O hst a.payload "update" [v] h1).heap,
                (invokeL O hst a.payload "update" [v] h1).evs⟩ : Out V H _) := rfl
          rw [bind_ok hi]
          have hev : ∃ tl, (invokeL O hst a.payload "update" [v] h1).evs =
              .invoke "update" a.payload [v] :: tl ∧ (tl = [] ∨ ∃ f, tl = [.fn f a.payload [v]]) := by
            rcases invokeL_evs O hst a.payload "update" [v] h1 with h | ⟨f, _, _, _, h⟩
            · exact ⟨[], h, .inl rfl⟩
            · exact ⟨_, h, .inr ⟨f, rfl⟩⟩
          obtain ⟨tl, h2, h3⟩ := hev
          have h4 : ∃ (sc : Scope V) (h : H), .invoke "update" a.payload [v] :: tl =
              (invokeL O (hostH sc) a.payload "update" [v] h).evs := ⟨sc, h1, by rw [hh, h2]⟩
          rw [h2]
          cases (invokeL O hst a.payload "update" [v] h1).res with
          | error x =>
            refine ⟨_, _, rfl, ?_⟩
            have := ReEvs.update (O := O) hs tl h3 h4
            simpa [pure_evs] using this
          | ok w =>
            refine ⟨_, _, rfl, ?_⟩
            have := ReEvs.update (O := O) hs tl h3 h4
            simpa [pure_evs] using this

theorem reEvs_fields {a b : Applied V} {l : List (Ev V)} (h : ReEvs O a l b) :
    b.payload = a.payload ∧ b.watch = a.watch ∧ b.destroys = a.destroys := by
  cases h <;> exact ⟨rfl, rfl, rfl⟩

/-- The teardown of an action without a truthy `destroy` does nothing (use.destroy). -/
theorem tearUse_none {a : Applied V} (ha : a.destroys = false) (h : H) :
    tearUse O hst a h = ⟨.ok (), h, []⟩ := by
  unfold tearUse; simp only [ha, Bool.false_eq_true, ite_false]; rfl

/-- The teardown of an action with a truthy `destroy` is Invoke(payload, "destroy", « ») (step 1.d of
    sec-applyaction, use.destroy). -/
theorem tearUse_some {a : Applied V} (ha : a.destroys = true) (h : H) :
    (tearUse O hst a h).evs = (invokeL O hst a.payload "destroy" [] h).evs ∧
      (∀ x, (tearUse O hst a h).res = .error x ↔ (invokeL O hst a.payload "destroy" [] h).res = .error x) := by
  unfold tearUse
  simp only [ha, ite_true]
  cases hr : invokeL O hst a.payload "destroy" [] h with
  | mk r h1 e1 =>
    cases r with
    | ok w =>
      rw [bind_ok hr]
      refine ⟨?_, fun x => ⟨fun h => ?_, fun h => by cases h⟩⟩
      · show e1 ++ [] = _; simp
      · cases h
    | error x => rw [bind_error hr]; exact ⟨rfl, fun y => ⟨fun h => (by cases h; rfl), fun h => (by cases h; rfl)⟩⟩

end SvelteRender.Pkg14ElementDirectives05
