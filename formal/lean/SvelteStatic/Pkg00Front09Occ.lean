/-
  Annex D.5 (SvelteStatic), work package 00-front-09: once for each occurrence of its condition
  (conformance.runtime.warning-code, conformance.runtime.no-other-warnings,
  conformance.profile.dev-diagnostics).

  `Case dev occ t`: the run of one operation, compiled in the mode `dev`, in which the conditions of the
  clauses hold as `occ` lists them (one code for each occurrence, whatever the mode is), emitted the
  warnings `t`. The conditions are those of the owner clauses, in the words of the theorems of their
  packages; they do not mention the mode. `exact`: `t` is `occ`, without the codes that the mode excludes.
-/
import SvelteStatic.Pkg00Front09Runs

namespace SvelteStatic.Pkg00Front09

/-- One occurrence of the condition `p` of the code `c`, if it holds. -/
noncomputable def occ (p : Prop) (c : String) : List String := open Classical in if p then [c] else []

theorem occ_true {p : Prop} (h : p) (c : String) : occ p c = [c] := by unfold occ; simp [h]
theorem occ_false {p : Prop} (h : ¬ p) (c : String) : occ p c = [] := by unfold occ; simp [h]

/-- The code is a development-only warning. -/
def DevOnly (c : String) : Prop := warnsIn true c = true ∧ warnsIn false c = false
/-- The code is a warning of both modes. -/
def Both (c : String) : Prop := warnsIn true c = true ∧ warnsIn false c = true

theorem of_dev {dev : Bool} {p : Prop} {c : String} {t : List String} (hc : DevOnly c) (h1 : dev = true ∧ p → t = [c])
    (h2 : ¬ (dev = true ∧ p) → t = []) : t = (occ p c).filter (warnsIn dev) := by
  by_cases hp : p
  · rw [occ_true hp]
    cases dev
    · rw [h2 (by simp)]; simp [hc.2]
    · rw [h1 ⟨rfl, hp⟩]; simp [hc.1]
  · rw [occ_false hp, h2 (by simp [hp])]; rfl

theorem of_both {p : Prop} {c : String} {t : List String} (hc : Both c) (dev : Bool) (h1 : p → t = [c]) (h2 : ¬ p → t = []) :
    t = (occ p c).filter (warnsIn dev) := by
  by_cases hp : p
  · rw [occ_true hp, h1 hp]; cases dev <;> simp [hc.1, hc.2]
  · rw [occ_false hp, h2 hp]; rfl

theorem of_when {dev b : Bool} {c : String} {t : List String} (hc : DevOnly c) (h : t = when (dev && b) c) :
    t = (occ (b = true) c).filter (warnsIn dev) := by
  subst h; exact of_dev hc (fun h => by simp [when, h.1, h.2]) (fun h => by cases dev <;> cases b <;> simp_all [when])

/-- `derived_inert` for the derived `d`. -/
def inertOf {V X : Type} (d : Nat) : SvelteReactivity.Pkg05DerivedEffects03.Ev V X → Option String
  | .warn e => if e = d then some "derived_inert" else none
  | _ => none

theorem inertOf_none {V X : Type} {d : Nat} {L : List (SvelteReactivity.Pkg05DerivedEffects03.Ev V X)}
    (h : SvelteReactivity.Pkg05DerivedEffects03.Ev.warn d ∉ L) : L.filterMap (inertOf d) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  cases e with
  | warn x => simp only [inertOf]; split
              · rename_i hx; subst hx; exact absurd he h
              · rfl
  | _ => rfl

theorem handler_none {l : List SvelteRender.Pkg12Events04.Obs} (h : ∀ x k, SvelteRender.Pkg12Events04.Obs.warn x k ∉ l) :
    l.filterMap handlerCode = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e he
  cases e with
  | warn x k => exact absurd he (h x k)
  | _ => rfl

theorem nodup_filter {l : List Nat} (h : l.Nodup) (j : Nat) : l.filter (· == j) = if j ∈ l then [j] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    rw [List.filter_cons, ih h2]
    by_cases ha : a = j
    · subst ha; simp [h1]
    · simp [ha, Ne.symm ha]

mutual
theorem diffs_codes (same : Same) (ρ : SvelteSSR.Pkg18SsrHydration05.Env) : ∀ (s c : SvelteSSR.Pkg18SsrHydration05.IT), ∀ x ∈ diffs same ρ s c, DevOnly x
  | s, c, x, h => by
    unfold diffs at h
    split at h
    · rcases List.mem_append.mp h with h | h
      · rw [List.eq_of_mem_replicate h]; exact ⟨by decide +kernel, by decide +kernel⟩
      · exact diffsL_codes same ρ _ _ x h
    · rw [(mem_when h).1]; exact ⟨by decide +kernel, by decide +kernel⟩
    · split at h
      · exact diffsL_codes same ρ _ _ x h
      · cases h
    · exact diffsL_codes same ρ _ _ x h
    · cases h

theorem diffsL_codes (same : Same) (ρ : SvelteSSR.Pkg18SsrHydration05.Env) : ∀ (s c : List SvelteSSR.Pkg18SsrHydration05.IT), ∀ x ∈ diffsL same ρ s c, DevOnly x
  | [], c, x, h => by unfold diffsL at h; cases h
  | s :: ss, [], x, h => by unfold diffsL at h; cases h
  | s :: ss, c :: cs, x, h => by
    unfold diffsL at h
    rcases List.mem_append.mp h with h | h
    · exact diffs_codes same ρ s c x h
    · exact diffsL_codes same ρ ss cs x h
end

theorem filter_dev {l : List String} (h : ∀ x ∈ l, DevOnly x) (dev : Bool) : l.filter (warnsIn dev) = if dev then l else [] := by
  cases dev
  · simp only [Bool.false_eq_true, ite_false, List.filter_eq_nil_iff]; exact fun x hx => by simp [(h x hx).2]
  · simp only [ite_true, List.filter_eq_self]; exact fun x hx => (h x hx).1

section cases
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

/-- One operation ran, compiled in the mode `dev`; `occ` are the occurrences of the conditions of the clauses in the run, in
    order, by the codes that they require, and `t` is what the operation emitted. -/
inductive Case : Bool → List String → List String → Prop
  /-- state.dev.console-log. -/
  | console {P : Type} [DecidableEq P] (E : StateExt.Env P) (client : Bool) (bound : String → Bool) (c : Callee)
      (args : List (XJ P)) {call : M P Unit} (hc : KeepW call) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Case E.dev (occ ((client && isConsoleCall bound c && args.any (isStateProxy E)) = true) "console_log_state")
        (newWarns (consoleCall E client bound c args call) eq σ h)
  /-- state.dev.equality-operator, for the four operators. -/
  | equality {P : Type} [DecidableEq P] (E : StateExt.Env P) (R : XJ P → XJ P → Bool) (client neg : Bool) (a b : XJ P)
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Case E.dev (occ (client = true ∧ eqOp R neg a b ≠ eqOp R neg (unwrap E h a) (unwrap E h b)) "state_proxy_equality_mismatch")
        (newWarns (equalityExpr E R client neg a b) eq σ h)
  /-- state.dev.equality-array-methods. -/
  | search {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvKeepW E) (client mounted : Bool) (o item : XJ P)
      (m : Search) (fi : Option Int) {eq : Nat → SV P → SV P → Bool} {σ σ1 σ2 : Nat → SV P} {h h1 h2 : H P}
      {r : Int × Bool × Nat} {xs : List (XJ P)} {A B : List (Prg.Act (SV P))}
      (e1 : (searchA E o item m fi h).exec eq σ = (.ok r h1, A, σ1))
      (e2 : (readAll E o (scanned m r.2.2 fi) h1).exec eq σ1 = (.ok xs h2, B, σ2)) :
      Case E.dev (occ ((client && mounted && !r.2.1 && xs.any fun x => xjEq E.O (unwrap E h2 x) item) = true)
          "state_proxy_equality_mismatch")
        (newWarns (devSearch E client mounted o item m fi (searchA E o item m fi)) eq σ h)
  /-- state.snapshot.warning. -/
  | snapshot {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvKeepW E) (fuel : Nat) (v : XJ P)
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Case E.dev (occ (uncloned E fuel v eq σ h ≠ 0) "state_snapshot_uncloneable") (newWarns (snapshotExpr E fuel v) eq σ h)
  /-- props.mutate.warning. -/
  | mutation {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) {I : Inst P}
      (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
      (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) {d : Field P} (hroot : m.root = .prop d)
      {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 : H P} {B : List (Prg.Act (SV P))}
      (hprod : (Pkg06Props06.mutate E (prod I) m h).exec eq σ = (.ok () h1, B, σ1))
      (hok : ∃ h2, ((Pkg06Props06.mutate E I m h).exec eq σ).1 = .ok () h2) (hn : NotAssigned d h1 σ1)
      (hf : ∀ v h', ((propGet I.args d.key h1).exec eq σ1).1 = .ok v h' → v = .undef → d.fallback = none) :
      Case I.dev (occ (Warns E eq (asDev I) m d h1 σ1) "ownership_invalid_mutation") (newWarns (Pkg06Props06.mutate E I m) eq σ h)
  /-- props.ownership.binding. -/
  | binding {P : Type} [DecidableEq P] (E : StateExt.Env P) {I : Inst P} {d : Field P} (hA : KeepW (readLocal I.args d))
      (ignored : Bool) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P}
      (hr : ∃ v h1, ((readLocal I.args d h).exec eq σ).1 = .ok v h1) :
      Case I.dev (occ (BindWarns E eq (asDev I) d ignored h σ) "ownership_invalid_binding") (newWarns (bindChild E I d ignored) eq σ h)
  /-- state.dev.assignment-value-stale. -/
  | assign {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) (J : JS P) (client used : Bool) (o : XJ P)
      (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs) (op : AssignOp) {eq : Nat → SV P → SV P → Bool} {σ σ1 σ2 : Nat → SV P}
      {h h1 h2 : H P} {a cur : XJ P} {A B : List (Prg.Act (SV P))}
      (h1e : (assignMember E J o k rhs op h).exec eq σ = (.ok a h1, A, σ1))
      (h2e : (untrack (getMember E o k) h1).exec eq σ1 = (.ok cur h2, B, σ2)) :
      Case E.dev (occ ((client && used && isStateProxy E cur && !xjEq E.O a cur) = true) "assignment_value_stale")
        (newWarns (assignUsed E J client used o k rhs op) eq σ h)
  /-- bind.dev.non-reactive. -/
  | check {P : Type} [DecidableEq P] (E : StateExt.Env P) (s : BindSite) (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey)
      (rs : List (BindRun P)) :
      Case E.dev (occ ((s.checked && client && rs.any fun r => !r.viaStore && !hasDeps E eq k r) = true) "binding_property_non_reactive")
        (checkSite E s client eq k rs)
  /-- derived.inert, derived.inert.paused: a derived whose owner is destroyed or paused is read, or checked by a flush, after a
      change of a dependency. -/
  | derived {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (read : Bool) {stk chk : List Nat}
      {st st' : Pkg05DerivedEffects03.St V X} {d : Nat} {v : Except X V} (hi : Pkg05DerivedEffects03.Inv st)
      (ho : Pkg05DerivedEffects03.Opens stk chk st) (hk : d ∉ chk) (hd : d < st.nd) (hf : Pkg05DerivedEffects03.Frozen st d)
      (hv : (st.ders d).val = some v)
      (hc : Pkg05DerivedEffects03.Changed (Pkg05DerivedEffects03.updD c n stk (d :: chk)) (st.ders d).deps st st') :
      Case dev (occ (¬ (st.muted d = true ∧ c.conn st' d = true)) "derived_inert")
        ((touch c n stk chk false read d st).filterMap (inertOf d))
  /-- derived.inert, reactivity.derived.inert: such a derived needs a new evaluation because a disconnection aborted the signal of its
      last run. -/
  | aborted {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (read : Bool) (stk chk : List Nat)
      {st : Pkg05DerivedEffects03.St V X} {d : Nat} (hd : d < st.nd) (hf : Pkg05DerivedEffects03.Frozen st d)
      (hm : st.muted d = false) : Case dev ["derived_inert"] ((touch c n stk chk true read d st).filterMap (inertOf d))
  /-- A derived, whatever its owner is, when no dependency has changed. -/
  | unchanged {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (read : Bool) {stk chk : List Nat}
      {st st' : Pkg05DerivedEffects03.St V X} {d : Nat} {v : Except X V} (hi : Pkg05DerivedEffects03.Inv st)
      (ho : Pkg05DerivedEffects03.Opens stk chk st) (hk : d ∉ chk) (hd : d < st.nd) (hv : (st.ders d).val = some v)
      (hc : Pkg05DerivedEffects03.Passes (Pkg05DerivedEffects03.updD c n stk (d :: chk)) (st.ders d).deps st st') :
      Case dev [] ((touch c n stk chk false read d st).filterMap (inertOf d))
  /-- async.warn.reactivity-loss. -/
  | await {V : Type} {dev : Bool} {p : SvelteAsync.Full.Pkg08Async04.EP V} {e : SvelteAsync.Full.Pkg08Async04.E V}
      (h : SvelteAsync.Full.Pkg08Async04.Runs dev p e) :
      Case dev (occ (SvelteAsync.Full.Pkg08Async04.At SvelteAsync.Full.Pkg08Async04.IsLoss e.tr) "await_reactivity_loss")
        (List.replicate e.warns "await_reactivity_loss")
  /-- async.warn.waterfall, for the async derived `j`: a timer task runs after the inputs `l`. -/
  | waterfall {V : Type} [DecidableEq V] [Inhabited V] (c : SvelteAsync.Full.Pkg08Async04.Cmp V) (der : Nat → Bool)
      (l : List (SvelteAsync.Full.Pkg08Async04.WOp V)) (j : Nat) :
      Case c.dev (occ (∃ l2 w l1, l = l2 ++ w :: l1 ∧ SvelteAsync.Full.Pkg08Async04.Gets c der l1 w j ∧
          ¬ SvelteAsync.Full.Pkg08Async04.ReadBy c der l1 w j ∧
          ∀ l3 w' l4, l2 = l3 ++ w' :: l4 → ¬ SvelteAsync.Full.Pkg08Async04.ReadBy c der (l4 ++ w :: l1) w' j ∧ w' ≠ .timer)
          "await_waterfall")
        ((((SvelteAsync.Full.Pkg08Async04.wrun c der (.timer :: l)).warned.take
          ((SvelteAsync.Full.Pkg08Async04.wrun c der (.timer :: l)).warned.length -
            (SvelteAsync.Full.Pkg08Async04.wrun c der l).warned.length)).filter (· == j)).map fun _ => "await_waterfall")
  /-- event.handler.dev-warning, for a handler expression whose value is not a function. -/
  | handler {P : SvelteRender.Pkg12Events04.Pr} {s : SvelteRender.Pkg12Events04.St} {x y : Nat} {name : String}
      {e : SvelteRender.Pkg12Events04.Ex} {h : SvelteRender.Pkg12Events04.HFn} {s0 : SvelteRender.Pkg12Events04.St}
      {q r0 r : SvelteRender.Pkg12Events04.R} (hh : SvelteRender.Pkg12Events04.Handled P s x y name e h s0 q r0 r)
      (hf : ∀ f, q.2 ≠ .ok (.fn f)) :
      Case P.dev (occ (SvelteRender.Pkg12Events04.BadHandler e q.2) "event_handler_invalid")
        ((r0.1.log.drop q.1.log.length).filterMap handlerCode)
  /-- bind.select.multiple-invalid. -/
  | select {V : Type} (dev : Bool) (S : SvelteRender.Pkg11Bindings06.SelOps V) (m : Bool) (v : V) (mt : Bool)
      (os : List (SvelteRender.Pkg11Bindings06.Opt V)) :
      Case dev (occ (SvelteRender.Pkg11Bindings06.Invalid S m v) "select_multiple_invalid_value")
        (when (SvelteRender.Pkg11Bindings06.selectOptions S m v mt os).2 "select_multiple_invalid_value")
  /-- lib.transition.slide.warning, lib.transition.slide.warning-once. -/
  | slide (J : SvelteRender.Pkg21StdlibMotion03.Js) (dev : Bool) (r : SvelteRender.Pkg21StdlibMotion04.Rt)
      (e : SvelteRender.Pkg21StdlibMotion04.Ev) : Case dev (occ (SlideCase r e) "transition_slide_display") (slideNew J dev r e)
  /-- component.unmount.not-mounted. -/
  | unmount (dev : Bool) (l : List RootOp) (x : Nat) : Case dev (occ (¬ Mounted x l) "lifecycle_double_unmount") (unmountNew dev l x)
  /-- svelte-boundary.reset-noop. -/
  | reset (dev : Bool) (b : SvelteRender.Comp.BRec) (hb : b.called = []) (l : List Nat) (n : Nat) :
      Case dev (occ (b.destroyed = false ∧ n ∈ l) "svelte_boundary_reset_noop") (resetNew b l n)
  /-- snippet.raw.single-element. -/
  | raw (dev : Bool) (html : SvelteSSR.Str) : Case dev (occ (¬ SingleElement html) "invalid_raw_snippet_render") (rawInsert dev html).2
  /-- svelte-element.void-content-warning. -/
  | void {T : Type} (dev : Bool) (tag : SvelteSSR.Str) (content : List T) :
      Case dev (occ (tag ∈ SvelteSSR.voidNames ∧ content ≠ []) "dynamic_void_element_content") (voidCheck dev tag content)
  /-- attr.runtime.hydration-src-warning: one attribute of a claimed element, in any hydration. -/
  | srcAttr (same : Same) (dev : Bool) (tag : SvelteSSR.Str) (sp : Bool) (st : SvelteSSR.Pkg18SsrHydration05.ElSt)
      (a : SvelteSSR.Str × SvelteSSR.Pkg18SsrHydration05.Val) (hp : plainUrl same tag st a = true) :
      Case dev (occ (UrlDiffers same tag st a = true) "hydration_attribute_changed") (attrNew dev tag sp st a)
  /-- html-tag.hydrate.warning: one `{@html}` tag that claims the content that the server rendered for the value `v`, in any
      hydration. -/
  | htmlTag (ρ : SvelteSSR.Pkg18SsrHydration05.Env) (dev : Bool) (u : Option SvelteSSR.Str) (e : SvelteSSR.Pkg18SsrHydration05.Ex)
      {ns rest : List SvelteSSR.Pkg18SsrHydration05.DN} {c v : SvelteSSR.Str} (s : SvelteSSR.Pkg18SsrHydration05.S)
      (hc : SvelteSSR.Pkg18SsrHydration05.claimHtml ns = some (c, if dev then some v else none, rest))
      (hi : (!(((e.res u).eval ρ).text).isEmpty || v.isEmpty) = true) :
      Case dev (occ (v ≠ ((e.res u).eval ρ).text ∧ ((e.res u).eval ρ).text ≠ []) "hydration_html_changed") (htmlNew ρ dev u e ns s)
  /-- The two clauses for a whole hydration that succeeds: one occurrence for each attribute and tag of `diffs`. -/
  | hydrate (same : Same) (σ ρ : SvelteSSR.Pkg18SsrHydration05.Env) (dev : Bool) (pre : SvelteSSR.Str) (r : SvelteSSR.Pkg18SsrHydration05.Root)
      (s0 s : SvelteSSR.Pkg18SsrHydration05.S) (D : List SvelteSSR.Pkg18SsrHydration05.DN)
      (hw : SvelteSSR.Pkg18SsrHydration05.wfL r.body = true)
      (hD : SvelteSSR.Pkg18SsrHydration05.Holds dev (SvelteSSR.Pkg18SsrHydration05.render σ pre r s0).2 D)
      (x : SvelteSSR.Pkg18SsrHydration05.App) (hx : SvelteSSR.Pkg18SsrHydration05.hydrate ρ dev r D s = some x)
      (he : ordinary same ρ (SvelteSSR.Pkg18SsrHydration05.render σ pre r s0).2 x.root = true) :
      Case dev (diffs same ρ (SvelteSSR.Pkg18SsrHydration05.render σ pre r s0).2 x.root) ((x.s.warns.drop s.warns.length).map hydCode)
  /-- hydrate.mismatch.warning; the warnings `hydration_html_changed` of the same call are left out here (they are those of `htmlTag`). -/
  | mismatch (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List SvelteSSR.Pkg18SsrHydration04.Tm)
      (st : SvelteSSR.Pkg18SsrHydration04.St) (hg : SvelteSSR.Pkg18SsrHydration04.Good st) (hp : p < st.len) :
      Case dev (occ (Mismatches dev intro p a st) "hydration_mismatch")
        (((SvelteSSR.Pkg18SsrHydration04.hydrate dev intro rec p a b st).1.warns.drop st.warns.length).filter
          fun c => c != "hydration_html_changed")
  /-- api.hydratable.client.missing-prod, whatever the function does. In development mode the call throws. -/
  | hydratable {S : Type} (dev hydrating : Bool) (transferred : List (String × S)) (key : String) :
      Case dev (occ (hydrating = true ∧ transferred.lookup key = none) "hydratable_missing_but_expected")
        (hydratableWarns dev hydrating transferred key)
  /-- api.hydratable.server.unresolved. -/
  | render {W V S X : Type} [DecidableEq S] (Z : SvelteSSR.Pkg18SsrHydration03.TSer V S) (dev : Bool)
      (prog : List (SvelteSSR.Pkg18SsrHydration03.Stm W V X)) (w : W) (s : SvelteSSR.Pkg18SsrHydration03.St W V S X)
      (h : SvelteSSR.Pkg18SsrHydration03.Reach Z dev (SvelteSSR.Pkg18SsrHydration03.init prog w) s) (r : Nat)
      (x : SvelteSSR.Pkg18SsrHydration03.Render V S X) (hx : s.renders[r]? = some x)
      (y : SvelteSSR.Pkg18SsrHydration03.Result V S X) (hy : x.result = some y) (hok : y.err = none) :
      Case dev (((SvelteSSR.Pkg18SsrHydration03.promsOf Z y.contentTable).filter (·.pendingAt y.contentAt)).map fun _ =>
        "unresolved_hydratable") y.warnings
  /-- legacy.api.run-recursive. -/
  | legacyRun {S V : Type} [DecidableEq S] [DecidableEq V] (dev : Bool) (effs : List (SvelteLegacy.LegacyFull.Eff S))
      (body : Nat → (S → Option V) → List (S × V)) (ph : SvelteLegacy.LegacyFull.Phase) (i : Nat)
      (st : SvelteLegacy.LegacyFull.LState S V) :
      Case dev (occ (∃ s ∈ SvelteLegacy.LegacyFull.effSigs st.env (body i st.env), s ∈ st.deps i) "legacy_recursive_reactive_block")
        (when (SvelteLegacy.LegacyFull.R1920B.runRun effs body ph i st).2 "legacy_recursive_reactive_block")

/-- **Exactly the required warnings**: what an operation emits is the list of the occurrences, in order, without the codes
    that are not reported in the mode. -/
theorem exact {dev : Bool} {o t : List String} (h : Case dev o t) : t = o.filter (warnsIn dev) := by
  cases h with
  | console E client bound c args hc eq σ h =>
    exact of_when ⟨by decide +kernel, by decide +kernel⟩ (console_new E client bound c args hc eq σ h)
  | equality E R client neg a b eq σ h =>
    have := of_when ⟨by decide +kernel, by decide +kernel⟩ (operator_new E R client neg a b eq σ h).1
    simpa only [Bool.and_eq_true, bne_iff_ne] using this
  | search E hE client mounted o item m fi e1 e2 =>
    exact of_when ⟨by decide +kernel, by decide +kernel⟩ (search_any E hE client mounted o item m fi e1 e2)
  | snapshot E hE fuel v eq σ h =>
    have := of_when ⟨by decide +kernel, by decide +kernel⟩ (snapshot_new E hE fuel v eq σ h)
    simpa only [bne_iff_ne] using this
  | mutation E hE hA hu hs hroot hprod hok hn hf =>
    have := mutation_new E hE hA hu hs hroot hprod hok hn hf
    exact of_dev ⟨by decide +kernel, by decide +kernel⟩ this.1 this.2
  | binding E hA ignored hr =>
    have := binding_new E hA ignored hr
    exact of_dev ⟨by decide +kernel, by decide +kernel⟩ this.1 this.2
  | assign E hE J client used o k hr op h1e h2e =>
    exact of_when ⟨by decide +kernel, by decide +kernel⟩ (assign_new E hE J client used o k hr op h1e h2e).1
  | check E s client eq k rs => exact of_when ⟨by decide +kernel, by decide +kernel⟩ (site_check E s client eq k rs)
  | aborted dev c n read stk chk hd hf hm =>
    have hb : ∀ dev, warnsIn dev "derived_inert" = true := by intro dev; cases dev <;> decide +kernel
    rw [touch_aborted c n stk chk read hd hf hm]
    simp [inertOf, hb]
  | derived dev c n read hi ho hk hd hf hv hc =>
    rename_i st st' d v
    rw [touch_eq c n _ _ read hd]
    refine of_both ⟨by decide +kernel, by decide +kernel⟩ dev (fun h => ?_) (fun h => ?_)
    · have hm : st.muted d = false ∨ c.conn st' d = false := by
        cases h1 : st.muted d <;> cases h2 : c.conn st' d <;> simp_all
      obtain ⟨⟨L, e, _, h2⟩, _⟩ := Pkg05DerivedEffects03.inert_warns_once c n hi ho hk hf hv hc hm
      rw [e, List.append_assoc, List.drop_left, List.filterMap_append, inertOf_none h2]
      simp [inertOf]
    · have h := Classical.not_not.mp h
      obtain ⟨_, L, e, _, h2⟩ := Pkg05DerivedEffects03.inert_silent c n hi ho hk hf hv hc h.1 h.2
      rw [e, List.drop_left, inertOf_none h2]
  | unchanged dev c n read hi ho hk hd hv hc =>
    rw [touch_eq c n _ _ read hd]
    obtain ⟨_, _, L, e, _, h2⟩ := Pkg05DerivedEffects03.read_unchanged c n hi ho hk hd hv hc
    rw [e, List.drop_left, inertOf_none h2]; rfl
  | @await V dev p e h =>
    obtain ⟨h1, h2⟩ := SvelteAsync.Full.Pkg08Async04.reactivity_loss h
    refine of_dev ⟨by decide +kernel, by decide +kernel⟩ (fun h => by rw [h2.mpr h]; rfl) (fun h => ?_)
    have : e.warns = 0 := by have := mt h2.mp h; omega
    rw [this]; rfl
  | waterfall c der l j =>
    obtain ⟨new, h1, h2, h3⟩ := SvelteAsync.Full.Pkg08Async04.waterfall c der l
    rw [h1, List.length_append, Nat.add_sub_cancel, List.take_left, nodup_filter h2]
    refine of_dev ⟨by decide +kernel, by decide +kernel⟩ (fun h => ?_) (fun h => ?_)
    · rw [ite_eq_left ((h3 j).mpr h)]; rfl
    · rw [ite_eq_right (mt (h3 j).mp h)]; rfl
  | handler hh hf =>
    obtain ⟨⟨w, l, e, h1, h2, h3, _⟩, _⟩ := SvelteRender.Pkg12Events04.handler_dev_warning hh
    rw [e, List.append_assoc, List.drop_left, List.filterMap_append, handler_none (h3 hf), List.append_nil]
    exact of_dev ⟨by decide +kernel, by decide +kernel⟩ (fun h => by rw [h1 h]; rfl) (fun h => by rw [h2 h]; rfl)
  | select dev S m v b os =>
    have := (SvelteRender.Pkg11Bindings06.selectOptions_warns S m v b os).1
    exact of_both ⟨by decide +kernel, by decide +kernel⟩ dev (fun h => by simp [when, this.mpr h])
      (fun h => by simp [when, mt this.mp h])
  | slide J dev r e => exact of_dev ⟨by decide +kernel, by decide +kernel⟩ (slide_new J dev r e).1 (slide_new J dev r e).2
  | unmount dev l x => exact of_dev ⟨by decide +kernel, by decide +kernel⟩ (unmount_new dev l x).1 (unmount_new dev l x).2
  | reset dev b hb l n =>
    rw [reset_new b hb l n]
    refine of_both ⟨by decide +kernel, by decide +kernel⟩ dev (fun h => by simp [when, h.1, h.2]) (fun h => ?_)
    cases hd : b.destroyed <;> simp_all [when]
  | raw dev html => exact of_dev ⟨by decide +kernel, by decide +kernel⟩ (raw_new dev html).1 (raw_new dev html).2
  | void dev tag content =>
    rw [void_new]
    refine of_dev ⟨by decide +kernel, by decide +kernel⟩ (fun h => ?_) (fun h => ?_)
    · obtain ⟨rfl, h1, h2⟩ := h; cases content <;> simp_all [when]
    · cases dev <;> cases content <;> simp_all [when]
  | srcAttr same dev tag sp st a hp => exact of_when ⟨by decide +kernel, by decide +kernel⟩ (attr_new same dev tag sp st a hp)
  | htmlTag ρ dev u e s hc hi =>
    have := of_when ⟨by decide +kernel, by decide +kernel⟩ (html_new ρ dev u e s hc hi)
    simpa only [decide_eq_true_eq] using this
  | hydrate same σ ρ dev pre r s0 s D hw hD x hx he =>
    obtain ⟨x', h1, h2⟩ := hydrate_new same σ ρ dev pre r s0 s D hw hD
    rw [hx] at h1; cases h1
    rw [h2 he, filter_dev (diffs_codes same ρ _ _)]
  | mismatch dev intro rec p a b st hg hp =>
    obtain ⟨w, hw, h1, h2⟩ := mismatch_new dev intro rec p a b st hg hp
    have hn : w.filter (fun c => c != "hydration_html_changed") = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; simp [(hw c hc).1]
    refine of_both ⟨by decide +kernel, by decide +kernel⟩ dev (fun h => ?_) (fun h => ?_)
    · rw [h1 h, List.filter_append, hn]; decide
    · rw [h2 h, hn]
  | hydratable dev hydrating transferred key =>
    by_cases h : hydrating = true ∧ transferred.lookup key = none
    · rw [occ_true h]
      unfold hydratableWarns
      cases dev <;> simp only [h.1, h.2, ite_true] <;> decide +kernel
    · rw [occ_false h]
      unfold hydratableWarns
      cases hydrating
      · rfl
      · cases hl : transferred.lookup key with
        | none => exact absurd ⟨rfl, hl⟩ h
        | some z => rfl
  | render Z dev prog w s h r x hx y hy hok =>
    rw [SvelteSSR.Pkg18SsrHydration03.unresolved_warnings Z dev prog w s h r x hx y hy hok]
    have hb : ∀ dev, warnsIn dev "unresolved_hydratable" = true := by intro dev; cases dev <;> decide +kernel
    rw [List.map_const']
    exact (List.filter_eq_self.mpr fun c hc => by rw [List.eq_of_mem_replicate hc]; exact hb dev).symm
  | legacyRun dev effs body ph i st =>
    have := SvelteLegacy.LegacyFull.R1920B.runRun_warns_iff effs body ph i st
    refine of_both ⟨by decide +kernel, by decide +kernel⟩ dev (fun h => by simp [when, this.mpr h]) (fun h => ?_)
    simp only [when, Bool.eq_false_iff.mpr (mt this.mp h), Bool.false_eq_true, ite_false]

end cases

/-- Any number of operations, one after the other, with their occurrences. -/
inductive Program (dev : Bool) : List String → List String → Prop
  | nil : Program dev [] []
  | step {o t o' t' : List String} (h : Program dev o t) (c : Case dev o' t') : Program dev (o ++ o') (t ++ t')

theorem program_exact {dev : Bool} {o t : List String} (h : Program dev o t) : t = o.filter (warnsIn dev) := by
  induction h with
  | nil => rfl
  | step _ c ih => rw [List.filter_append, ← ih, ← exact c]

/-- **conformance.runtime.warning-code**, on the operations of `Case`: each warning that the document requires is emitted with
    its code as often as its condition occurs. -/
theorem warning_code {dev : Bool} {o t : List String} (h : Program dev o t) {c : String} (hc : warnsIn dev c = true) :
    t.count c = o.count c := by
  rw [program_exact h, List.count_filter hc]

/-- **conformance.runtime.no-other-warnings**, on the operations of `Case`: a warning is emitted only for an occurrence of the
    condition of its code, in a mode in which it is reported, and never more often. -/
theorem no_other_warnings {dev : Bool} {o t : List String} (h : Program dev o t) (c : String) :
    t.count c ≤ o.count c ∧ (c ∈ t → c ∈ o ∧ warnsIn dev c = true) := by
  rw [program_exact h]
  exact ⟨List.filter_sublist.count_le c, fun hc => List.mem_filter.mp hc⟩

/-- **conformance.profile.dev-diagnostics**, on the operations of `Case`: in development mode every development-only warning is
    emitted, once for each occurrence of its condition. -/
theorem dev_diagnostics {o t : List String} (h : Program true o t) : ∀ c ∈ devOnly, t.count c = o.count c :=
  fun c hc => warning_code h (devOnly_dev c hc)

end SvelteStatic.Pkg00Front09
