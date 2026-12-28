/-
  Annex D.5 (SvelteStatic), work package 00-front-17: no other warnings (conformance.runtime.no-other-warnings).

  `Op dev occ t`: the run of one operation, compiled in the mode `dev`, in which the conditions of the clauses hold as `occ` lists
  them, emitted the warnings `t`. It has every operation of `Pkg00Front09.Case`, and the runs that `Case` leaves out: those that
  throw, those of nodes with `svelte-ignore` comments, hydration with URLs that resolve to one URL, handlers whose value is a function,
  deriveds that are read for the first time, whose owner is live or whose dependencies throw, renders that fail, debug tags, the
  copies that `$inspect` makes, reads in a teardown function, and hydration without the head content.
  `op_exact`: `t` is `occ`, without the codes that the mode excludes; `no_other_warnings`: so in any sequence of operations a
  warning is emitted only for an occurrence of the condition of its code, in a mode in which the document requires it.

  Left out because the document does not say whether there is a warning (Annex E): a mutation through a prop that the component has
  assigned (`NotAssigned`), an `{@html}` tag whose value is empty on the client only, and a call of `reset` before.
-/
import SvelteStatic.Pkg00Front17WarnMore

namespace SvelteStatic.Pkg00Front17Warn

open SvelteStatic.Pkg00Front09 SvelteStatic.Pkg00Front17WarnState

/-! ## Hydration with comments and URLs -/

section hydration
open SvelteSSR.Pkg02Markup15
open SvelteStatic.Pkg02Markup05 (Ignoring)

variable {V : Type}

/-- The occurrences for a hydrated node to which, or to a node around it, the comments `cs` apply: one for each kept attribute whose
    server value is not the client value or another spelling of the same URL (attr.runtime.hydration-src-warning), one for an
    `{@html}` tag with another value (html-tag.hydrate.warning), unless a comment ignores the code (markup.ignore.runtime). -/
noncomputable def recordOcc (S : MCtx V) (runes : Bool) (cs : List String) : Adopted → List String
  | .el _ _ _ st srcs _ => srcs.flatMap fun q =>
      occ (Differs S q.1 ((st.attr q.1).getD "") q.2 ∧ ¬ ∃ d ∈ cs, Ignoring runes d attributeChanged) "hydration_attribute_changed"
  | .html _ _ a b => occ (a ≠ b ∧ ¬ ∃ d ∈ cs, Ignoring runes d htmlChanged) "hydration_html_changed"

/-- What the hydration of the node emits. -/
def recordNew (S : MCtx V) (dev : Bool) (a : Adopted) : List String := (SvelteSSR.Pkg02Markup15.warnings S dev [a]).map Warn.code

theorem srcs_exact {S : MCtx V} {runes : Bool} {cs : List String} (dev : Bool) (hc : ¬ ∃ d ∈ cs, Ignoring runes d attributeChanged)
    (st : Form) (pos : Nat) (srcs : List (String × String)) :
    (if dev then ((srcs.filter fun p => changed S p.1 ((st.attr p.1).getD "") p.2).map fun _ => (⟨attributeChanged, pos⟩ : Warn)).map Warn.code
        else []) =
      srcs.flatMap fun q => (occ (Differs S q.1 ((st.attr q.1).getD "") q.2 ∧ ¬ ∃ d ∈ cs, Ignoring runes d attributeChanged)
        "hydration_attribute_changed").filter (warnsIn dev) := by
  have d1 : DevOnly "hydration_attribute_changed" := ⟨by decide +kernel, by decide +kernel⟩
  induction srcs with
  | nil => cases dev <;> rfl
  | cons q l ih =>
    rw [List.flatMap_cons, ← ih]
    cases hq : changed S q.1 ((st.attr q.1).getD "") q.2 with
    | true =>
      rw [occ_true ⟨changed_iff.mp hq, hc⟩, List.filter_cons_of_pos (p := fun p : String × String => changed S p.1 ((st.attr p.1).getD "") p.2) hq]
      cases dev
      · simp [d1.2]
      · simp [d1.1, attributeChanged]
    | false =>
      rw [occ_false (fun h => by rw [changed_iff.mpr h.1] at hq; cases hq), List.filter_cons_of_neg (p := fun p : String × String => changed S p.1 ((st.attr p.1).getD "") p.2) (by rw [hq]; decide)]
      cases dev <;> simp

theorem record_exact {S : MCtx V} {runes : Bool} {sc : SvelteRender.Scope V} {cs : List String} {n : Nd} {X : List DT} {a : Adopted}
    (dev : Bool) (h : Records S runes sc cs n X a) : recordNew S dev a = (recordOcc S runes cs a).filter (warnsIn dev) := by
  have d2 : DevOnly "hydration_html_changed" := ⟨by decide +kernel, by decide +kernel⟩
  have hnew : recordNew S dev a = if dev then (warn1 S a).map Warn.code else [] := by
    unfold recordNew SvelteSSR.Pkg02Markup15.warnings; cases dev <;> simp
  rw [hnew]
  cases h with
  | @html _ _ _ D _ s _ _ =>
    refine of_dev d2 (fun ⟨hd, h1, h2⟩ => ?_) (fun hn => ?_)
    · have : ¬ ((codesL runes cs).contains htmlChanged = true) := by rw [List.contains_iff_mem, codesL_iff html_code]; exact h2
      rw [ite_eq_left hd, warn1, ite_eq_right (by simp only [Bool.or_eq_true, beq_iff_eq]; exact fun h => h.elim (fun h => this h) (fun h => h1 h))]; rfl
    · cases dev with
      | false => rfl
      | true =>
        have : (codesL runes cs).contains htmlChanged = true ∨ (rawOf D).1 = s := by
          rw [List.contains_iff_mem, codesL_iff html_code]
          exact Classical.byContradiction fun h => hn ⟨rfl, fun h' => h (.inr h'), fun h' => h (.inl h')⟩
        rw [ite_eq_left rfl, warn1, ite_eq_left (by simpa only [Bool.or_eq_true, beq_iff_eq] using this)]; rfl
  | @el _ _ _ _ _ _ _ _ st _ _ _ srcs _ _ _ =>
    unfold recordOcc
    simp only [List.filter_flatMap]
    by_cases hc : ∃ d ∈ cs, Ignoring runes d attributeChanged
    · have hf : (codesL runes cs).contains attributeChanged = true := by rw [List.contains_iff_mem, codesL_iff attribute_code]; exact hc
      have h0 : ∀ q : String × String, occ (Differs S q.1 ((st.attr q.1).getD "") q.2 ∧ ¬ ∃ d ∈ cs, Ignoring runes d attributeChanged)
          "hydration_attribute_changed" = [] := fun q => occ_false (fun h => h.2 hc) _
      simp only [h0, warn1, hf, ite_true]
      cases dev <;> simp
    · have hf : ¬ (codesL runes cs).contains attributeChanged = true := by rw [List.contains_iff_mem, codesL_iff attribute_code]; exact hc
      rw [warn1, ite_eq_right hf]
      exact srcs_exact dev hc _ _ _
end hydration

/-! ## Handlers whose value is a function -/

section handlers
open SvelteRender.Pkg12Events04

/-- Whether the handler function takes its value from the merged object or from the function of the attribute. -/
def Direct : HFn → Prop
  | .value _ | .current _ | .native _ => True
  | _ => False

/-- The value that the handler function calls, if it is not the evaluation of an expression. -/
def valueOf (l : Lis) (cur : Val) : Val := match l.h with
  | .value v => v
  | .current _ => cur
  | _ => .undef

theorem direct_silent {P : Pr} (rec : Task → St → R) (x : Nat) (l : Lis) (cur : Val) (s : St) (hd : Direct l.h)
    (hf : ∀ f, valueOf l cur ≠ .fn f) : ((runH P rec x l cur s).1.log.drop s.log.length).filterMap handlerCode = [] := by
  have hv : ∀ v : Val, (∀ f, v ≠ .fn f) → ((callVal rec x v s).1.log.drop s.log.length).filterMap handlerCode = [] := by
    intro v hv
    unfold callVal
    split
    · exact absurd rfl (hv _)
    · simp [St.obs, handlerCode]
    · simp
  unfold runH
  unfold valueOf at hf
  cases hl : l.h with
  | value v => rw [hl] at hf; exact hv v hf
  | current _ => rw [hl] at hf; exact hv cur hf
  | native lb => simp [St.obs, handlerCode]
  | reread e => rw [hl] at hd; exact hd.elim
  | memo m e => rw [hl] at hd; exact hd.elim
end handlers

/-! ## The operations -/

section ops
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap
open SvelteSSR.Pkg02Markup15 (flag flag_iff flag_true runtime_known watched)
open SvelteStatic.Pkg02Markup05 (Ignoring)

/-- One operation ran, compiled in the mode `dev`; `occ` are the occurrences of the conditions of the clauses in the run, by the codes
    that they require, and `t` is what the operation emitted. `cs` are the comments that apply to the node of the operation or to a
    node around it. -/
inductive Op : Bool → List String → List String → Prop
  /-- The operations of `Case`: every clause with a runtime warning. -/
  | base {dev : Bool} {o t : List String} (c : Case dev o t) : Op dev o t
  /-- state.dev.equality-array-methods: every call, also one that throws. -/
  | search {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvKeepW E) (client mounted : Bool) (o item : XJ P)
      (m : Search) (fi : Option Int) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Op E.dev (occ (SearchOcc E client mounted o item m fi eq σ h) "state_proxy_equality_mismatch")
        (newWarns (includesQ E client mounted o item m fi) eq σ h)
  /-- state.dev.assignment-value-stale: every assignment, also one that throws. -/
  | assign {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) (J : JS P) (client used : Bool) (o : XJ P)
      (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs) (op : AssignOp) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Op E.dev (occ (AssignOcc E J client used o k rhs op eq σ h) "assignment_value_stale")
        (newWarns (assignQ E J client used o k rhs op) eq σ h)
  /-- state.snapshot.warning, with comments. -/
  | snapshot {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvKeepW E) (runes : Bool) (cs : List String) (fuel : Nat) (v : XJ P)
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Op E.dev (occ (uncloned E fuel v eq σ h ≠ 0 ∧ ¬ ∃ d ∈ cs, Ignoring runes d "state_snapshot_uncloneable") "state_snapshot_uncloneable")
        (newWarns (snapshotAt E runes cs fuel v) eq σ h)
  /-- props.mutate.warning: a mutation that throws. -/
  | mutationThrew {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) {I : Inst P}
      (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
      (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v))
      {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P}
      (hx : ∃ x h1, ((Pkg06Props06.mutate E I m h).exec eq σ).1 = .err x h1) :
      Op I.dev [] (newWarns (Pkg06Props06.mutate E I m) eq σ h)
  /-- state.dev.ownership-rest, markup.ignore.runtime: a mutation of a member of a rest object, or one with a comment, in any state. -/
  | mutationQuiet {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) {I : Inst P}
      (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
      (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) (runes : Bool) (cs : List String)
      (hf : m.ignored = flag runes cs "ownership_invalid_mutation")
      (hq : (∀ d, m.root ≠ .prop d) ∨ ∃ d ∈ cs, Ignoring runes d "ownership_invalid_mutation")
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Op I.dev [] (newWarns (Pkg06Props06.mutate E I m) eq σ h)
  /-- props.mutate.warning: the parent component passes `undefined`. -/
  | mutationUndefined {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) {I : Inst P}
      (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
      (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) {d : Field P} (hroot : m.root = .prop d)
      {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 h3 : H P} {B : List (Prg.Act (SV P))}
      (hprod : (Pkg06Props06.mutate E (prod I) m h).exec eq σ = (.ok () h1, B, σ1))
      (hv : ((propGet I.args d.key h1).exec eq σ1).1 = .ok .undef h3) :
      Op I.dev [] (newWarns (Pkg06Props06.mutate E I m) eq σ h)
  /-- props.ownership.binding, with comments, and when the read of the prop throws. -/
  | binding {P : Type} [DecidableEq P] (E : StateExt.Env P) {I : Inst P} {d : Field P} (hA : KeepW (readLocal I.args d))
      (runes : Bool) (cs : List String) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Op I.dev (occ (BindWarns E eq (asDev I) d false h σ ∧ ¬ ∃ d ∈ cs, Ignoring runes d "ownership_invalid_binding") "ownership_invalid_binding")
        (newWarns (bindChild E I d (flag runes cs "ownership_invalid_binding")) eq σ h)
  /-- bind.dev.non-reactive, with comments. -/
  | check {P : Type} [DecidableEq P] (E : StateExt.Env P) (s : BindSite) (runes : Bool) (cs : List String) (client : Bool)
      (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) :
      Op E.dev (occ ((({ s with ignored := false } : BindSite).checked && client && rs.any fun r => !r.viaStore && !hasDeps E eq k r) = true ∧
          ¬ ∃ d ∈ cs, Ignoring runes d "binding_property_non_reactive") "binding_property_non_reactive")
        (checkSite E { s with ignored := flag runes cs "binding_property_non_reactive" } client eq k rs)
  /-- derived.inert: any read or check of a derived `m`, from any state, for a derived `d` whose owner is neither destroyed nor paused
      by then. -/
  | live {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (m : Nat)
      {d : Nat} {st : Pkg05DerivedEffects03.St V X} (hd : d < st.nd)
      (hl : (after c n stk chk aborted read m st).stopped (st.ders d).owner = false) :
      Op dev [] ((touch c n stk chk aborted read m st).filterMap (inertOf d))
  /-- derived.inert: the first evaluation. -/
  | first {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (read : Bool) {stk chk : List Nat} {d : Nat}
      {st : Pkg05DerivedEffects03.St V X} (hi : Pkg05DerivedEffects03.Inv st) (ho : Pkg05DerivedEffects03.Opens stk chk st)
      (hk : d ∉ chk) (hd : d < st.nd) (hv : (st.ders d).val = none) :
      Op dev [] ((touch c n stk chk false read d st).filterMap (inertOf d))
  /-- derived.inert: a dependency throws while the derived is brought up to date, or the dependencies of the derived are being checked. -/
  | threw {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (read : Bool) {stk chk : List Nat} {d : Nat}
      {st st' : Pkg05DerivedEffects03.St V X} {x : X} (hd : d < st.nd)
      (hc : d ∈ chk ∨ (st.ders d).val ≠ none ∧
        Pkg05DerivedEffects03.checkDeps (Pkg05DerivedEffects03.updD c n stk (d :: chk)) (st.ders d).deps st = (st', .abrupt x)) :
      Op dev [] ((touch c n stk chk false read d st).filterMap (inertOf d))
  /-- async.warn.waterfall: an async derived to whose declaration a comment applies; `at_ j` are the comments of async derived `j`. -/
  | waterfall {V : Type} [DecidableEq V] [Inhabited V] (c : SvelteAsync.Full.Pkg08Async04.Cmp V) (runes : Bool) (at_ : Nat → List String)
      (der : Nat → Bool) (l : List (SvelteAsync.Full.Pkg08Async04.WOp V)) {j : Nat} (hc : ∃ d ∈ at_ j, Ignoring runes d "await_waterfall") :
      Op c.dev [] (((SvelteAsync.Full.Pkg08Async04.wrun c (watched runes at_ der) l).warned.filter (· == j)).map fun _ => "await_waterfall")
  /-- event.handler.dev-warning: the value of the handler expression is a function. `r1` is the result of its call: the warnings
      after `r1.1.log` are those that the handler function adds itself. -/
  | handler {P : SvelteRender.Pkg12Events04.Pr} {s : SvelteRender.Pkg12Events04.St} {x y : Nat} {name : String}
      {e : SvelteRender.Pkg12Events04.Ex} {h : SvelteRender.Pkg12Events04.HFn} {s0 : SvelteRender.Pkg12Events04.St}
      {q r0 r r1 : SvelteRender.Pkg12Events04.R} (hh : SvelteRender.Pkg12Events04.Handled P s x y name e h s0 q r0 r)
      {f : Nat} (hf : q.2 = .ok (.fn f)) (hr : SvelteRender.Pkg12Events04.Runs P (.call f (.el y)) q.1 r1) :
      Op P.dev [] ((r0.1.log.drop r1.1.log.length).filterMap handlerCode)
  /-- event.handler.dev-warning: a handler whose value is not the one of a handler expression, but of a merged object. -/
  | direct {P : SvelteRender.Pkg12Events04.Pr} (rec : SvelteRender.Pkg12Events04.Task → SvelteRender.Pkg12Events04.St → SvelteRender.Pkg12Events04.R)
      (x : Nat) (l : SvelteRender.Pkg12Events04.Lis) (cur : SvelteRender.Pkg12Events04.Val) (s : SvelteRender.Pkg12Events04.St)
      (hd : Direct l.h) (hf : ∀ f, valueOf l cur ≠ .fn f) :
      Op P.dev [] (((SvelteRender.Pkg12Events04.runH P rec x l cur s).1.log.drop s.log.length).filterMap handlerCode)
  /-- attr.runtime.hydration-src-warning, html-tag.hydrate.warning, markup.ignore.runtime: one node `n` of a hydration, met at the
      cursor `X`; `recs` are the nodes that it adopts. -/
  | record {V : Type} (dev : Bool) (S : SvelteSSR.Pkg02Markup15.MCtx V) (M : SvelteSSR.Markers) (runes : Bool) (sc : SvelteRender.Scope V)
      {ns : List SvelteSSR.Pkg02Markup15.Nd} {D D' X : List SvelteSSR.Pkg02Markup15.DT} {recs : List SvelteSSR.Pkg02Markup15.Adopted}
      {cs : List String} {n : SvelteSSR.Pkg02Markup15.Nd} {a : SvelteSSR.Pkg02Markup15.Adopted}
      (hh : SvelteSSR.Pkg02Markup15.hydrate S M runes sc ns D = .ok (D', recs)) (ha : a ∈ recs)
      (hm : SvelteSSR.Pkg02Markup15.Meets S M runes sc [] [] ns D cs n X) (hr : SvelteSSR.Pkg02Markup15.Records S runes sc cs n X a)
      (he : ∀ p i s c, a = .html p i s c → c = "" → s = "") : Op dev (recordOcc S runes cs a) (recordNew S dev a)
  /-- api.hydratable.server.unresolved: a render that fails. -/
  | failed {W V S X : Type} [DecidableEq S] (Z : SvelteSSR.Pkg18SsrHydration03.TSer V S) (dev : Bool)
      (prog : List (SvelteSSR.Pkg18SsrHydration03.Stm W V X)) (w : W) (s : SvelteSSR.Pkg18SsrHydration03.St W V S X)
      (h : SvelteSSR.Pkg18SsrHydration03.Reach Z dev (SvelteSSR.Pkg18SsrHydration03.init prog w) s) (r : Nat)
      (x : SvelteSSR.Pkg18SsrHydration03.Render V S X) (hx : s.renders[r]? = some x)
      (y : SvelteSSR.Pkg18SsrHydration03.Result V S X) (hy : x.result = some y) (herr : y.err ≠ none) : Op dev [] y.warnings
  /-- debug.log.uncloneable: every run of a debug tag, also one that throws. -/
  | debug {P : Type} [DecidableEq P] {C : Pkg04State11.Ctx P} (hM : Pkg04State11.Mute C.E) (md : Pkg10TemplateTags14.Mode) (i : Nat)
      (t : Pkg10TemplateTags14.Tag P) (s : Pkg10TemplateTags14.S P) (ha : ∀ a ∈ t.args, Pkg04State06.Ev Pkg04State11.MuteAt a.read) :
      Op C.E.dev (debugOcc C md (Pkg10TemplateTags14.eqOf C.E.O md) t.args (StateExt.startRun .effect s.h) s.σ)
        ((Pkg10TemplateTags14.runTag C md i t s).2.h.warns.drop s.h.warns.length)
  /-- sec-evaluateinspect: the copies of the inspected values, whatever they are. -/
  | inspect {P : Type} [DecidableEq P] (dev : Bool) (C : Pkg06Props08.Ctx P) (hE : EnvKeepW C.E) (vals : List (XJ P))
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : Op dev [] (newWarns (Pkg06Props08.snapC C vals) eq σ h)
  /-- derived.inert.teardown: every read of a teardown function, whatever the owner of the derived is. -/
  | teardown {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n e : Nat) (p : Pkg05DerivedEffects03.Prog V X)
      {st : Pkg05DerivedEffects03.St V X} (hi : Pkg05DerivedEffects03.Inv st) (d : Nat) :
      Op dev [] (((Pkg05DerivedEffects03.runTd c n e p st).1.log.drop st.log.length).filterMap (inertOf d))
  /-- svelte-head.hydrate.missing: hydration when some or all of the head content is not in `document.head`. -/
  | head (dev : Bool) {E : SvelteSSR.Pkg16SpecialElements07.Env} {h : List Char}
      {body : List SvelteSSR.Pkg16SpecialElements07.Node} {P : SvelteSSR.Pkg16SpecialElements07.Doc} {n : Nat}
      {a F b : List SvelteSSR.Pkg16SpecialElements07.DN} {K : List SvelteSSR.Pkg16SpecialElements07.Chunk}
      (g : SvelteSSR.Pkg16SpecialElements07.Page false E h body P n a F b K) :
      Op dev [] (if (SvelteSSR.Pkg16SpecialElements07.hydrate E h body P n).warned then ["hydration_mismatch"] else [])

/-- **Exactly the required warnings**: what an operation emits is the list of the occurrences, in order, without the codes
    that are not reported in the mode. -/
theorem op_exact {dev : Bool} {o t : List String} (h : Op dev o t) : t = o.filter (warnsIn dev) := by
  cases h with
  | base c => exact exact c
  | search E hE client mounted o item m fi eq σ h =>
    have := (search_every hE client mounted o item m fi eq σ h).1
    exact of_dev ⟨by decide +kernel, by decide +kernel⟩ this.1 this.2
  | assign E hE J client used o k hr op eq σ h =>
    have := (assign_every hE J client used o k hr op eq σ h).1
    exact of_dev ⟨by decide +kernel, by decide +kernel⟩ this.1 this.2
  | snapshot E hE runes cs fuel v eq σ h =>
    have := of_when ⟨by decide +kernel, by decide +kernel⟩ (snapshot_commented hE runes cs fuel v eq σ h)
    rw [this]
    have hf := flag_iff (runes := runes) (cs := cs) (runtime_known "state_snapshot_uncloneable" (by decide))
    congr 1; congr 1; apply propext
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hf, bne_iff_ne]
    exact and_comm
  | mutationThrew E hE hA hu hs hx => exact (mutate_threw hE hA hu hs).run hx
  | mutationQuiet E hE hA hu hs runes cs hf hq eq σ h =>
    refine keep_new (mutate_quiet hE hA hu hs (hq.imp id fun hc => ?_)) eq σ h
    rw [hf, flag_true (by decide) hc]
  | mutationUndefined E hE hA hu hs hroot hprod hv => exact mutate_undefined hE hA hu hs hroot hprod hv
  | binding E hA runes cs eq σ h =>
    have := binding_commented (E := E) hA runes cs eq σ h
    exact of_dev ⟨by decide +kernel, by decide +kernel⟩ this.1 this.2
  | check E s runes cs client eq k rs =>
    rw [of_when ⟨by decide +kernel, by decide +kernel⟩ (site_commented E s runes cs client eq k rs)]
    have hf := flag_iff (runes := runes) (cs := cs) (runtime_known "binding_property_non_reactive" (by decide))
    congr 1; congr 1; apply propext
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hf]
  | live dev c n stk chk aborted read m hd hl => exact live_silent c n stk chk aborted read m hd hl
  | first dev c n read hi ho hk hd hv => exact first_silent c n read hi ho hk hd hv
  | threw dev c n read hd hc => exact threw_silent c n read hd hc
  | waterfall c runes at_ der l hc =>
    have h := SvelteSSR.Pkg02Markup15.waterfall_ignored c at_ der l hc
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro a ha he; rw [beq_iff_eq] at he; subst he; exact h ha
  | handler hh hf hr =>
    obtain ⟨r2, h1, rfl⟩ := hh.calls hf
    rw [h1.det hr]
    simp [SvelteRender.Pkg12Events04.restore]
  | direct rec x l cur s hd hf => exact direct_silent rec x l cur s hd hf
  | record dev S M runes sc hh ha hm hr he => exact record_exact dev hr
  | failed Z dev prog w s h r x hx y hy herr =>
    cases he : y.err with
    | none => exact absurd he herr
    | some e =>
      have h1 := (SvelteSSR.Pkg18SsrHydration03.isolation Z dev prog w s h r x hx).2.2 y hy
      have h2 := congrArg (·.warnings) h1
      simp only [SvelteSSR.Pkg18SsrHydration03.complete, he, Option.isSome_some, ite_true] at h2
      rw [h2]; rfl
  | debug hM md i t s ha => exact tag_exact hM md i t s ha
  | inspect dev C hE vals eq σ h => exact newWarns_keep (inspect_keeps C hE vals) eq σ h
  | teardown dev c n e p hi d =>
    obtain ⟨L, h, hw, _⟩ := Pkg05DerivedEffects03.td_no_warning c n e p hi
    rw [h, List.drop_left]
    exact inertOf_none (by simpa using hw d)
  | head dev g =>
    obtain ⟨_, _, h, _⟩ := SvelteSSR.Pkg16SpecialElements07.svelte_head_hydrate_missing g
    rw [h]; rfl
end ops

/-! ## Programs -/

/-- Any number of operations, one after the other, with their occurrences. -/
inductive Ops (dev : Bool) : List String → List String → Prop
  | nil : Ops dev [] []
  | step {o t o' t' : List String} (h : Ops dev o t) (c : Op dev o' t') : Ops dev (o ++ o') (t ++ t')

theorem Ops.one {dev : Bool} {o t : List String} (h : Op dev o t) : Ops dev o t := by simpa using Ops.nil.step h

theorem Ops.append {dev : Bool} {o t o' t' : List String} (h : Ops dev o t) (h' : Ops dev o' t') : Ops dev (o ++ o') (t ++ t') := by
  induction h' with
  | nil => simpa using h
  | step _ c ih => rw [← List.append_assoc, ← List.append_assoc]; exact .step ih c

theorem ops_exact {dev : Bool} {o t : List String} (h : Ops dev o t) : t = o.filter (warnsIn dev) := by
  induction h with
  | nil => rfl
  | step _ c ih => rw [List.filter_append, ← ih, ← op_exact c]

/-- The programs of `Pkg00Front09` are programs here. -/
theorem of_program {dev : Bool} {o t : List String} (h : Program dev o t) : Ops dev o t := by
  induction h with
  | nil => exact .nil
  | step _ c ih => exact .step ih (.base c)

/-- **conformance.runtime.no-other-warnings**: in every sequence of operations of the runtime, whether they complete or throw, with and
    without `svelte-ignore` comments, a warning with a code of this document is emitted only for an occurrence of the condition of its
    code, in a mode in which the document requires it there, and never more often than the condition occurs. In particular a
    sequence without an occurrence has no warning, and one in production mode has no development-only warning. -/
theorem no_other_warnings {dev : Bool} {o t : List String} (h : Ops dev o t) (c : String) :
    t.count c ≤ o.count c ∧ (c ∈ t → c ∈ o ∧ warnsIn dev c = true) ∧ (o = [] → t = []) ∧ (dev = false → c ∈ devOnly → c ∉ t) := by
  have e := ops_exact h
  refine ⟨by rw [e]; exact List.filter_sublist.count_le c, fun hc => by rw [e] at hc; exact List.mem_filter.mp hc,
    fun ho => by rw [e, ho]; rfl, ?_⟩
  rintro rfl hd hc
  rw [e] at hc
  have := (List.mem_filter.mp hc).2
  revert this
  have : ∀ c ∈ devOnly, warnsIn false c ≠ true := by decide +kernel
  exact this c hd

/-- **Every hydration** (conformance.runtime.no-other-warnings, attr.runtime.hydration-src-warning, html-tag.hydrate.warning,
    markup.ignore.runtime): the warnings of a hydration that ends are those of a program of `record` steps, one for each node that it
    adopts, so each of them is for a node whose condition occurs and to which no comment applies that ignores the code. -/
theorem hydration_ops {V : Type} {S : SvelteSSR.Pkg02Markup15.MCtx V} {M : SvelteSSR.Markers} {runes : Bool} {sc : SvelteRender.Scope V}
    {ns : List SvelteSSR.Pkg02Markup15.Nd} {D D' : List SvelteSSR.Pkg02Markup15.DT} {recs : List SvelteSSR.Pkg02Markup15.Adopted} (dev : Bool)
    (hh : SvelteSSR.Pkg02Markup15.hydrate S M runes sc ns D = .ok (D', recs))
    (he : ∀ a ∈ recs, ∀ p i s c, a = .html p i s c → c = "" → s = "") :
    ∃ css : List (List String), css.length = recs.length ∧
      Ops dev ((css.zip recs).flatMap fun x => recordOcc S runes x.1 x.2) ((SvelteSSR.Pkg02Markup15.warnings S dev recs).map SvelteSSR.Pkg02Markup15.Warn.code) := by
  obtain ⟨r, hr, hr'⟩ := SvelteSSR.Pkg02Markup15.hydrate_ok hh
  have key : ∀ l : List SvelteSSR.Pkg02Markup15.Adopted, (∀ a ∈ l, a ∈ recs) → ∃ css : List (List String), css.length = l.length ∧
      Ops dev ((css.zip l).flatMap fun x => recordOcc S runes x.1 x.2) ((SvelteSSR.Pkg02Markup15.warnings S dev l).map SvelteSSR.Pkg02Markup15.Warn.code) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, by unfold SvelteSSR.Pkg02Markup15.warnings; cases dev <;> exact .nil⟩
    | cons a l ih =>
      intro hl
      have ha := hl a List.mem_cons_self
      obtain ⟨css, h1, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨cs, n, X, hm, hrec⟩ := (SvelteSSR.Pkg02Markup15.adopted_iff hr).mp (by rw [hr']; exact ha)
      refine ⟨cs :: css, by simp [h1], ?_⟩
      have h3 := (Ops.one (.record dev S M runes sc hh ha hm hrec (he a ha))).append h2
      have : (SvelteSSR.Pkg02Markup15.warnings S dev (a :: l)).map SvelteSSR.Pkg02Markup15.Warn.code =
          recordNew S dev a ++ (SvelteSSR.Pkg02Markup15.warnings S dev l).map SvelteSSR.Pkg02Markup15.Warn.code := by
        unfold recordNew SvelteSSR.Pkg02Markup15.warnings; cases dev <;> simp
      rw [this]; exact h3
  exact key recs fun _ h => h

end SvelteStatic.Pkg00Front17Warn
