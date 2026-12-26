/-
  Annex D.5 (SvelteStatic), work package 00-front-09: every operation of the models that can emit a
  runtime warning, in any state (conformance.runtime.no-implementation-warnings,
  conformance.diag.runtime-warning, conformance.diag.runtime-warning.dev-only).

  `Run dev t`: the run of one operation, compiled in the mode `dev`, emitted the warnings `t`. A constructor
  only says that `t` is what the model of the operation computes; what is allowed is not mentioned. The
  only hypotheses are that the state is one that the model can reach, and that the functions of the user
  that an operation calls emit no warning themselves (their warnings belong to their own operations).
  `Trace dev t`: any number of such runs, one after the other.
-/
import SvelteStatic.Pkg00Front09Host
import SvelteStatic.Pkg00Front09Dom
import SvelteAsync.Pkg08Async04Waterfall
import SvelteReactivity.Pkg05DerivedEffects03Reqs
import SvelteSSR.Pkg18SsrHydration03Proofs
import SvelteRender.Pkg12Events04Reqs
import SvelteRender.Pkg11Bindings06Marks
import SvelteLegacy.R1920BRun

namespace SvelteStatic.Pkg00Front09

set_option linter.unusedSectionVars false

/-! ## The operations on state: what they can add in any state -/

section state
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

variable {P : Type} [DecidableEq P]

/-- On every path, from every memory, also when it throws, the operation adds only warnings `c`, and only in
    development mode. -/
def Adds {α : Type} (dev : Bool) (c : String) (m : M P α) : Prop :=
  ∀ h, (m h).All fun r => ∃ w, r.mem.warns = h.warns ++ w ∧ ∀ x ∈ w, x = c ∧ dev = true

variable {dev : Bool} {c : String}

theorem Adds.keep {α : Type} {m : M P α} (hm : KeepW m) : Adds dev c m := fun h =>
  Prg.All.imp (fun r hr => ⟨[], by simpa using hr, by simp⟩) _ (hm h)

theorem Adds.bind {α β : Type} {m : M P α} {f : α → M P β} (hm : Adds dev c m) (hf : ∀ a, Adds dev c (f a)) :
    Adds dev c (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.All.bind (Q := fun r => ∃ w, r.mem.warns = h.warns ++ w ∧ ∀ x ∈ w, x = c ∧ dev = true) ?_ _ (hm h)
  intro r hr
  cases r with
  | err e h' => exact hr
  | ok a h' =>
    obtain ⟨w, e, hw⟩ := hr
    refine Prg.All.imp (fun r' hr' => ?_) _ (hf a h')
    obtain ⟨w', e', hw'⟩ := hr'
    refine ⟨w ++ w', ?_, fun x hx => (List.mem_append.mp hx).elim (hw x) (hw' x)⟩
    rw [e', ← List.append_assoc]
    exact congrArg (· ++ w') e

theorem Adds.bind' {α β : Type} {m : M P α} {f : α → M P β} (hm : Adds dev c m) (hf : ∀ a, Adds dev c (f a)) :
    Adds dev c (m >>= f) := Adds.bind hm hf

theorem Adds.warn (hd : dev = true) : Adds dev c (warn c : M P Unit) := fun _ =>
  ⟨[c], rfl, fun x hx => ⟨by simpa using hx, hd⟩⟩

theorem Adds.ite {α : Type} {b : Bool} {m n : M P α} (hm : b = true → Adds dev c m) (hn : Adds dev c n) :
    Adds dev c (if b then m else n) := by
  cases b
  · simpa using hn
  · simpa using hm rfl

theorem Adds.new {α : Type} {m : M P α} (hm : Adds dev c m) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ∀ x ∈ newWarns m eq σ h, x = c ∧ dev = true := by
  obtain ⟨w, e, hw⟩ := Prg.All.exec eq σ _ (hm h)
  rw [newWarns_of e]; exact hw

variable (E : StateExt.Env P)

theorem adds_console (client : Bool) (bound : String → Bool) (cl : Callee) (args : List (XJ P)) {call : M P Unit}
    (hc : KeepW call) : Adds E.dev "console_log_state" (consoleCall E client bound cl args call) := by
  unfold consoleCall
  refine .bind (.ite (fun hb => .warn ?_) (.keep (.pure _))) (fun _ => .keep hc)
  cases hd : E.dev <;> simp [hd] at hb ⊢

theorem adds_equality (R : XJ P → XJ P → Bool) (client neg : Bool) (a b : XJ P) :
    Adds E.dev "state_proxy_equality_mismatch" (equalityExpr E R client neg a b) := by
  intro h
  unfold equalityExpr
  simp only
  split
  · rename_i hb
    exact ⟨[_], rfl, fun x hx => ⟨by simpa using hx, by cases hd : E.dev <;> simp [hd] at hb ⊢⟩⟩
  · exact ⟨[], by simp [Res.mem], by simp⟩

theorem kw_readAll (hE : EnvKeepW E) (o : XJ P) : ∀ js, KeepW (readAll E o js)
  | [] => .pure _
  | _ :: js => .bind (.vGet hE o _) fun _ => .bind (kw_readAll hE o js) fun _ => .pure _

theorem kw_searchA (hE : EnvKeepW E) (o item : XJ P) (m : Search) (fi : Option Int) : KeepW (searchA E o item m fi) := by
  unfold searchA aLen
  refine .bind (.bind (.vGet hE o _) fun _ => .pure _) fun _ => .bind (kw_readAll E hE o _) fun _ => ?_
  split <;> exact .pure _

/-- **The search methods in any state** (state.dev.equality-array-methods): `r` is the result of the method, whether it found the
    item, and the length; `xs` are the values at the scanned indices, read after it. One warning exactly in
    development mode on the client, after a mount, when nothing was found and one of these values stands for the item. -/
theorem search_any (hE : EnvKeepW E) (client mounted : Bool) (o item : XJ P) (m : Search) (fi : Option Int)
    {eq : Nat → SV P → SV P → Bool} {σ σ1 σ2 : Nat → SV P} {h h1 h2 : H P} {r : Int × Bool × Nat} {xs : List (XJ P)}
    {A B : List (Prg.Act (SV P))} (e1 : (searchA E o item m fi h).exec eq σ = (.ok r h1, A, σ1))
    (e2 : (readAll E o (scanned m r.2.2 fi) h1).exec eq σ1 = (.ok xs h2, B, σ2)) :
    newWarns (devSearch E client mounted o item m fi (searchA E o item m fi)) eq σ h =
      when (E.dev && (client && mounted && !r.2.1 && xs.any fun x => xjEq E.O (unwrap E h2 x) item)) "state_proxy_equality_mismatch" := by
  have w1 : h1.warns = h.warns := (kw_searchA E hE o item m fi).run (by rw [e1])
  have w2 : h2.warns = h1.warns := (kw_readAll E hE o _).run (by rw [e2])
  apply newWarns_of
  unfold devSearch
  rw [bind_ok e1]
  simp only
  cases hc : E.dev && client && mounted && !r.2.1 with
  | false =>
    have : (E.dev && (client && mounted && !r.2.1 && xs.any fun x => xjEq E.O (unwrap E h2 x) item)) = false := by
      cases hd : E.dev <;> cases client <;> cases mounted <;> cases hr : r.2.1 <;> simp_all
    rw [this]
    simp [when, M.bind, M.pure, Prg.exec, Res.mem, w1]
  | true =>
    have : (E.dev && (client && mounted && !r.2.1 && xs.any fun x => xjEq E.O (unwrap E h2 x) item)) =
        xs.any fun x => xjEq E.O (unwrap E h2 x) item := by
      cases hd : E.dev <;> cases client <;> cases mounted <;> cases hr : r.2.1 <;> simp_all
    rw [this]
    simp only [ite_true]
    have e3 : ((eqCheck E o item (scanned m r.2.2 fi) h1).exec eq σ1) =
        (.ok () { h2 with warns := h2.warns ++ when (xs.any fun x => xjEq E.O (unwrap E h2 x) item) "state_proxy_equality_mismatch" }, B, σ2) := by
      unfold eqCheck
      rw [bind_ok e2]
      cases hx : xs.any fun x => xjEq E.O (unwrap E h2 x) item <;> simp [when, warn, M.pure, Prg.exec] <;> (cases h2; rfl)
    rw [bind_ok e3]
    simp [M.pure, Prg.exec, Res.mem, w1, w2]

theorem adds_search (hE : EnvKeepW E) (client mounted : Bool) (o item : XJ P) (m : Search) (fi : Option Int) :
    Adds E.dev "state_proxy_equality_mismatch" (devSearch E client mounted o item m fi (searchA E o item m fi)) := by
  unfold devSearch
  refine .bind (.keep (kw_searchA E hE o item m fi)) fun r => .bind (.ite (fun hb => ?_) (.keep (.pure _))) fun _ => .keep (.pure _)
  have hd : E.dev = true := by cases hd : E.dev <;> simp [hd] at hb ⊢
  unfold eqCheck
  refine .bind (.keep (kw_readAll E hE o _)) fun xs h => ?_
  split
  · exact Adds.warn hd h
  · exact Adds.keep (.pure _) h

theorem adds_snapshot (hE : EnvKeepW E) (fuel : Nat) (v : XJ P) :
    Adds E.dev "state_snapshot_uncloneable" (snapshotExpr E fuel v) := by
  unfold snapshotExpr snapshot
  have hk : KeepW (clone E fuel v .undef ([], 0)) := kw_clone hE fuel v .undef ([], 0)
  refine Adds.bind' (Adds.keep hk) fun r => ?_
  obtain ⟨c, l, unc⟩ := r
  simp only
  split
  · rename_i hb; exact Adds.bind' (Adds.warn hb.1) fun _ => Adds.keep (KeepW.pure' (P := P) _)
  · exact Adds.keep (KeepW.pure' (P := P) _)

theorem adds_mutation (hE : EnvSilent E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
    (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) :
    Adds I.dev "ownership_invalid_mutation" (Pkg06Props06.mutate E I m) := by
  unfold Pkg06Props06.mutate
  refine .bind (.keep (keepW_plain hE.fns hE.prims hA hu)) fun _ => .bind (.keep ?_) fun _ => ?_
  · unfold notify
    split
    · rename_i d set hn
      exact .bind (keepW_readLocal hA d) fun v => hs d set v hn
    · exact .pure _
  · unfold Pkg06Props06.check
    split
    · exact .keep (.pure _)
    · refine .ite (fun hb => ?_) (.keep (.pure _))
      have hd : I.dev = true := by cases hd : I.dev <;> simp [hd] at hb ⊢
      exact .bind (.keep (hA _)) fun v => .bind (.keep (.follow hE.fns _ v)) fun b => .ite (fun _ => .warn hd) (.keep (.pure _))

theorem adds_binding {I : Inst P} {d : Field P} (hA : KeepW (readLocal I.args d)) (ignored : Bool) :
    Adds I.dev "ownership_invalid_binding" (bindChild E I d ignored) := by
  unfold bindChild
  refine .bind (.ite (fun hb => ?_) (.keep (.pure _))) fun _ => .keep (.pure _)
  have hd : I.dev = true := by cases hd : I.dev <;> simp [hd] at hb ⊢
  exact .bind (.keep hA) fun v => .ite (fun _ => .warn hd) (.keep (.pure _))

theorem adds_assign (hE : EnvSilent E) (J : JS P) (client used : Bool) (o : XJ P) (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs)
    (op : AssignOp) : Adds E.dev "assignment_value_stale" (assignUsed E J client used o k rhs op) := by
  unfold assignUsed
  refine .bind (.keep (kw_assignMember E hE J o k hr op)) fun a => .ite (fun hb => ?_) (.keep (.pure _))
  have hd : E.dev = true := by cases hd : E.dev <;> simp [hd] at hb ⊢
  exact .bind (.keep (kw_untrack (KeepW.getMember hE.fns o k))) fun cur =>
    .bind (.ite (fun _ => .warn hd) (.keep (.pure _))) fun _ => .keep (.pure _)

theorem adds_check (s : BindSite) (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) :
    ∀ x ∈ checkSite E s client eq k rs, x = "binding_property_non_reactive" ∧ E.dev = true := by
  rw [site_check]
  intro x hx
  unfold when at hx
  split at hx
  · rename_i hb
    exact ⟨by simpa using hx, by cases hd : E.dev <;> simp [hd] at hb ⊢⟩
  · cases hx

end state

/-! ## Hydration of any nodes -/

section hydration
open SvelteSSR SvelteSSR.Pkg18SsrHydration05

theorem foldl_quiet (hyd : Bool) (tag : Str) (sp : Bool) : ∀ (l : List (Str × Val)) (x : ElSt × List Pkg18SsrHydration05.Warn),
    (l.foldl (applyOne hyd false tag sp) x).2 = x.2
  | [], _ => rfl
  | a :: l, x => by rw [List.foldl_cons, foldl_quiet hyd tag sp l, applyOne_warn]; simp

theorem applyAll_quiet (hyd : Bool) (ρ : Pkg18SsrHydration05.Env) (tag : Str) (as : List Attr) (st : ElSt) :
    (applyAll hyd false ρ tag as st).2 = [] := by
  unfold applyAll
  split <;> exact foldl_quiet ..

theorem bindR_warns {α β : Type} {x : Res α} {f : α → S → Res β} {l : List Pkg18SsrHydration05.Warn}
    (hx : x.1.warns = l) (hf : ∀ a s, s.warns = l → (f a s).1.warns = l) : (bindR x f).1.warns = l := by
  obtain ⟨s, _ | a⟩ := x
  · exact hx
  · exact hf a s hx

theorem claimUid_warns (c : Cur) (s : S) : (claimUid c s).1.warns = s.warns := by
  unfold claimUid; split <;> rfl

mutual
/-- In production mode the instantiation of a node emits no warning, whatever the nodes of the document are. -/
theorem inst_quiet (ρ : Pkg18SsrHydration05.Env) (u : Option Str) : ∀ (t : Tm) (c : Cur) (s : S), (inst ρ false u t c s).1.warns = s.warns
  | .text ps, c, s => by unfold inst; simp only; split <;> rfl
  | .el tag as use kids, c, s => by
    unfold inst
    simp only
    split
    · exact bindR_warns (instL_quiet ρ u kids _ _) fun a s' h => h
    · refine bindR_warns ((instL_quiet ρ u kids _ _).trans ?_) fun a s' h => ?_
      · simp [applyAll_quiet]
      · split <;> exact h
    · rfl
  | .html e, c, s => by
    unfold inst
    simp only
    split
    · rfl
    · split
      · rfl
      · simp only; split <;> simp
  | .ifb n a b, c, s => by
    unfold inst
    simp only
    split
    · exact bindR_warns (by split <;> exact instL_quiet ..) fun a s' h => h
    · split
      · exact bindR_warns (by split <;> exact instL_quiet ..) fun a s' h => h
      · split
        · rfl
        · exact bindR_warns (by split <;> exact instL_quiet ..) fun a s' h => h
    · rfl
  | .comp name id effs body, c, s => by
    unfold inst
    simp only
    split
    · rfl
    · refine bindR_warns ((instL_quiet ρ _ body _ _).trans ?_) fun a s' h => h
      cases id
      · rfl
      · exact claimUid_warns ..

theorem instL_quiet (ρ : Pkg18SsrHydration05.Env) (u : Option Str) : ∀ (ts : List Tm) (c : Cur) (s : S), (instL ρ false u ts c s).1.warns = s.warns
  | [], c, s => by unfold instL; rfl
  | t :: ts, c, s => by
    unfold instL
    exact bindR_warns (inst_quiet ρ u t c s) fun a s1 h =>
      bindR_warns ((instL_quiet ρ u ts _ _).trans h) fun b s2 h => h
end

theorem hydrate_quiet {ρ : Pkg18SsrHydration05.Env} {r : Root} {D : List DN} {s : S} {x : App} (h : Pkg18SsrHydration05.hydrate ρ false r D s = some x) :
    x.s.warns = s.warns := by
  unfold Pkg18SsrHydration05.hydrate at h
  split at h
  · cases h
  · rename_i before rest _
    have hi := inst_quiet ρ none r.tm (some rest) s
    split at h
    · rename_i s' it after he
      rw [he] at hi
      cases h
      exact hi
    · cases h

end hydration

/-! ## The other operations -/

section waterfall
open SvelteAsync.Full.Pkg08Async04

theorem waterfall_quiet {V : Type} [DecidableEq V] [Inhabited V] {c : Cmp V} (hd : c.dev = false) (der : Nat → Bool) :
    ∀ l, (wrun c der l).warned = []
  | [] => rfl
  | w :: l => by
    by_cases hw : w = .timer
    · subst hw
      obtain ⟨new, h1, _, h2⟩ := waterfall c der l
      rw [h1, waterfall_quiet hd der l, List.append_nil]
      exact List.eq_nil_iff_forall_not_mem.mpr fun j hj => by have := ((h2 j).mp hj).1; rw [hd] at this; cases this
    · rw [waterfall_only_timer c der l w hw, waterfall_quiet hd der l]

end waterfall

/-- The code of an observation of the model of events, for the one that is a warning. -/
def handlerCode : SvelteRender.Pkg12Events04.Obs → Option String
  | .warn _ _ => some "event_handler_invalid"
  | _ => none

/-- The code of an event of the machine of deriveds, for the one that is a warning. -/
def inertCode {V X : Type} : SvelteReactivity.Pkg05DerivedEffects03.Ev V X → Option String
  | .warn _ => some "derived_inert"
  | _ => none

section derived
open SvelteReactivity.Pkg05DerivedEffects03

/-- UpdateDerived with the free call depth `n + 1`. `aborted`: a disconnection has aborted the signal of the last run of
    the derived, so its [[Status]] is dirty (reactivity.abort.disconnect, step 2.b of sec-removereaction); IsDirty is then true at its
    step 1, without a check of the dependencies, and ExecuteDerived follows. -/
def updA {V X : Type} (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted : Bool) (d : Nat) (st : St V X) : St V X × Option X :=
  if aborted then exec c (updD c n) stk chk d st else updD c (n + 1) stk chk d st

/-- What happens when a derived is read (`read`: Get), or when a flush checks an effect that depends on it (UpdateDerived): the events. -/
def touch {V X : Type} (c : Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (d : Nat) (st : St V X) : List (Ev V X) :=
  let u := updA c n stk chk aborted
  (if read then (getM c u (.der d) st).1 else (u d st).1).log.drop st.log.length

theorem getM_state {V X : Type} (c : Cfg V X) (upd : Nat → St V X → St V X × Option X) {d : Nat} {st : St V X} (hd : d < st.nd) :
    (getM c upd (.der d) st).1 = (upd d st).1 := by
  unfold getM
  simp only [hd, ite_true]
  split <;> rename_i h <;> rw [h]

theorem touch_eq {V X : Type} (c : Cfg V X) (n : Nat) (stk chk : List Nat) (read : Bool) {d : Nat} {st : St V X} (hd : d < st.nd) :
    touch c n stk chk false read d st = (getM c (updD c (n + 1) stk chk) (.der d) st).1.log.drop st.log.length := by
  have hu : updA c n stk chk false = updD c (n + 1) stk chk := rfl
  unfold touch
  rw [hu, getM_state c _ hd]
  cases read <;> simp [getM_state c _ hd]

/-- After an aborting disconnection, a derived whose owner is destroyed or paused warns, although no dependency has
    changed. (When it has been read since, and is connected or has no dependencies, it is clean: `muted`, or not `aborted`.) -/
theorem touch_aborted {V X : Type} (c : Cfg V X) (n : Nat) (stk chk : List Nat) (read : Bool) {d : Nat} {st : St V X} (hd : d < st.nd)
    (hf : Frozen st d) (hm : st.muted d = false) : touch c n stk chk true read d st = [.warn d] := by
  have hu : (updA c n stk chk true d st).1.log = st.log ++ [.warn d] := by
    unfold updA exec warnS
    simp [hf.1, hf.2, hm, St.emit]
  unfold touch
  simp only [getM_state c _ hd, hu, ite_self, List.drop_left]

end derived

theorem unresolved_all {W V S E : Type} [DecidableEq S] (Z : SvelteSSR.Pkg18SsrHydration03.TSer V S) (dev : Bool)
    (prog : List (SvelteSSR.Pkg18SsrHydration03.Stm W V E)) (w : W) (s : SvelteSSR.Pkg18SsrHydration03.St W V S E)
    (h : SvelteSSR.Pkg18SsrHydration03.Reach Z dev (SvelteSSR.Pkg18SsrHydration03.init prog w) s) (r : Nat)
    (x : SvelteSSR.Pkg18SsrHydration03.Render V S E) (hx : s.renders[r]? = some x)
    (y : SvelteSSR.Pkg18SsrHydration03.Result V S E) (hy : x.result = some y) :
    ∀ c ∈ y.warnings, c = "unresolved_hydratable" := by
  cases he : y.err with
  | none =>
    rw [SvelteSSR.Pkg18SsrHydration03.unresolved_warnings Z dev prog w s h r x hx y hy he]
    exact fun c hc => List.eq_of_mem_replicate hc
  | some e =>
    have h1 := (SvelteSSR.Pkg18SsrHydration03.isolation Z dev prog w s h r x hx).2.2 y hy
    have h2 := congrArg (·.warnings) h1
    simp only [SvelteSSR.Pkg18SsrHydration03.complete, he, Option.isSome_some, ite_true] at h2
    rw [h2]; intro c hc; cases hc

/-! ## The runs -/

section runs
open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

/-- One operation of the runtime, compiled in the mode `dev`, ran and emitted the warnings `t`: the operations of
    the models with a runtime warning, in any state. -/
inductive Run : Bool → List String → Prop
  /-- A call that may be a console call. -/
  | console {P : Type} [DecidableEq P] (E : StateExt.Env P) (client : Bool) (bound : String → Bool) (c : Callee)
      (args : List (XJ P)) {call : M P Unit} (hc : KeepW call) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Run E.dev (newWarns (consoleCall E client bound c args call) eq σ h)
  /-- `a == b`, `a != b`, `a === b` or `a !== b`. -/
  | equality {P : Type} [DecidableEq P] (E : StateExt.Env P) (R : XJ P → XJ P → Bool) (client neg : Bool) (a b : XJ P)
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : Run E.dev (newWarns (equalityExpr E R client neg a b) eq σ h)
  /-- `includes`, `indexOf` or `lastIndexOf`. -/
  | search {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvKeepW E) (client mounted : Bool) (o item : XJ P)
      (m : Search) (fi : Option Int) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Run E.dev (newWarns (devSearch E client mounted o item m fi (searchA E o item m fi)) eq σ h)
  /-- `$state.snapshot(v)`. -/
  | snapshot {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvKeepW E) (fuel : Nat) (v : XJ P)
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : Run E.dev (newWarns (snapshotExpr E fuel v) eq σ h)
  /-- A mutation through a prop. -/
  | mutation {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) (I : Inst P)
      (hA : ∀ k, KeepW (propGet I.args k)) (m : Mutation P) (hu : m.upd.KeepW)
      (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v))
      (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : Run I.dev (newWarns (Pkg06Props06.mutate E I m) eq σ h)
  /-- A prop passed on with `bind:`. -/
  | binding {P : Type} [DecidableEq P] (E : StateExt.Env P) (I : Inst P) (d : Field P) (hA : KeepW (readLocal I.args d))
      (ignored : Bool) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Run I.dev (newWarns (bindChild E I d ignored) eq σ h)
  /-- An assignment to a member expression. -/
  | assign {P : Type} [DecidableEq P] (E : StateExt.Env P) (hE : EnvSilent E) (J : JS P) (client used : Bool) (o : XJ P)
      (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs) (op : AssignOp) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
      Run E.dev (newWarns (assignUsed E J client used o k rhs op) eq σ h)
  /-- A `bind:` directive. -/
  | check {P : Type} [DecidableEq P] (E : StateExt.Env P) (s : BindSite) (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey)
      (rs : List (BindRun P)) : Run E.dev (checkSite E s client eq k rs)
  /-- A read of a derived, or a check of it by a flush. -/
  | derived {V X : Type} (dev : Bool) (c : Pkg05DerivedEffects03.Cfg V X) (n : Nat) (stk chk : List Nat) (aborted read : Bool) (d : Nat)
      (st : Pkg05DerivedEffects03.St V X) : Run dev ((touch c n stk chk aborted read d st).filterMap inertCode)
  /-- An evaluation of an async expression or an async derived. -/
  | await {V : Type} {dev : Bool} {p : SvelteAsync.Full.Pkg08Async04.EP V} {e : SvelteAsync.Full.Pkg08Async04.E V}
      (h : SvelteAsync.Full.Pkg08Async04.Runs dev p e) : Run dev (List.replicate e.warns "await_reactivity_loss")
  /-- A component with async deriveds, after any inputs. -/
  | waterfall {V : Type} [DecidableEq V] [Inhabited V] (c : SvelteAsync.Full.Pkg08Async04.Cmp V) (der : Nat → Bool)
      (l : List (SvelteAsync.Full.Pkg08Async04.WOp V)) :
      Run c.dev ((SvelteAsync.Full.Pkg08Async04.wrun c der l).warned.map fun _ => "await_waterfall")
  /-- A program with event attributes, in any state of any run. -/
  | events {P : SvelteRender.Pkg12Events04.Pr} {a s : SvelteRender.Pkg12Events04.St}
      (h : SvelteRender.Pkg12Events04.Reach P a) (ms : SvelteRender.Pkg12Events04.Moves P a s) :
      Run P.dev (s.log.filterMap handlerCode)
  /-- Assigning a value to the selection of a `select`. -/
  | select {V : Type} (dev : Bool) (S : SvelteRender.Pkg11Bindings06.SelOps V) (m : Bool) (v : V) (mt : Bool)
      (os : List (SvelteRender.Pkg11Bindings06.Opt V)) :
      Run dev (when (SvelteRender.Pkg11Bindings06.selectOptions S m v mt os).2 "select_multiple_invalid_value")
  /-- A step of a program with calls of transition functions. -/
  | slide (J : SvelteRender.Pkg21StdlibMotion03.Js) (dev : Bool) (r : SvelteRender.Pkg21StdlibMotion04.Rt)
      (e : SvelteRender.Pkg21StdlibMotion04.Ev) : Run dev (slideNew J dev r e)
  /-- `unmount(x)`. -/
  | unmount (dev : Bool) (l : List RootOp) (x : Nat) : Run dev (unmountNew dev l x)
  /-- A call of a reset function of a boundary. -/
  | reset (dev : Bool) (b : SvelteRender.Comp.BRec) (l : List Nat) (n : Nat) : Run dev (resetNew b l n)
  /-- The insertion of a raw snippet. -/
  | raw (dev : Bool) (html : SvelteSSR.Str) : Run dev (rawInsert dev html).2
  /-- The instantiation of a `svelte:element`. -/
  | void {T : Type} (dev : Bool) (tag : SvelteSSR.Str) (content : List T) : Run dev (voidCheck dev tag content)
  /-- `hydrate` over any nodes: attributes and `{@html}` tags. -/
  | hydrate (ρ : SvelteSSR.Pkg18SsrHydration05.Env) (dev : Bool) (r : SvelteSSR.Pkg18SsrHydration05.Root)
      (D : List SvelteSSR.Pkg18SsrHydration05.DN) (s : SvelteSSR.Pkg18SsrHydration05.S) (x : SvelteSSR.Pkg18SsrHydration05.App)
      (h : SvelteSSR.Pkg18SsrHydration05.hydrate ρ dev r D s = some x) :
      Run dev ((x.s.warns.drop s.warns.length).map hydCode)
  /-- The instantiation of any nodes of a component in a hydration, over any nodes of the document, also when it fails. -/
  | nodes (ρ : SvelteSSR.Pkg18SsrHydration05.Env) (dev : Bool) (u : Option SvelteSSR.Str) (ts : List SvelteSSR.Pkg18SsrHydration05.Tm)
      (c : SvelteSSR.Pkg18SsrHydration05.Cur) (s : SvelteSSR.Pkg18SsrHydration05.S) :
      Run dev (((SvelteSSR.Pkg18SsrHydration05.instL ρ dev u ts c s).1.warns.drop s.warns.length).map hydCode)
  /-- `hydrate` over any nodes, with mismatches and exceptions. -/
  | recover (dev : Bool) (intro rec : Option Bool) (p : Nat) (a b : List SvelteSSR.Pkg18SsrHydration04.Tm)
      (st : SvelteSSR.Pkg18SsrHydration04.St) (hg : SvelteSSR.Pkg18SsrHydration04.Good st) (hp : p < st.len) :
      Run dev ((SvelteSSR.Pkg18SsrHydration04.hydrate dev intro rec p a b st).1.warns.drop st.warns.length)
  /-- `hydratable(key, fn)` on the client. -/
  | hydratable {S : Type} (dev hydrating : Bool) (transferred : List (String × S)) (key : String) :
      Run dev (hydratableWarns dev hydrating transferred key)
  /-- An asynchronous render on the server that has a result, in any interleaving of any number of renders. -/
  | render {W V S X : Type} [DecidableEq S] (Z : SvelteSSR.Pkg18SsrHydration03.TSer V S) (dev : Bool)
      (prog : List (SvelteSSR.Pkg18SsrHydration03.Stm W V X)) (w : W) (s : SvelteSSR.Pkg18SsrHydration03.St W V S X)
      (h : SvelteSSR.Pkg18SsrHydration03.Reach Z dev (SvelteSSR.Pkg18SsrHydration03.init prog w) s) (r : Nat)
      (x : SvelteSSR.Pkg18SsrHydration03.Render V S X) (hx : s.renders[r]? = some x)
      (y : SvelteSSR.Pkg18SsrHydration03.Result V S X) (hy : x.result = some y) : Run dev y.warnings
  /-- A run of a `run` entry of the legacy module. -/
  | legacyRun {S V : Type} [DecidableEq S] [DecidableEq V] (dev : Bool) (effs : List (SvelteLegacy.LegacyFull.Eff S))
      (body : Nat → (S → Option V) → List (S × V)) (ph : SvelteLegacy.LegacyFull.Phase) (i : Nat)
      (st : SvelteLegacy.LegacyFull.LState S V) :
      Run dev (when (SvelteLegacy.LegacyFull.R1920B.runRun effs body ph i st).2 "legacy_recursive_reactive_block")

theorem mem_when {b : Bool} {c x : String} (h : x ∈ when b c) : x = c ∧ b = true := by
  unfold when at h
  split at h
  · rename_i hb; exact ⟨by simpa using h, hb⟩
  · cases h

/-- **Every warning of every run is one that the document defines and does not forbid in its mode.** -/
theorem run_allowed {dev : Bool} {t : List String} (h : Run dev t) : ∀ c ∈ t, warnsIn dev c = true := by
  have only : ∀ {c0 : String} {dev : Bool}, warnsIn true c0 = true → ∀ {x : String}, x = c0 ∧ dev = true → warnsIn dev x = true := by
    rintro c0 dev h0 x ⟨rfl, rfl⟩; exact h0
  have both : ∀ {c0 : String}, warnsIn true c0 = true → warnsIn false c0 = true → ∀ (dev : Bool) {x : String}, x = c0 → warnsIn dev x = true := by
    rintro c0 h1 h2 dev x rfl; cases dev <;> assumption
  cases h with
  | console E client bound c args hc eq σ h => exact fun x hx => only (by decide +kernel) ((adds_console E client bound c args hc).new eq σ h x hx)
  | equality E R client neg a b eq σ h => exact fun x hx => only (by decide +kernel) ((adds_equality E R client neg a b).new eq σ h x hx)
  | search E hE client mounted o item m fi eq σ h => exact fun x hx => only (by decide +kernel) ((adds_search E hE client mounted o item m fi).new eq σ h x hx)
  | snapshot E hE fuel v eq σ h => exact fun x hx => only (by decide +kernel) ((adds_snapshot E hE fuel v).new eq σ h x hx)
  | mutation E hE I hA m hu hs eq σ h => exact fun x hx => only (by decide +kernel) ((adds_mutation E hE hA hu hs).new eq σ h x hx)
  | binding E I d hA ignored eq σ h => exact fun x hx => only (by decide +kernel) ((adds_binding E hA ignored).new eq σ h x hx)
  | assign E hE J client used o k hr op eq σ h => exact fun x hx => only (by decide +kernel) ((adds_assign E hE J client used o k hr op).new eq σ h x hx)
  | check E s client eq k rs => exact fun x hx => only (by decide +kernel) (adds_check E s client eq k rs x hx)
  | derived =>
    intro x hx
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hx
    refine both (c0 := "derived_inert") (by decide +kernel) (by decide +kernel) _ ?_
    cases e <;> simp_all [inertCode]
  | await h =>
    intro x hx
    obtain ⟨h1, h2⟩ := SvelteAsync.Full.Pkg08Async04.reactivity_loss h
    refine only (c0 := "await_reactivity_loss") (by decide +kernel) ⟨List.eq_of_mem_replicate hx, ?_⟩
    have := (List.mem_replicate.mp hx).1
    exact (h2.mp (by omega)).1
  | waterfall c der l =>
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    refine only (c0 := "await_waterfall") (by decide +kernel) ⟨rfl, ?_⟩
    cases hd : c.dev with
    | true => rfl
    | false => rw [waterfall_quiet hd] at hj; cases hj
  | @events P a s h ms =>
    intro x hx
    obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hx
    cases e with
    | warn y key =>
      refine only (c0 := "event_handler_invalid") (by decide +kernel) ⟨(Option.some.inj hc).symm, ?_⟩
      cases hd : P.dev with
      | true => rfl
      | false => exact absurd he (SvelteRender.Pkg12Events04.production_no_warning hd h ms y key)
    | _ => cases hc
  | select dev S m v mt os => exact fun x hx => both (by decide +kernel) (by decide +kernel) dev (mem_when hx).1
  | slide J dev r e =>
    intro x hx
    by_cases hc : dev = true ∧ SlideCase r e
    · rw [(slide_new J dev r e).1 hc] at hx
      exact only (c0 := "transition_slide_display") (by decide +kernel) ⟨by simpa using hx, hc.1⟩
    · rw [(slide_new J dev r e).2 hc] at hx; cases hx
  | unmount dev l x =>
    intro y hy
    obtain ⟨h1, h2⟩ := mem_when hy
    exact only (c0 := "lifecycle_double_unmount") (by decide +kernel) ⟨h1, (Bool.and_eq_true _ _ ▸ h2).1⟩
  | reset dev b l n =>
    intro x hx
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hx
    refine both (c0 := "svelte_boundary_reset_noop") (by decide +kernel) (by decide +kernel) _ ?_
    cases e <;> simp_all [resetCode]
  | raw dev html =>
    intro x hx
    by_cases hc : dev = true ∧ ¬ SingleElement html
    · rw [(raw_new dev html).1 hc] at hx
      exact only (c0 := "invalid_raw_snippet_render") (by decide +kernel) ⟨by simpa using hx, hc.1⟩
    · rw [(raw_new dev html).2 hc] at hx; cases hx
  | void dev tag content =>
    intro x hx
    rw [void_new] at hx
    obtain ⟨h1, h2⟩ := mem_when hx
    exact only (c0 := "dynamic_void_element_content") (by decide +kernel) ⟨h1, (Bool.and_eq_true _ _ ▸ h2).1⟩
  | hydrate ρ dev r D s x h =>
    intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    cases dev with
    | false => rw [hydrate_quiet h, List.drop_length] at hw; cases hw
    | true => cases w <;> decide +kernel
  | nodes ρ dev u ts c s =>
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    cases dev with
    | false => rw [instL_quiet, List.drop_length] at hw; cases hw
    | true => cases w <;> decide +kernel
  | recover dev intro rec p a b st hg hp =>
    intro c hc
    obtain ⟨w, hw, h1, h2⟩ := mismatch_new dev intro rec p a b st hg hp
    by_cases hm : Mismatches dev intro p a st
    · rw [h1 hm] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact only (by decide +kernel) (hw c hc)
      · exact both (c0 := "hydration_mismatch") (by decide +kernel) (by decide +kernel) dev (by simpa using hc)
    · rw [h2 hm] at hc; exact only (by decide +kernel) (hw c hc)
  | hydratable dev hydrating transferred key =>
    intro c hc
    unfold hydratableWarns at hc
    split at hc
    · split at hc
      · cases hc
      · obtain ⟨h1, h2⟩ := mem_when hc
        subst h1
        cases dev
        · decide +kernel
        · cases h2
    · cases hc
  | render Z dev prog w s h r x hx y hy =>
    exact fun c hc => both (by decide +kernel) (by decide +kernel) dev (unresolved_all Z dev prog w s h r x hx y hy c hc)
  | legacyRun dev => exact fun x hx => both (by decide +kernel) (by decide +kernel) dev (mem_when hx).1

end runs

/-- Any number of runs, one after the other. -/
inductive Trace (dev : Bool) : List String → Prop
  | nil : Trace dev []
  | step {t w : List String} (h : Trace dev t) (r : Run dev w) : Trace dev (t ++ w)

theorem trace_allowed {dev : Bool} {t : List String} (h : Trace dev t) : ∀ c ∈ t, warnsIn dev c = true := by
  induction h with
  | nil => intro c hc; cases hc
  | step _ r ih => exact fun c hc => (List.mem_append.mp hc).elim (ih c) (run_allowed r c)

/-- **conformance.runtime.no-implementation-warnings**: every runtime warning that a program causes, in either
    mode, has a code of the tables of runtime warnings of Annex C. -/
theorem no_implementation_warnings {dev : Bool} {t : List String} (h : Trace dev t) : ∀ c ∈ t, c ∈ warningCodes :=
  fun c hc => warnsIn_mem (trace_allowed h c hc)

/-- **conformance.diag.runtime-warning.dev-only**: in production mode no program causes a warning that the document
    specifies as development-only. -/
theorem dev_only {t : List String} (h : Trace false t) : ∀ c ∈ devOnly, c ∉ t := by
  intro c hc hm
  have := trace_allowed h c hm
  rw [devOnly_prod c hc] at this; cases this

/-- **conformance.diag.runtime-warning**: every warning of a program is one call of `console.warn`, in order, and its
    code can be determined from the arguments of that call, whatever the messages are. -/
theorem runtime_warning {dev : Bool} {t : List String} (h : Trace dev t) (side : Side) (msg : String → String) :
    t.map (fun c => (Report.warn c).perform side dev msg) = t.map (fun c => .consoleWarn (warnArgs dev (msg c) c)) ∧
      t.map (fun c => codeOfWarning (warnArgs dev (msg c) c)) = t.map some :=
  ⟨rfl, List.map_congr_left fun c hc => code_of_warning dev (msg c) (warnings_form c (warnsIn_mem (trace_allowed h c hc)))⟩

/-- **conformance.diag.runtime-error**: the object thrown for any runtime error of Annex C, by the client runtime, the
    shared code or the server runtime, in either mode and with any message, has its code. -/
theorem runtime_error (side : Side) (dev : Bool) (msg : String) : ∀ c ∈ errorCodes, codeOfError (errorObject side dev msg c) = some c :=
  fun c hc => code_of_error side dev msg (errors_form c hc)

end SvelteStatic.Pkg00Front09
