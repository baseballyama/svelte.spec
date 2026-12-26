/-
  Annex D.5 (SvelteStatic), work package 00-front-09: the warnings of the operations on state, in both
  modes (sec-state-dev-diagnostics, sec-state-snapshot-runtime, sec-checkbindingreactivity).

  The operations are those of the state machine of SvelteReactivity (`M`): a console call, `===`, the
  search methods of arrays, `$state.snapshot`, a mutation through a prop, and a prop that is passed on with
  `bind:`. Two operations are new:

  * `assignUsed`: an assignment to a member expression whose value is used (sec-state-dev-assignment-value-stale);
  * `checkBinding`: CheckBindingReactivity (sec-checkbindingreactivity) over the runs of its effect.

  `newWarns` is what a run adds to the warnings. For each operation a theorem says that it is exactly one
  warning when the condition of the clause holds and the mode is development mode, and none otherwise.
-/
import SvelteReactivity.Pkg06Props06Readers
import SvelteReactivity.Rows46GapSearch
import SvelteReactivity.StateIntClone

namespace SvelteStatic.Pkg00Front09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P]

/-- `[c]` if the condition holds, otherwise nothing. -/
def when (b : Bool) (c : String) : List String := if b then [c] else []

/-- The warnings that the run of an operation adds, from the memory `h` and the values `σ` of the sources. -/
def newWarns {α : Type} (m : M P α) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : List String :=
  ((m h).exec eq σ).1.mem.warns.drop h.warns.length

theorem newWarns_of {α : Type} {m : M P α} {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} {w : List String}
    (e : ((m h).exec eq σ).1.mem.warns = h.warns ++ w) : newWarns m eq σ h = w := by
  unfold newWarns; rw [e, List.drop_left]

/-- An operation that emits no warning adds none. -/
theorem newWarns_keep {α : Type} {m : M P α} (hm : KeepW m) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    newWarns m eq σ h = [] :=
  newWarns_of (by rw [List.append_nil]; exact Prg.All.exec eq σ _ (hm h))

variable (E : Env P)

/-! ## `console.*` (state.dev.console-log) -/

/-- A call of a function that emits no warning itself: `console_log_state` is added exactly in development mode
    on the client, for a console call with a state proxy among its arguments. -/
theorem console_new (client : Bool) (bound : String → Bool) (c : Callee) (args : List (XJ P)) {call : M P Unit}
    (hc : KeepW call) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    newWarns (consoleCall E client bound c args call) eq σ h =
      when (E.dev && (client && isConsoleCall bound c && args.any (isStateProxy E))) "console_log_state" := by
  apply newWarns_of
  rw [console_exec]
  have hk : ∀ h' : H P, ((call h').exec eq σ).1.mem.warns = h'.warns := fun h' => Prg.All.exec eq σ _ (hc h')
  rw [hk]
  cases E.dev <;> cases client <;> cases isConsoleCall bound c <;> cases args.any (isStateProxy E) <;> simp [when]

/-! ## `===` and the search methods (state.dev.equality-operator, state.dev.equality-array-methods) -/

/-- `a === b` as it is compiled: with the check in development mode only (state.dev.production). -/
def strictEqExpr (a b : XJ P) : M P Bool :=
  if E.dev then devStrictEq E a b else M.pure (xjEq E.O a b)

/-- The comparison gives another result than that of the values that the proxies stand for. -/
def mismatched (h : H P) (a b : XJ P) : Bool := xjEq E.O a b != xjEq E.O (unwrap E h a) (unwrap E h b)

theorem equality_new (a b : XJ P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    newWarns (strictEqExpr E a b) eq σ h = when (E.dev && mismatched E h a b) "state_proxy_equality_mismatch" ∧
      ∃ h', ((strictEqExpr E a b h).exec eq σ).1 = .ok (xjEq E.O a b) h' := by
  unfold strictEqExpr
  cases hd : E.dev with
  | false =>
    refine ⟨newWarns_of (by simp [when, M.pure, Prg.exec, Res.mem]), h, ?_⟩
    simp [M.pure, Prg.exec]
  | true =>
    simp only [ite_true]
    rw [newWarns, dev_eq_value]
    refine ⟨?_, _, rfl⟩
    simp only [Prg.exec, Res.mem, mismatched, when, Bool.true_and, bne_iff_ne]
    split <;> simp

/-- `a == b`, `a != b`, `a === b` or `a !== b` in a component or a Svelte module, as it is compiled. `R` is the
    comparison of ECMA-262: IsStrictlyEqual, or IsLooselyEqual, which can call conversions of the program and is
    any function here; `neg`: the operator is `!=` or `!==`. The check is compiled in development mode, for the client
    (state.dev.equality-operator). -/
def equalityExpr (R : XJ P → XJ P → Bool) (client neg : Bool) (a b : XJ P) : M P Bool := fun h =>
  let r := R a b
  if E.dev && client && decide (r ≠ R (unwrap E h a) (unwrap E h b)) then
    .ret (.ok (r != neg) { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] })
  else .ret (.ok (r != neg) h)

/-- The value of the operator. -/
def eqOp (R : XJ P → XJ P → Bool) (neg : Bool) (a b : XJ P) : Bool := R a b != neg

/-- For `===` it is the operation of `strictEqExpr`. -/
theorem equalityExpr_strict (a b : XJ P) : equalityExpr E (xjEq E.O) true false a b = strictEqExpr E a b := by
  funext h
  unfold equalityExpr strictEqExpr devStrictEq
  cases hd : E.dev <;> simp [M.pure]

/-- **state_proxy_equality_mismatch**, for the four operators: the warning is emitted, once, exactly in development mode
    on the client when the operator gives another result for the values that the proxies stand for; the value of the
    expression is that of the operator. -/
theorem operator_new (R : XJ P → XJ P → Bool) (client neg : Bool) (a b : XJ P) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) :
    newWarns (equalityExpr E R client neg a b) eq σ h =
      when (E.dev && (client && (eqOp R neg a b != eqOp R neg (unwrap E h a) (unwrap E h b)))) "state_proxy_equality_mismatch" ∧
      ∃ h', ((equalityExpr E R client neg a b h).exec eq σ).1 = .ok (eqOp R neg a b) h' := by
  unfold newWarns equalityExpr eqOp
  cases E.dev <;> cases client <;> cases neg <;> cases R a b <;> cases R (unwrap E h a) (unwrap E h b) <;>
    simp [Prg.exec, Res.mem, when]

/-- The search for an item that no element is equal to: an array state proxy whose elements are state proxies,
    and an item that is the target of a state proxy (the hypotheses of `search_target_iff`). -/
structure SearchCase (σ : Nat → SV P) (h : H P) (i : Nat) (item : XJ P) (n : Nat) (el : Nat → Nat) : Prop where
  wf : WF E h
  arr : ∃ (r : PR P) (ls : Nat) (q : P) (src : Nat → Nat), prxAt h i = some r ∧ srcOf r.sources PKey.length = some ls ∧
    M.resolve h ls (σ ls) = .js (.prim q) ∧ E.O.toU32 q = n ∧
    (∀ j < n, srcOf r.sources (.idx j) = some (src j)) ∧ ∀ j < n, M.resolve h (src j) (σ (src j)) = .js (.prx (el j))
  item : ∃ (k : Nat) (r0 : PR P), prxAt h k = some r0 ∧ item = r0.target

/-- One of the scanned elements stands for the item. -/
def scannedMatch (h : H P) (item : XJ P) (el : Nat → Nat) (n : Nat) (m : Search) (fi : Option Int) : Bool :=
  (scanned m n fi).any fun j => xjEq E.O (unwrap E h (.prx (el j))) item

theorem search_new {σ : Nat → SV P} {h : H P} {i : Nat} {item : XJ P} {n : Nat} {el : Nat → Nat}
    (hs : SearchCase E σ h i item n el) (m : Search) (fi : Option Int) (eq : Nat → SV P → SV P → Bool) :
    newWarns (devSearch E true true (.prx i) item m fi (searchA E (.prx i) item m fi)) eq σ h =
      when (E.dev && scannedMatch E h item el n m fi) "state_proxy_equality_mismatch" := by
  obtain ⟨hw, ⟨r, ls, q, src, hr, hls, hq, rfl, h1, h2⟩, ⟨k0, r0, hr0, rfl⟩⟩ := hs
  apply newWarns_of
  cases hd : E.dev with
  | true =>
    rw [(search_target_iff E hd eq σ h hw i r hr ls hls q hq src el h1 h2 k0 r0 hr0 m fi).1]
    simp only [when, Bool.true_and, Res.mem, scannedMatch]
    split <;> simp
  | false =>
    obtain ⟨e1, e2⟩ := searchA_not_found E eq σ h hw i r hr ls hls q hq src el h1 h2 k0 r0 hr0 m fi
    unfold devSearch
    generalize hx : (searchA E (.prx i) r0.target m fi h).exec eq σ = x at e1 e2
    obtain ⟨res, A, σ1⟩ := x
    simp only at e1; subst e1
    rw [bind_ok hx]
    simp [hd, when, M.pure, M.bind, Prg.exec, Res.mem]

/-! ## `$state.snapshot` (state.snapshot.warning) -/

/-- The user functions and conversions of the program emit no warning themselves (a hypothesis about the
    program: a warning of `console.log` in a getter is one of another operation). -/
structure EnvSilent (E : Env P) : Prop where
  fns : EnvKeepW E
  prims : KeepW.Prims E

section keep
variable {E}

theorem kw_bind' {α β : Type} {m : M P α} {f : α → M P β} (hm : KeepW m) (hf : ∀ a, KeepW (f a)) : KeepW (m >>= f) :=
  KeepW.bind hm hf

theorem kw_warnless {α : Type} {m : M P α} (hm : ∀ h, ∃ a h', m h = .ret (.ok a h') ∧ h'.warns = h.warns) : KeepW m := by
  intro h
  obtain ⟨a, h', e, hw⟩ := hm h
  rw [e]; exact hw

/-- Closes `KeepW` of a composite operation from the lemmas in the context. -/
local syntax "kw_auto" : tactic
local macro_rules
  | `(tactic| kw_auto) => `(tactic| repeat' (first
      | with_reducible exact KeepW.pure _
      | with_reducible exact KeepW.pure' _
      | with_reducible exact KeepW.throw _
      | with_reducible exact KeepW.getH
      | with_reducible exact KeepW.getS _
      | with_reducible exact KeepW.peekS _
      | with_reducible exact KeepW.newSrc _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | with_reducible refine KeepW.bind ?_ (fun _ => ?_)
      | with_reducible refine kw_bind' ?_ (fun _ => ?_)
      | split
      | dsimp only))

/-- The same after the branches on the memory. -/
local syntax "kw_here" : tactic
local macro_rules
  | `(tactic| kw_here) => `(tactic| repeat' (first
      | (refine KeepW.app ?_ _; kw_auto; done)
      | split))

variable (hE : EnvKeepW E)
include hE

theorem kw_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) : KeepW (initial E born t k has) := by
  unfold StateExt.initial
  split
  · exact .bind (.tGet hE _ _ _) (fun x => .bind (.of_mem (F := fun h => proxifyO E (ownAs h _) x)
      (fun h => .proxifyO E _ x)) (fun _ => .pure _))
  · exact .pure _

theorem kw_phas (i : Nat) (k : PKey) : KeepW (phas E i k) := by
  intro h
  simp only [phas]
  have := kw_initial hE; have := KeepW.createProp (P := P)
  split
  · exact (KeepW.pure _).app h
  · refine KeepW.app ?_ h
    refine KeepW.bind ?_ (fun has => ?_)
    · kw_auto
    · intro h'
      try dsimp only
      kw_here

theorem kw_pgop (i : Nat) (k : PKey) : KeepW (pgop E i k) := by
  have := kw_phas hE i k
  unfold pgop
  kw_auto

omit hE in
theorem kw_presentKeys (r : PR P) (h0 : H P) : ∀ ks, KeepW (presentKeys r h0 ks : M P (List PKey))
  | [] => KeepW.pure' _
  | k :: ks => by
    have := kw_presentKeys r h0 ks
    simp only [presentKeys]
    try dsimp only
    kw_auto

omit hE in
theorem kw_addedKeys (h0 : H P) (t : XJ P) : ∀ l, KeepW (addedKeys E h0 t l)
  | [] => KeepW.pure' _
  | (k, s) :: l => by
    have := kw_addedKeys h0 t l
    simp only [addedKeys]
    try dsimp only
    kw_auto

theorem kw_pownKeys (i : Nat) : KeepW (pownKeys E i) := by
  intro h
  simp only [pownKeys]
  have := kw_presentKeys (P := P); have := kw_addedKeys (E := E)
  split
  · exact (KeepW.pure _).app h
  · refine KeepW.app ?_ h
    try dsimp only
    kw_auto

theorem kw_vHas (v : XJ P) (k : PKey) : KeepW (vHas E v k) := by
  intro h
  have := kw_phas hE
  simp only [vHas]
  kw_here

theorem kw_vOwnKeys (v : XJ P) : KeepW (vOwnKeys E v) := by
  intro h
  have := kw_pownKeys hE
  simp only [vOwnKeys]
  kw_here

theorem kw_vGop (v : XJ P) (k : PKey) : KeepW (vGop E v k) := by
  intro h
  have := kw_pgop hE
  simp only [vGop]
  kw_here

theorem kw_vKeys_go (v : XJ P) : ∀ ks, KeepW (vKeys.go E v ks)
  | [] => KeepW.pure' _
  | k :: ks => by
    have := kw_vGop hE v; have := kw_vKeys_go v ks
    simp only [vKeys.go]
    kw_auto

theorem kw_vKeys (v : XJ P) : KeepW (vKeys E v) := by
  have := kw_vOwnKeys hE v; have := kw_vKeys_go hE v
  unfold vKeys
  kw_auto

omit hE in
theorem kw_allocObj (o : HObj P) : KeepW (allocObj o : M P (XJ P)) := kw_warnless fun _ => ⟨_, _, rfl, rfl⟩

omit hE in
theorem kw_fillObj (i : Nat) (props : List (PKey × XJ P)) : KeepW (fillObj i props : M P Unit) :=
  kw_warnless fun _ => ⟨_, _, rfl, rfl⟩

theorem kw_cloneIdx (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, KeepW (rc x st))
    (v : XJ P) : ∀ ns acc st, KeepW (cloneIdx E rc v ns acc st)
  | [], _, _ => KeepW.pure' _
  | n :: ns, acc, st => by
    have := kw_vHas hE v; have := KeepW.vGet hE v; have := kw_cloneIdx rc hrc v ns
    simp only [cloneIdx]
    kw_auto

theorem kw_cloneKeys (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, KeepW (rc x st))
    (v : XJ P) : ∀ ks acc st, KeepW (cloneKeys E rc v ks acc st)
  | [], _, _ => KeepW.pure' _
  | k :: ks, acc, st => by
    have := KeepW.vGet hE v; have := kw_cloneKeys rc hrc v ks
    simp only [cloneKeys]
    kw_auto

/-- Clone (sec-snapshot-clone) emits no warning: Snapshot does, after it. -/
theorem kw_clone : ∀ (fuel : Nat) (v orig : XJ P) (st : CSt P), KeepW (clone E fuel v orig st)
  | 0, _, _, _ => KeepW.pure' _
  | fuel + 1, v, orig, (cl, unc) => by
    intro h
    have hrc : ∀ x st, KeepW (clone E fuel x .undef st) := fun x st => kw_clone fuel x .undef st
    have := kw_cloneIdx hE _ hrc; have := kw_cloneKeys hE _ hrc; have := KeepW.vGet hE
    have := kw_vKeys hE; have := kw_allocObj (P := P); have := kw_fillObj (P := P)
    have hf : ∀ f t args, KeepW (E.fns f t args) := hE
    have := fun x => kw_clone fuel x v (cl, unc)
    simp only [clone]
    kw_here

end keep

/-- The number of values that Clone could not clone (the length of `uncloned` in step 2 of sec-snapshot). -/
def uncloned (fuel : Nat) (v : XJ P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : Nat :=
  match ((clone E fuel v .undef ([], 0) h).exec eq σ).1 with
  | .ok (_, (_, unc)) _ => unc
  | .err _ _ => 0

/-- `$state.snapshot(v)`: `warn` is true in development mode (state.snapshot.warning-prod). -/
def snapshotExpr (fuel : Nat) (v : XJ P) : M P (XJ P) := snapshot E fuel E.dev v

theorem snapshot_new (hE : EnvKeepW E) (fuel : Nat) (v : XJ P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    newWarns (snapshotExpr E fuel v) eq σ h = when (E.dev && uncloned E fuel v eq σ h != 0) "state_snapshot_uncloneable" := by
  have hk := Prg.All.exec eq σ _ (kw_clone hE fuel v .undef ([], 0) h)
  have hs := snapshot_warn E fuel E.dev v h eq σ
  unfold snapshotExpr uncloned
  apply newWarns_of
  generalize ((clone E fuel v .undef ([], 0) h).exec eq σ).1 = r at hk hs
  cases r with
  | err e h1 => simp only at hs; rw [hs]; simpa [when, Res.mem] using hk
  | ok x h1 =>
    obtain ⟨c, l, unc⟩ := x
    simp only at hs; rw [hs]
    simp only [Res.mem] at hk ⊢
    rw [hk]
    cases E.dev <;> by_cases hu : unc = 0 <;> simp [when, hu]

/-! ## Props of a parent (props.mutate.warning, props.ownership.binding) -/

/-- The instance as it is compiled in development mode: the conditions of the clauses apart from the mode. -/
def asDev (I : Inst P) : Inst P := { I with dev := true }

theorem asDev_eq {I : Inst P} (h : I.dev = true) : asDev I = I := by cases I; simp_all [asDev]

/-- A mutation through a prop, in either mode. The hypotheses are those of `mutation_warning_iff`, and that the
    functions of the program emit no warning themselves. -/
theorem mutation_new (hE : EnvSilent E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
    (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) {d : Field P} (hroot : m.root = .prop d)
    {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {h h1 : H P} {B : List (Prg.Act (SV P))}
    (hprod : (mutate E (prod I) m h).exec eq σ = (.ok () h1, B, σ1)) (hok : ∃ h2, ((mutate E I m h).exec eq σ).1 = .ok () h2)
    (hn : NotAssigned d h1 σ1)
    (hf : ∀ v h', ((propGet I.args d.key h1).exec eq σ1).1 = .ok v h' → v = .undef → d.fallback = none) :
    (I.dev = true ∧ Warns E eq (asDev I) m d h1 σ1 → newWarns (mutate E I m) eq σ h = ["ownership_invalid_mutation"]) ∧
      (¬ (I.dev = true ∧ Warns E eq (asDev I) m d h1 σ1) → newWarns (mutate E I m) eq σ h = []) := by
  obtain ⟨h2, hok⟩ := hok
  have hk : h1.warns = h.warns := by
    have hp : KeepW (mutate E (prod I) m) := mutation_production_none (I := prod I) hE.fns hE.prims hA hu hs rfl
    exact hp.run (by rw [hprod])
  obtain ⟨w1, w2⟩ := mutation_warning_iff E hE.fns hA hroot hprod hok hn hf
  constructor
  · rintro ⟨hd, hw⟩
    rw [asDev_eq hd] at hw
    exact newWarns_of (by rw [hok]; simp only [Res.mem]; rw [w1 hw, hk])
  · intro hw
    exact newWarns_of (by
      rw [hok]; simp only [Res.mem]
      rw [w2 fun h' => hw ⟨h'.dev, by rw [asDev_eq h'.dev]; exact h'⟩, hk, List.append_nil])

/-- A prop that is passed to a child component with `bind:`, in either mode. -/
theorem binding_new {I : Inst P} {d : Field P} (hA : KeepW (readLocal I.args d)) (ignored : Bool)
    {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} (hr : ∃ v h1, ((readLocal I.args d h).exec eq σ).1 = .ok v h1) :
    (I.dev = true ∧ BindWarns E eq (asDev I) d ignored h σ →
        newWarns (bindChild E I d ignored) eq σ h = ["ownership_invalid_binding"]) ∧
      (¬ (I.dev = true ∧ BindWarns E eq (asDev I) d ignored h σ) → newWarns (bindChild E I d ignored) eq σ h = []) := by
  obtain ⟨h2, e, w1, w2⟩ := binding_warning_iff E hA ignored hr
  constructor
  · rintro ⟨hd, hw⟩
    rw [asDev_eq hd] at hw
    exact newWarns_of (by rw [e]; exact w1 hw)
  · intro hw
    exact newWarns_of (by
      rw [e, List.append_nil]; exact w2 fun h' => hw ⟨h'.dev, by rw [asDev_eq h'.dev]; exact h'⟩)

/-! ## An assignment whose value is used (state.dev.assignment-value-stale) -/

/-- The operators for which the check is made: `=`, `&&=`, `||=` and `??=`. -/
inductive AssignOp where
  | assign
  | logic (op : LOp)

/-- The evaluation of `o.k op rhs` (ECMA-262): the value of the expression is the right operand, not the value
    that the property has afterwards (state.proxy.set-assignment-value); a logical assignment that does not
    assign has the value of the property. -/
def assignMember (J : JS P) (o : XJ P) (k : PKey) (rhs : M P (XJ P)) : AssignOp → M P (XJ P)
  | .assign => M.bind rhs (fun v => M.bind (putMember E o k v) (fun _ => M.pure v))
  | .logic op => M.bind (getMember E o k) (fun old =>
      if op.takes J old then M.bind rhs (fun v => M.bind (putMember E o k v) (fun _ => M.pure v)) else M.pure old)

/-- The same expression as it is compiled: when its value is `used`, development mode on the client reads the
    property again, untracked, and compares it with the value of the expression. -/
def assignUsed (J : JS P) (client used : Bool) (o : XJ P) (k : PKey) (rhs : M P (XJ P)) (op : AssignOp) : M P (XJ P) :=
  M.bind (assignMember E J o k rhs op) (fun a =>
    if E.dev && client && used then
      M.bind (untrack (getMember E o k)) (fun cur =>
        M.bind (if isStateProxy E cur && !xjEq E.O a cur then warn "assignment_value_stale" else M.pure ()) (fun _ => M.pure a))
    else M.pure a)

omit [DecidableEq P] in
theorem kw_untrack {α : Type} {m : M P α} (hm : KeepW m) : KeepW (untrack m) := by
  intro h
  unfold untrack
  apply Prg.All.bind (Q := fun r => r.mem.warns = h.warns) _ _ (hm { h with untrack := true })
  intro r hr
  cases r <;> exact hr

theorem kw_assignMember (hE : EnvSilent E) (J : JS P) (o : XJ P) (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs) (op : AssignOp) :
    KeepW (assignMember E J o k rhs op) := by
  have ha : KeepW (M.bind rhs (fun v => M.bind (putMember E o k v) (fun _ => M.pure v))) :=
    .bind hr (fun v => .bind (.putMember hE.fns hE.prims o k v) (fun _ => .pure _))
  cases op with
  | assign => exact ha
  | logic op =>
    refine .bind (.getMember hE.fns o k) (fun old => ?_)
    split
    · exact ha
    · exact .pure _

/-- **assignment_value_stale**, for all four operators, every object, key and right operand: let the assignment have
    the value `a`, and the property the value `cur` afterwards. The warning is emitted, once, exactly in development
    mode on the client when the value of the expression is used and `cur` is a state proxy other than `a`. -/
theorem assign_new (hE : EnvSilent E) (J : JS P) (client used : Bool) (o : XJ P) (k : PKey) {rhs : M P (XJ P)} (hr : KeepW rhs)
    (op : AssignOp) {eq : Nat → SV P → SV P → Bool} {σ σ1 σ2 : Nat → SV P} {h h1 h2 : H P} {a cur : XJ P}
    {A B : List (Prg.Act (SV P))} (h1e : (assignMember E J o k rhs op h).exec eq σ = (.ok a h1, A, σ1))
    (h2e : (untrack (getMember E o k) h1).exec eq σ1 = (.ok cur h2, B, σ2)) :
    newWarns (assignUsed E J client used o k rhs op) eq σ h =
      when (E.dev && (client && used && isStateProxy E cur && !xjEq E.O a cur)) "assignment_value_stale" ∧
    ∃ h', ((assignUsed E J client used o k rhs op h).exec eq σ).1 = .ok a h' := by
  have e1 : h1.warns = h.warns := (kw_assignMember E hE J o k hr op).run (by rw [h1e])
  have e2 : h2.warns = h1.warns := (kw_untrack (KeepW.getMember hE.fns o k)).run (by rw [h2e])
  have : ((assignUsed E J client used o k rhs op h).exec eq σ).1 = .ok a (if E.dev && client && used then
      { h2 with warns := h.warns ++ when (isStateProxy E cur && !xjEq E.O a cur) "assignment_value_stale" } else h1) := by
    unfold assignUsed
    rw [bind_ok h1e]
    simp only
    cases hc : E.dev && client && used with
    | false => simp [M.pure, Prg.exec]
    | true =>
      simp only [ite_true]
      rw [bind_ok h2e]
      simp only
      cases isStateProxy E cur && !xjEq E.O a cur with
      | false => cases h2; simp_all [when, M.bind, M.pure, Prg.exec]
      | true => simp [when, warn, M.bind, M.pure, Prg.exec, ← e1, ← e2]
  refine ⟨newWarns_of ?_, _, this⟩
  rw [this]
  cases hd : E.dev <;> cases hc : client <;> cases hu : used <;> simp [Res.mem, when, e1]

/-! ## CheckBindingReactivity (bind.dev.non-reactive) -/

/-- A run of the effect of CheckBindingReactivity: the object that the binding expression evaluates to, whether a
    store value was read indirectly for it (step 3), and the state in which it runs. -/
structure BindRun (P : Type) where
  obj : XJ P
  viaStore : Bool
  mem : H P
  src : Nat → SV P

/-- A tracked read. -/
def isGet {S : Type} : Prg.Act S → Bool
  | .get _ => true
  | _ => false

/-- Step 4: the read of `object[key]` in a new tracking context has a dependency. -/
def hasDeps (eq : Nat → SV P → SV P → Bool) (k : PKey) (r : BindRun P) : Bool :=
  ((getMember E r.obj k { r.mem with rx := some .effect, untrack := false, owned := [] }).exec eq r.src).2.1.any isGet

/-- The warnings of the runs of the effect; `warned`: it has been emitted (steps 1 to 5). -/
def bindRuns (eq : Nat → SV P → SV P → Bool) (k : PKey) : Bool → List (BindRun P) → List String
  | _, [] => []
  | true, _ :: rs => bindRuns eq k true rs
  | false, r :: rs =>
    if r.viaStore then bindRuns eq k false rs
    else if hasDeps E eq k r then bindRuns eq k false rs
    else "binding_property_non_reactive" :: bindRuns eq k true rs

/-- The warnings for one `bind:` directive with a member expression: the check is compiled in development mode only,
    for the client. -/
def checkBinding (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) : List String :=
  if E.dev && client then bindRuns E eq k false rs else []

theorem bindRuns_warned (eq : Nat → SV P → SV P → Bool) (k : PKey) : ∀ rs, bindRuns E eq k true rs = []
  | [] => rfl
  | _ :: rs => bindRuns_warned eq k rs

/-- **binding_property_non_reactive**: one warning for the binding, however often its object is replaced, exactly in
    development mode on the client when some run reads a property without a dependency, of an object that was not
    read from a store value indirectly. -/
theorem binding_check (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) :
    checkBinding E client eq k rs =
      when (E.dev && (client && rs.any fun r => !r.viaStore && !hasDeps E eq k r)) "binding_property_non_reactive" := by
  have : ∀ rs, bindRuns E eq k false rs =
      when (rs.any fun r => !r.viaStore && !hasDeps E eq k r) "binding_property_non_reactive" := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      unfold bindRuns
      cases hv : r.viaStore <;> cases hd : hasDeps E eq k r <;> simp [hv, hd, ih, when, bindRuns_warned]
  unfold checkBinding
  cases E.dev <;> cases client <;> simp [this, when]

/-- What a `bind:` directive is, as far as bind.dev.non-reactive asks: whether the component is in runes mode, whether the
    binding is an assignment binding (not a function binding), whether its expression is a member expression, whether the
    innermost object of that is a store subscription, whether it is a `bind:this` on a regular element or a
    `svelte:element`, whether that element is in an if, each, await or key block of the template, and whether a
    `svelte-ignore binding_property_non_reactive` comment applies to the bound element. -/
structure BindSite where
  runes : Bool := true
  assignment : Bool := true
  member : Bool := true
  storeRoot : Bool := false
  thisOfElement : Bool := false
  inBlock : Bool := false
  ignored : Bool := false

/-- Whether the check is made for the directive. -/
def BindSite.checked (s : BindSite) : Bool :=
  s.runes && s.assignment && s.member && !s.storeRoot && (!s.thisOfElement || s.inBlock) && !s.ignored

/-- The warnings for one `bind:` directive: `rs` are the runs of the effect that the check would have. -/
def checkSite (s : BindSite) (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) : List String :=
  if s.checked then checkBinding E client eq k rs else []

theorem site_check (s : BindSite) (client : Bool) (eq : Nat → SV P → SV P → Bool) (k : PKey) (rs : List (BindRun P)) :
    checkSite E s client eq k rs =
      when (E.dev && (s.checked && client && rs.any fun r => !r.viaStore && !hasDeps E eq k r)) "binding_property_non_reactive" := by
  unfold checkSite
  rw [binding_check]
  cases s.checked <;> simp [when]

/-- The property of an ordinary object that the runtime created has no dependency, unless a getter is called: so a
    binding to a plain object warns. -/
theorem plain_no_deps (eq : Nat → SV P → SV P → Bool) (k : PKey) (r : BindRun P) {i : Nat} (ho : r.obj = .ho i)
    (hg : ∀ g st e c, tGop E r.mem.objs (.ho i) k ≠ some (.acc (some g) st e c))
    (hi : ∀ g st e c, tInh E r.mem.objs (.ho i) k ≠ some (.acc (some g) st e c)) : hasDeps E eq k r = false := by
  unfold hasDeps getMember
  rw [ho]
  simp only [reduceCtorEq, ite_false, vGet, proxyOf, tGet]
  split
  · rename_i d hd
    rcases d with ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · simp [M.pure, Prg.exec]
    · simp [M.pure, Prg.exec]
    · exact absurd hd (hg _ _ _ _)
  · rcases hx : tInh E r.mem.objs (.ho i) k with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · simp [M.pure, Prg.exec]
    · simp [M.pure, Prg.exec]
    · simp [M.pure, Prg.exec]
    · exact absurd hx (hi _ _ _ _)

/-- A property of a state proxy that has a source is a dependency: such a binding does not warn. -/
theorem proxy_deps (eq : Nat → SV P → SV P → Bool) (k : PKey) (r : BindRun P) {i s : Nat} {p : PR P} (ho : r.obj = .prx i)
    (hp : prxAt r.mem i = some p) (hs : srcOf p.sources k = some s) : hasDeps E eq k r = true := by
  unfold hasDeps getMember
  rw [ho]
  have hp' : prxAt { r.mem with rx := some RK.effect, untrack := false, owned := [] } i = some p := hp
  simp only [reduceCtorEq, ite_false, vGet, proxyOf, pget, hp', hs, M.bind, M.getS, Bool.false_eq_true, List.not_mem_nil,
    or_self, Prg.bind, Prg.exec, List.any_cons, isGet, Bool.true_or]

end SvelteStatic.Pkg00Front09
