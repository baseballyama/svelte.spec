/-
  Annex D.1, package 04-state-13: the ownership warnings, for every expression, context and state.

  * `ownership_mutation`: exactly one `ownership_invalid_mutation` if `Owns` holds after the assignment, none otherwise (state.dev.ownership-mutation).
  * `ownership_rest` (state.dev.ownership-rest); `ownership_bound_or_unset`, `ownership_not_proxy`, `ownership_no_parent` (state.dev.ownership-mutation-bound).
  * `ownership_binding`, `ownership_binding_iff`, `ownership_function_binding`, `bound_in_child` (state.dev.ownership-binding).
  * `ignored_statement`, `ignored_expression`, `not_ignored`, `ignored_binding` (state.dev.ownership-ignore).

  Clause references: sec-state-dev-ownership, sec-props-mutation, sec-svelteignorecodes, sec-svelte-ignore-scope.
-/
import SvelteReactivity.Pkg04State13Reqs
import SvelteReactivity.Pkg04State05Names

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SvelteReactivity.Pkg04State13

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06

variable {P : Type} [DecidableEq P] {C : Ctx P} {eq : Nat → SV P → SV P → Bool}

theorem Runs.bind_inv {α β : Type} {m : M P α} {f : α → M P β} {h h2 : H P} {σ σ2 : Nat → SV P} {b : β} (r : Runs eq (M.bind m f) h σ b h2 σ2) :
    ∃ a h1 σ1, Runs eq m h σ a h1 σ1 ∧ Runs eq (f a) h1 σ1 b h2 σ2 := by
  obtain ⟨a, h1, A, σ1, e1, e2⟩ := Pkg06Props06.bind_inv r.1
  refine ⟨a, h1, σ1, .of_exec e1, e2, ?_⟩
  have := r.2
  rw [bind_ok e1] at this; exact this

/-! ### Member chains -/

/-- The property keys that the properties of a chain evaluate to, one after another. -/
inductive KeyVals (C : Ctx P) (eq : Nat → SV P → SV P → Bool) : List (Key P) → H P → (Nat → SV P) → List PKey → H P → (Nat → SV P) → Prop
  | nil {h : H P} {σ : Nat → SV P} : KeyVals C eq [] h σ [] h σ
  | cons {k : Key P} {ks : List (Key P)} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} {a : PKey} {l : List PKey} :
      Runs eq (evalKey C k) h σ a h1 σ1 → KeyVals C eq ks h1 σ1 l h2 σ2 → KeyVals C eq (k :: ks) h σ (a :: l) h2 σ2

theorem staticKey_eval {k : Key P} {m : M P PKey} (h : staticKey C k = some m) : m = evalKey C k := by
  cases k <;> simp only [staticKey, Option.some.injEq, reduceCtorEq] at h <;> rw [evalKey] <;> exact h.symm

theorem staticKey_isSome (k : Key P) : (∃ m, staticKey C k = some m) ↔ ∀ e, k ≠ .other e := by
  cases k <;> simp [staticKey]

theorem staticKeys_cons (k : Key P) (ks : List (Key P)) : staticKeys C (k :: ks) = match staticKey C k, staticKeys C ks with
    | some m, some ms => some (M.bind m (fun a => M.bind ms (fun as => M.pure (a :: as))))
    | _, _ => none := rfl

theorem staticKeys_isSome : ∀ ks : List (Key P), (∃ m, staticKeys C ks = some m) ↔ ∀ k ∈ ks, ∀ e, k ≠ .other e
  | [] => by simp [staticKeys]
  | k :: ks => by
    rw [List.forall_mem_cons, ← staticKey_isSome (C := C), ← staticKeys_isSome ks]
    rw [staticKeys_cons]
    constructor
    · rintro ⟨m, h⟩
      split at h
      · rename_i a b ha hb; exact ⟨⟨a, ha⟩, b, hb⟩
      · cases h
    · rintro ⟨⟨a, ha⟩, b, hb⟩; rw [ha, hb]; exact ⟨_, rfl⟩

theorem staticKeys_vals : ∀ {ks : List (Key P)} {m : M P (List PKey)}, staticKeys C ks = some m → ∀ {h h1 : H P} {σ σ1 : Nat → SV P} {l : List PKey},
    Runs eq m h σ l h1 σ1 ↔ KeyVals C eq ks h σ l h1 σ1
  | [], m, hm, h, h1, σ, σ1, l => by
    cases hm
    constructor
    · intro r; obtain ⟨e1, e2⟩ := r.det (Runs.pure _ _ _); cases e1; cases e2; exact .nil
    · intro r; cases r; exact Runs.pure _ _ _
  | k :: ks, m, hm, h, h1, σ, σ1, l => by
    rw [staticKeys_cons] at hm
    split at hm
    · rename_i a b ha hb
      cases hm
      have ih := @staticKeys_vals ks b hb
      cases staticKey_eval ha
      constructor
      · intro r
        obtain ⟨x, h2, σ2, r1, r2⟩ := r.bind_inv
        obtain ⟨xs, h3, σ3, r3, r4⟩ := r2.bind_inv
        obtain ⟨e1, e2⟩ := r4.det (Runs.pure _ _ _)
        cases e1; cases e2
        exact .cons r1 (ih.mp r3)
      · intro r
        cases r with
        | cons r1 r2 => exact r1.bind ((ih.mpr r2).bind (Runs.pure _ _ _))
    · cases hm

/-- A chain of state proxies is followed to its end. -/
theorem follow_all {E : Env P} {h : H P} {σ : Nat → SV P} {v : XJ P} {ks : List PKey} (ha : AllProxies E eq h σ v ks) : ∃ h' σ', Runs eq (follow E v ks) h σ true h' σ' := by
  induction ha with
  | last hp => exact ⟨_, _, by rw [follow, hp]; exact Runs.pure _ _ _⟩
  | step hp hv _ ih =>
    obtain ⟨h', σ', r⟩ := ih
    exact ⟨h', σ', by rw [follow, ite_eq_left hp]; exact (Runs.of_exec hv).bind r⟩

/-- The object that the chain gives, whose property is written, is the last of the state proxies. -/
theorem walk_all {E : Env P} {h : H P} {σ : Nat → SV P} {v : XJ P} {ks : List PKey} (ha : AllProxies E eq h σ v ks) :
    ∃ w h' σ', Runs eq (walk E v ks) h σ w h' σ' ∧ isStateProxy E w = true := by
  induction ha with
  | last hp => exact ⟨_, _, _, Runs.pure _ _ _, hp⟩
  | @step h h1 σ σ1 v w k ks A hp hv _ ih =>
    obtain ⟨x, h', σ', r, hx⟩ := ih
    refine ⟨x, h', σ', ?_, hx⟩
    rw [walk]
    refine Runs.bind (Runs.of_exec (A := A) ?_) r
    unfold getMember
    rw [ite_eq_right (by rintro rfl; cases hp)]
    exact hv

/-! ### Mutations -/

/-- The mutating expressions (state.dev.ownership-mutation) with the target `o.k`: an assignment expression with any operator, and an update expression, `++` or `--` before or after the target. -/
inductive Mutates : Ex P → Ex P → Key P → Prop
  | assign {o : Ex P} {k : Key P} (op : AsgOp) (v : Ex P) : Mutates (.assign op o k v) o k
  | update {o : Ex P} {k : Key P} (dec pre : Bool) : Mutates (.update dec pre o k) o k

/-- The evaluation of a mutating expression up to the ownership check: an assignment with the check of its value, or an update. -/
def unchecked (C : Ctx P) (used : Bool) : Ex P → M P (XJ P)
  | .assign op o k v => assignChecked C used op o k v
  | .update dec pre o k => M.bind (eval C true o) (fun a => M.bind (evalKey C k) (fun key => updateTo C dec pre a key))
  | e => eval C used e

theorem eval_mutates {e o : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool) :
    eval C used e = M.bind (unchecked C used e) (fun w => M.bind (ownCheck C o k) (fun _ => M.pure w)) := by
  cases hm with
  | assign op v => exact eval_assign _ _ _ _ _
  | update dec pre => rw [eval]; simp only [unchecked, Pkg06Props06.bind_assoc]

/-- When a mutation whose target is `o.k` warns (state.dev.ownership-mutation), in the state in which the assignment has been performed: compiled code in development mode on the client; no `svelte-ignore` comment lists the
  code; the instance has a parent component; the innermost object of the target is a local binding `x` that the `$props()` pattern declares by name for the prop `d.key`, renamed or not; every property of the target is `.name`, or a computed literal or
  identifier (other computed keys are implementation-defined, props.mutate.warning); the parent passes the prop, without `bind:`; and the value that it passes, and every value that the chain reaches from it, except the last, are state proxies (so the value is not undefined). -/
structure Owns (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (o : Ex P) (k : Key P) (h : H P) (σ : Nat → SV P) : Prop where
  compiled : C.E.dev = true ∧ C.client = true ∧ C.svelte = true
  notIgnored : C.ignores.contains "ownership_invalid_mutation" = false
  parent : C.hasParent = true
  prop : ∃ x ks d, chainOf o = some (x, ks) ∧ C.binding x = some (.prop d) ∧ (∀ q ∈ ks ++ [k], ∀ e, q ≠ .other e) ∧
    (∃ a, argOf C.args d.key = some a ∧ ∀ s get set, a ≠ .bind s get set) ∧
    ∃ keys h1 σ1 v h2 σ2, KeyVals C eq ks h σ keys h1 σ1 ∧ Runs eq (propGet C.args d.key) h1 σ1 v h2 σ2 ∧ AllProxies C.E eq h2 σ2 v keys

theorem runs_ownCheck (hq : Quiet C) (o : Ex P) (k : Key P) (h : H P) (σ : Nat → SV P) :
    ∃ h1 σ1, Runs eq (ownCheck C o k) h σ () h1 σ1 ∧ Adds (Owns C eq o k h σ) "ownership_invalid_mutation" h h1 := by
  have none : ∀ (_ : ¬ Owns C eq o k h σ), ∃ h1 σ1, Runs eq (M.pure () : M P Unit) h σ () h1 σ1 ∧ Adds (Owns C eq o k h σ) "ownership_invalid_mutation" h h1 :=
    fun hn => ⟨h, σ, Runs.pure _ _ _, fun hx => absurd hx hn, fun _ => rfl⟩
  unfold ownCheck
  split
  · rename_i hc
    exact none (fun hx => by obtain ⟨x, ks, d, h1, _⟩ := hx.prop; rw [hc] at h1; cases h1)
  · rename_i x ks hc
    split
    · rename_i d keys m hb hks hk
      split
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
        obtain ⟨b, h', σ', r1, hi⟩ := runs_attempt (eq := eq) (M.bind keys (fun ks => M.bind (propGet C.args d.key) (fun v => follow C.E v ks))) h σ
        refine ⟨_, _, r1.bind (runs_warnIf _ _ h' σ'), adds_warnIf ?_ _
          (keepW_runs (keepW_attempt (.bind (keepW_staticKeys hq _ _ hks) (fun _ => .bind (hq.args _) (fun _ => KeepW.follow hq.fns _ _)))) r1)⟩
        rw [beq_iff_eq, hi]
        constructor
        · rintro ⟨h1, σ1, r⟩
          obtain ⟨l, h2, σ2, r2, r3⟩ := r.bind_inv
          obtain ⟨v, h3, σ3, r4, r5⟩ := r3.bind_inv
          refine ⟨checks_iff.mp hg.1.1.1, hg.1.1.2, hg.1.2, x, ks, d, hc, hb, ?_, (unbound_iff _ _).mp hg.2, l, h2, σ2, v, h3, σ3, (staticKeys_vals hks).mp r2, r4, (follow_iff C.E eq l v h3 σ3 true h1 r5.1).mp rfl⟩
          intro q hq'
          rcases List.mem_append.mp hq' with hq' | hq'
          · exact (staticKeys_isSome (C := C) ks).mp ⟨_, hks⟩ q hq'
          · cases List.mem_singleton.mp hq'; exact (staticKey_isSome (C := C) k).mp ⟨_, hk⟩
        · intro hx
          obtain ⟨x', ks', d', e1, e2, _, _, l, h2, σ2, v, h3, σ3, r2, r4, r5⟩ := hx.prop
          rw [hc] at e1; cases e1
          rw [hb] at e2; cases e2
          obtain ⟨h4, σ4, r6⟩ := follow_all r5
          exact ⟨h4, σ4, ((staticKeys_vals hks).mpr r2).bind (r4.bind r6)⟩
      · rename_i hg
        refine none (fun hx => hg ?_)
        obtain ⟨x', ks', d', e1, e2, _, e3, _⟩ := hx.prop
        rw [hc] at e1; cases e1
        rw [hb] at e2; cases e2
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨⟨checks_iff.mpr hx.compiled, hx.notIgnored⟩, hx.parent⟩, (unbound_iff _ _).mpr e3⟩
    · rename_i hn
      refine none (fun hx => ?_)
      obtain ⟨x', ks', d', e1, e2, e3, _⟩ := hx.prop
      rw [hc] at e1; cases e1
      obtain ⟨a, ha⟩ := (staticKeys_isSome (C := C) ks).mpr (fun q hq' => e3 q (List.mem_append_left _ hq'))
      obtain ⟨b, hb⟩ := (staticKey_isSome (C := C) k).mpr (e3 k (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
      exact hn _ _ _ e2 ha hb

/-- **The ownership warning of a mutation** (state.dev.ownership-mutation, state.dev.ownership-mutation-bound), for an assignment `o.k = v`, `o.k += v`, a logical assignment, or an update `o.k++`, `--o.k` (`Mutates`) with any target, in any context and state: when the expression up to the check, with the
  value `w`, leaves the memory `h1`, the expression has the value `w`, and exactly one `ownership_invalid_mutation` is added if `Owns` holds then, none otherwise. -/
theorem ownership_mutation (hq : Quiet C) {e o : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool) {w : XJ P} {h h1 : H P} {σ σ1 : Nat → SV P}
    (hr : Runs eq (unchecked C used e) h σ w h1 σ1) :
    ∃ h2 σ2, Runs eq (eval C used e) h σ w h2 σ2 ∧ Adds (Owns C eq o k h1 σ1) "ownership_invalid_mutation" h1 h2 := by
  obtain ⟨h2, σ2, r1, r2⟩ := runs_ownCheck (eq := eq) hq o k h1 σ1
  exact ⟨h2, σ2, by rw [eval_mutates hm]; exact hr.bind (r1.bind (Runs.pure _ _ _)), r2⟩

theorem bind_pure_right {α : Type} (m : M P α) : M.bind m (fun w => M.pure w) = m := by
  funext h
  unfold M.bind
  refine Eq.trans ?_ (Pkg04State05.prg_bind_ret (m h))
  congr 1; funext r; cases r <;> rfl

theorem owns_none {e o : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool) (hn : ownCheck C o k = M.pure ()) : eval C used e = unchecked C used e := by
  rw [eval_mutates hm, hn]
  cases hm with
  | assign op v => simp only [unchecked, assignChecked, Pkg06Props06.bind_assoc]; rfl
  | update dec pre =>
    refine Eq.trans ?_ (bind_pure_right _)
    rfl

/-- **A mutation through the rest property has no check** (state.dev.ownership-rest): when the innermost object of the target is the rest property of the pattern (`rest.object.count += 1`), for a chain of any length, the expression is the one without the check: the same
  values, reads, writes and warnings, in every mode and state, whatever the parent passes. -/
theorem ownership_rest {o : Ex P} {x : String} {ks : List (Key P)} {taken : List PKey} (hc : chainOf o = some (x, ks)) (hb : C.binding x = some (.rest taken)) {e : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool) :
    eval C used e = unchecked C used e := by
  refine owns_none hm _ ?_
  unfold ownCheck; rw [hc]; simp only [hb]

/-- With `ownership_rest`: no warning of the mutation itself. -/
theorem ownership_rest_warnings (hq : Quiet C) {o : Ex P} {x : String} {ks : List (Key P)} {taken : List PKey} (hc : chainOf o = some (x, ks)) (hb : C.binding x = some (.rest taken)) (h : H P) (σ : Nat → SV P) (k : Key P) : ¬ Owns C eq o k h σ := by
  intro hx
  obtain ⟨x', ks', d, e1, e2, _⟩ := hx.prop
  rw [hc] at e1; cases e1; rw [hb] at e2; cases e2

/-- **A bound or unset prop** (state.dev.ownership-mutation-bound): when the parent passes the prop with `bind:`, an expression or a function binding, or does not pass it, a mutation of its value has no check, also when every object of the chain is a state proxy. -/
theorem ownership_bound_or_unset {o : Ex P} {x : String} {ks : List (Key P)} {d : Field P} (hc : chainOf o = some (x, ks)) (hb : C.binding x = some (.prop d))
    (ha : (∃ s get set, argOf C.args d.key = some (.bind s get set)) ∨ argOf C.args d.key = none) {e : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool) :
    eval C used e = unchecked C used e := by
  refine owns_none hm _ ?_
  have hu : boundOrUnset C.args d.key = true := by
    rcases ha with ⟨s, g, t, ha⟩ | ha <;> simp [boundOrUnset, ha]
  unfold ownCheck; rw [hc]
  dsimp only
  split
  · rename_i hb' _ _
    rw [hb] at hb'; cases hb'; simp [hu]
  · rfl

/-- **An instance without a parent component** (state.dev.ownership-mutation): one that `mount` or `hydrate` created has no check. -/
theorem ownership_no_parent (hp : C.hasParent = false) {e o : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool) : eval C used e = unchecked C used e := by
  refine owns_none hm _ ?_
  unfold ownCheck
  split
  · rfl
  · split
    · simp [hp]
    · rfl

/-- **The mutated value is not a state proxy** (state.dev.ownership-mutation-bound): when the object that the chain gives, whose property is written, is not a state proxy, for example an instance of a class with state fields, no `ownership_invalid_mutation` is added, whatever
  the values before it in the chain are. -/
theorem ownership_not_proxy (hq : Quiet C) {o : Ex P} {x : String} {ks : List (Key P)} {d : Field P} (hc : chainOf o = some (x, ks)) (hb : C.binding x = some (.prop d)) {e : Ex P} {k : Key P} (hm : Mutates e o k) (used : Bool)
    {w : XJ P} {h h1 : H P} {σ σ1 : Nat → SV P} (hr : Runs eq (unchecked C used e) h σ w h1 σ1)
    {keys : List PKey} {u r : XJ P} {h2 h3 h4 : H P} {σ2 σ3 σ4 : Nat → SV P} (hk : KeyVals C eq ks h1 σ1 keys h2 σ2) (hu : Runs eq (propGet C.args d.key) h2 σ2 u h3 σ3) (hw : Runs eq (walk C.E u keys) h3 σ3 r h4 σ4)
    (hn : isStateProxy C.E r = false) : ∃ h5 σ5, Runs eq (eval C used e) h σ w h5 σ5 ∧ h5.warns = h1.warns := by
  obtain ⟨h5, σ5, r1, r2⟩ := ownership_mutation hq hm used hr
  refine ⟨h5, σ5, r1, r2.2 (fun hx => ?_)⟩
  obtain ⟨x', ks', d', e1, e2, e3, _, keys', h6, σ6, v', h7, σ7, k1, k2, k3⟩ := hx.prop
  rw [hc] at e1; cases e1
  rw [hb] at e2; cases e2
  obtain ⟨m, hm⟩ := (staticKeys_isSome (C := C) ks).mpr (fun q hq' => e3 q (List.mem_append_left _ hq'))
  obtain ⟨f1, f2⟩ := ((staticKeys_vals hm).mpr k1).det ((staticKeys_vals hm).mpr hk)
  cases f1; cases f2
  obtain ⟨f1, f2⟩ := k2.det hu
  cases f1; cases f2
  obtain ⟨z, h8, σ8, k4, k5⟩ := walk_all k3
  obtain ⟨f1, _⟩ := k4.det hw
  cases f1; rw [hn] at k5; cases k5

/-! ### `bind:` directives -/

/-- When a `bind:` directive with the expression `e` warns (state.dev.ownership-binding): compiled code in development mode on the client; no `svelte-ignore` comment lists the code; the instance has a parent component; the innermost object of `e`, which is an identifier or a member
  expression, is a local binding that the pattern declares by name in shorthand form (for a renamed prop it is implementation-defined); the parent passes the prop, without `bind:`; and the value of the whole expression is a state proxy. -/
structure Binds (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (e : Ex P) (h : H P) (σ : Nat → SV P) : Prop where
  compiled : C.E.dev = true ∧ C.client = true ∧ C.svelte = true
  notIgnored : C.ignores.contains "ownership_invalid_binding" = false
  parent : C.hasParent = true
  prop : ∃ x ks d, chainOf e = some (x, ks) ∧ C.binding x = some (.prop d) ∧ d.key = d.name ∧ ∃ a, argOf C.args d.key = some a ∧ ∀ s get set, a ≠ .bind s get set
  value : ∃ v h1 σ1, Runs eq (eval C true e) h σ v h1 σ1 ∧ isStateProxy C.E v = true

theorem runs_bindCheck (hq : Quiet C) (e : Ex P) (h : H P) (σ : Nat → SV P) :
    ∃ h2 σ2, Runs eq (bindCheck C (.expr e)) h σ () h2 σ2 ∧
      (Binds C eq e h σ → ∃ v h1 σ1, Runs eq (eval C true e) h σ v h1 σ1 ∧ h2.warns = h1.warns ++ ["ownership_invalid_binding"]) ∧
      (¬ Binds C eq e h σ → ∃ l, h2.warns = h.warns ++ l ∧ "ownership_invalid_binding" ∉ l) := by
  have none : ∀ (_ : ¬ Binds C eq e h σ), ∃ h2 σ2, Runs eq (M.pure () : M P Unit) h σ () h2 σ2 ∧
      (Binds C eq e h σ → ∃ v h1 σ1, Runs eq (eval C true e) h σ v h1 σ1 ∧ h2.warns = h1.warns ++ ["ownership_invalid_binding"]) ∧
      (¬ Binds C eq e h σ → ∃ l, h2.warns = h.warns ++ l ∧ "ownership_invalid_binding" ∉ l) :=
    fun hn => ⟨h, σ, Runs.pure _ _ _, fun hx => absurd hx hn, fun _ => ⟨[], by simp, by simp⟩⟩
  unfold bindCheck
  dsimp only
  split
  · rename_i hc
    exact none (fun hx => by obtain ⟨x, ks, d, h1, _⟩ := hx.prop; rw [hc] at h1; cases h1)
  · rename_i x ks hc
    split
    · rename_i d hb
      split
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
        obtain ⟨b, h', σ', r1, hi⟩ := runs_attempt (eq := eq) (eval C true e) h σ
        refine ⟨_, _, r1.bind (runs_warnIf _ _ h' σ'), fun hx => ?_, fun hx => ?_⟩
        · obtain ⟨v, h1, σ1, r2, hv⟩ := hx.value
          obtain ⟨e1, e2⟩ := r1.det (runs_attempt_ok r2)
          cases e1; cases e2
          exact ⟨v, _, _, r2, by simp [hv]⟩
        · have hn : b.any (isStateProxy C.E) = false := by
            cases b with
            | none => rfl
            | some v =>
              obtain ⟨h1, σ1, r2⟩ := (hi v).mp rfl
              cases hv : isStateProxy C.E v with
              | false => simp [hv]
              | true => exact absurd ⟨checks_iff.mp hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, ⟨x, ks, d, hc, hb, hg.1.2, (unbound_iff _ _).mp hg.2⟩, v, h1, σ1, r2, hv⟩ hx
          have ha : Allowed C (fun c => c ≠ "ownership_invalid_binding") := ⟨by simp, by simp, by simp, by simp, by simp⟩
          obtain ⟨l, k1, k2⟩ := (Emits.attempt (emits_eval hq ha e true)).run eq σ h
          rw [r1.1] at k1
          exact ⟨l, by simpa [hn, Res.mem] using k1, fun hm => k2 _ hm rfl⟩
      · rename_i hg
        refine none (fun hx => hg ?_)
        obtain ⟨x', ks', d', e1, e2, e3, e4⟩ := hx.prop
        rw [hc] at e1; cases e1
        rw [hb] at e2; cases e2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨⟨checks_iff.mpr hx.compiled, hx.notIgnored⟩, hx.parent⟩, e3⟩, (unbound_iff _ _).mpr e4⟩
    · rename_i hn
      exact none (fun hx => by obtain ⟨x', ks', d', e1, e2, _⟩ := hx.prop; rw [hc] at e1; cases e1; exact hn _ e2)

/-- **The ownership warning of a `bind:` directive** (state.dev.ownership-binding), for every expression, a prop or a member expression, every list of comments before the child component, context and state. The child component gets a binding, and its creation adds exactly one
  `ownership_invalid_binding`, after the warnings of the evaluation of the expression, if `Binds` holds; otherwise it adds none. -/
theorem ownership_binding (hq : Quiet C) (cs : List String) (e : Ex P) (h : H P) (σ : Nat → SV P) :
    ∃ h2 σ2, Runs eq (bindAttribute C cs (.expr e)) h σ (.bind false (eval C true e) (bindSet C e)) h2 σ2 ∧
      (Binds (C.under cs) eq e h σ → ∃ v h1 σ1, Runs eq (eval (C.under cs) true e) h σ v h1 σ1 ∧ h2.warns = h1.warns ++ ["ownership_invalid_binding"]) ∧
      (¬ Binds (C.under cs) eq e h σ → ∃ l, h2.warns = h.warns ++ l ∧ "ownership_invalid_binding" ∉ l) := by
  obtain ⟨h2, σ2, r1, r2, r3⟩ := runs_bindCheck (eq := eq) (C := C.under cs) (hq.scope C.scope _) e h σ
  exact ⟨h2, σ2, r1.bind (Runs.pure _ _ _), r2, r3⟩

/-- **A function binding does not warn** (state.dev.ownership-binding): the creation of the child is the creation of the attribute alone, in every state. -/
theorem ownership_function_binding (cs : List String) (get : M P (XJ P)) (set : XJ P → M P Unit) : bindAttribute C cs (.fns get set) = M.pure (.bind false get set) := rfl

/-- **Every form of `bind:`** (state.dev.ownership-binding): the creation of a child component with a `bind:` directive, an expression or a function binding, always ends, and it emits an `ownership_invalid_binding` exactly if the directive has an expression for which `Binds` holds. -/
theorem ownership_binding_iff (hq : Quiet C) (cs : List String) (b : BindVal P) (h : H P) (σ : Nat → SV P) :
    ∃ a h2 σ2 l, Runs eq (bindAttribute C cs b) h σ a h2 σ2 ∧ h2.warns = h.warns ++ l ∧ ("ownership_invalid_binding" ∈ l ↔ ∃ e, b = .expr e ∧ Binds (C.under cs) eq e h σ) := by
  cases b with
  | fns get set => exact ⟨_, h, σ, [], Runs.pure _ _ _, by simp, by simp⟩
  | expr e =>
    obtain ⟨h2, σ2, r1, r2, r3⟩ := ownership_binding (eq := eq) hq cs e h σ
    by_cases hx : Binds (C.under cs) eq e h σ
    · obtain ⟨v, h1, σ1, r4, r5⟩ := r2 hx
      obtain ⟨l, k1, _⟩ := (emits_eval (S := fun _ => True) (hq.scope C.scope _) ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ e true).run eq σ h
      have k1 : h1.warns = h.warns ++ l := by rw [← k1]; exact congrArg (fun r => r.mem.warns) r4.1.symm
      exact ⟨_, h2, σ2, l ++ ["ownership_invalid_binding"], r1, by rw [r5, k1, List.append_assoc], by simp [hx]⟩
    · obtain ⟨l, k1, k2⟩ := r3 hx
      exact ⟨_, h2, σ2, l, r1, k1, ⟨fun hm => absurd hm k2, fun ⟨e', he, hb⟩ => by cases he; exact absurd hb hx⟩⟩

/-- **Along a chain of components**: the prop that a child received with `bind:` is bound in the child, so neither a mutation of its value there (`ownership_bound_or_unset`) nor a further `bind:` of it warns, whatever its parent is. -/
theorem bound_in_child {e : Ex P} {x : String} {ks : List (Key P)} {d : Field P} (hc : chainOf e = some (x, ks)) (hb : C.binding x = some (.prop d)) {s : Bool} {get : M P (XJ P)} {set : XJ P → M P Unit}
    (ha : argOf C.args d.key = some (.bind s get set)) (h : H P) (σ : Nat → SV P) : ¬ Binds C eq e h σ := by
  intro hx
  obtain ⟨x', ks', d', e1, e2, _, a, e3, e4⟩ := hx.prop
  rw [hc] at e1; cases e1
  rw [hb] at e2; cases e2
  rw [ha] at e3; cases e3; exact e4 _ _ _ rfl

/-! ### `svelte-ignore` comments -/

/-- **An ignored mutation** (state.dev.ownership-ignore): the statement `e;` after comments of which one is a `svelte-ignore` comment that lists `ownership_invalid_mutation` adds no such warning, whatever mutations `e` contains. -/
theorem ignored_statement (hq : Quiet C) {cs : List String} {c : String} {text : List Char} (hc : c ∈ cs) (ht : SvelteStatic.Pkg02Markup05.IgnoreText c text)
    (hl : SvelteStatic.Pkg02Markup05.Listed true text "ownership_invalid_mutation") (e : Ex P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ∃ l, ((exec C [.expr cs e] h).exec eq σ).1.mem.warns = h.warns ++ l ∧ "ownership_invalid_mutation" ∉ l := by
  have ha : Allowed (C.under cs) (fun x => x ≠ "ownership_invalid_mutation") :=
    ⟨by simp, by simp, by simp, by simp, fun _ h => absurd (ignored_contains hc ht hl) (by rw [h]; simp)⟩
  have : Emits (fun x => x ≠ "ownership_invalid_mutation") (exec C [.expr cs e]) := by
    rw [exec]
    refine .bind (emits_eval (hq.scope C.scope _) ha e false) (fun _ => ?_)
    rw [exec]; exact .pure _
  obtain ⟨l, h1, h2⟩ := this.run eq σ h
  exact ⟨l, h1, fun hm => h2 _ hm rfl⟩

/-- **An ignored mutation inside an expression** (state.dev.ownership-ignore): the same for an expression `e` that the comments precede within a larger one, as in `f(/* svelte-ignore ownership_invalid_mutation */ o.k++)`, however its value is used. -/
theorem ignored_expression (hq : Quiet C) {cs : List String} {c : String} {text : List Char} (hc : c ∈ cs) (ht : SvelteStatic.Pkg02Markup05.IgnoreText c text)
    (hl : SvelteStatic.Pkg02Markup05.Listed true text "ownership_invalid_mutation") (e : Ex P) (used : Bool) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    ∃ l, ((eval C used (.comment cs e) h).exec eq σ).1.mem.warns = h.warns ++ l ∧ "ownership_invalid_mutation" ∉ l := by
  rw [eval]; exact ignored_none hq hc ht hl e used eq σ h

/-- **Comments that do not list the code suppress nothing** (state.dev.ownership-ignore, state.dev.ownership-mutation): a mutation that the program does not ignore otherwise warns after them exactly as `Owns` says for the context without them. -/
theorem not_ignored {cs : List String} (hn : "ownership_invalid_mutation" ∉ ignoredBy cs) (o : Ex P) (k : Key P) (h : H P) (σ : Nat → SV P) : Owns (C.under cs) eq o k h σ ↔ Owns C eq o k h σ := by
  have hi : (C.under cs).ignores.contains "ownership_invalid_mutation" = C.ignores.contains "ownership_invalid_mutation" := by
    simp [Ctx.under, List.contains_eq_mem, hn]
  have hk : ∀ {l h σ a h1 σ1}, KeyVals (C.under cs) eq l h σ a h1 σ1 → (∀ q ∈ l, ∀ e, q ≠ .other e) → KeyVals C eq l h σ a h1 σ1 := by
    intro l h σ a h1 σ1 r
    induction r with
    | nil => exact fun _ => .nil
    | @cons k ks _ _ _ _ _ _ _ _ r1 _ ih =>
      intro hs
      refine .cons ?_ (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
      cases k with
      | other e => exact absurd rfl (hs _ List.mem_cons_self e)
      | _ => simp only [evalKey] at r1 ⊢; exact r1
  have hk' : ∀ {l h σ a h1 σ1}, KeyVals C eq l h σ a h1 σ1 → (∀ q ∈ l, ∀ e, q ≠ .other e) → KeyVals (C.under cs) eq l h σ a h1 σ1 := by
    intro l h σ a h1 σ1 r
    induction r with
    | nil => exact fun _ => .nil
    | @cons k ks _ _ _ _ _ _ _ _ r1 _ ih =>
      intro hs
      refine .cons ?_ (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
      cases k with
      | other e => exact absurd rfl (hs _ List.mem_cons_self e)
      | _ => simp only [evalKey] at r1 ⊢; exact r1
  constructor
  · intro w
    obtain ⟨x, ks, d, e1, e2, e3, e4, keys, h1, σ1, v, h2, σ2, r1, r2⟩ := w.prop
    exact ⟨w.compiled, hi ▸ w.notIgnored, w.parent, x, ks, d, e1, e2, e3, e4, keys, h1, σ1, v, h2, σ2, hk r1 (fun q hq => e3 q (List.mem_append_left _ hq)), r2⟩
  · intro w
    obtain ⟨x, ks, d, e1, e2, e3, e4, keys, h1, σ1, v, h2, σ2, r1, r2⟩ := w.prop
    exact ⟨w.compiled, hi.trans w.notIgnored, w.parent, x, ks, d, e1, e2, e3, e4, keys, h1, σ1, v, h2, σ2, hk' r1 (fun q hq => e3 q (List.mem_append_left _ hq)), r2⟩

/-- **An ignored binding** (state.dev.ownership-ignore): when one of the comments before the child component is a `svelte-ignore` comment that lists `ownership_invalid_binding`, its creation adds no such warning. -/
theorem ignored_binding (hq : Quiet C) {cs : List String} {c : String} {text : List Char} (hc : c ∈ cs) (ht : SvelteStatic.Pkg02Markup05.IgnoreText c text)
    (hl : SvelteStatic.Pkg02Markup05.Listed true text "ownership_invalid_binding") (e : Ex P) (h : H P) (σ : Nat → SV P) :
    ∃ h2 σ2 l, Runs eq (bindAttribute C cs (.expr e)) h σ (.bind false (eval C true e) (bindSet C e)) h2 σ2 ∧ h2.warns = h.warns ++ l ∧ "ownership_invalid_binding" ∉ l := by
  obtain ⟨h2, σ2, r1, _, r3⟩ := ownership_binding (eq := eq) hq cs e h σ
  obtain ⟨l, k1, k2⟩ := r3 (fun hx => by have := hx.notIgnored; rw [ignored_contains hc ht hl] at this; cases this)
  exact ⟨h2, σ2, l, r1, k1, k2⟩

end SvelteReactivity.Pkg04State13
