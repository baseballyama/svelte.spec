/-
  Annex D.5 (SvelteStatic), package 03-scoping-07: the effect of `n += e`, `n++` and `n--` on the variable of a
  binding and on a property of the global object (scope.assign.template-runtime, scope.global), `typeof` of
  a resolved reference (scope.expr.evaluation), and which reads of a run read the same variable
  (scope.per-instance).

  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg03Scoping07Assign

namespace SvelteStatic.Pkg03Scoping07

open SvelteCore

section
variable {p : Program} {σ : St} {G : Gen}

/-! ## Assignments to a variable -/

/-- The state `σ''` is `σ'` after a write of `v` to the cell `l`, which was `c`: no other cell and no property of
    the global object is different. -/
def Wrote (σ' σ'' : St) (l : Loc) (c : Cell) (v : Value) : Prop :=
  σ''.heap[l]? = some { c with val := some v } ∧ (∀ l', l' ≠ l → σ''.heap[l']? = σ'.heap[l']?) ∧
    σ''.globals = σ'.globals

theorem writeRef_cell {env : REnv} {n : String} {l : Loc} (hlk : look G env n = .cell l) {c : Cell}
    (hc : σ.heap[l]? = some c) (v : Value) :
    match c.val with
    | none => writeRef G env n v σ = (.err (.js "ReferenceError"), σ)
    | some _ => ∃ σ'', writeRef G env n v σ = (.ok (), σ'') ∧ Wrote σ σ'' l c v := by
  cases hv : c.val with
  | none => simp only [writeRef, hlk, M.bind, cellVal, hc, Option.bind_some, hv]
  | some w =>
    refine ⟨(put l v σ).2, ?_, ?_, fun l' hl' => ?_, rfl⟩
    · simp only [writeRef, hlk, M.bind, cellVal, hc, Option.bind_some, hv, put]
    · simp [put, hc]
    · simp [put, Ne.symm hl']

/-- **scope.assign.template-runtime, `n++`, `++n`, `n--`, `--n`**, wherever they are evaluated: if ResolveBinding
    gives the binding `b` for `n`, the variable of `b` changes from the number `k` to `k + d`, once; no other
    variable and no global property changes; and the value is the new number for the prefix form, and the old
    one for the postfix form. Before the initialization it is a ReferenceError that changes nothing. -/
theorem update_sets (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) (hl : env.locals.lookup n = none) {b : Binding}
    (hb : resolve (frames env.site.chain) n = some b) (f : Nat) (d : Int) (pre : Bool) :
    ∃ l c, σ.heap[l]? = some c ∧ IsVar σ env.site.m b l ∧
      (c.val = none → eval G (f + 1) env (.update n d pre) σ = (.err (.js "ReferenceError"), σ)) ∧
      ∀ k, c.val = some (.lit (.num k)) → ∃ σ'',
        eval G (f + 1) env (.update n d pre) σ = (.ok (.lit (.num (if pre then k + d else k))), σ'') ∧
        Wrote σ σ'' l c (.lit (.num (k + d))) := by
  obtain ⟨l, c, h1, h2, h3, _⟩ := resolved_reference hG g h hn hl hb 0
  refine ⟨l, c, h1, h2, fun hv => ?_, fun k hv => ?_⟩
  · simp only [eval, readRef, h3, M.bind, cellVal, h1, Option.bind_some, hv]
  · have hw := writeRef_cell (σ := { σ with trace := .read env.site n l (.lit (.num k)) :: σ.trace }) h3 h1
      (.lit (.num (k + d)))
    rw [hv] at hw
    obtain ⟨σ'', h4, h5⟩ := hw
    refine ⟨σ'', ?_, h5⟩
    simp only [eval, readRef, h3, M.bind, cellVal, h1, Option.bind_some, hv, record, M.pure, h4]

/-- **scope.assign.template-runtime, `n += e`**, wherever it is evaluated: the variable of the binding of `n` is read,
    then `e` is evaluated, and then the variable gets the sum `w` of the value read before and the value of `e`;
    after the evaluation of `e`, no other variable and no global property changes. -/
theorem compound_sets (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String} {e : Expr}
    (hn : NamesOk p env.site (n :: e.names)) (hl : env.locals.lookup n = none) {b : Binding}
    (hb : resolve (frames env.site.chain) n = some b) (f : Nat) :
    ∃ l c, σ.heap[l]? = some c ∧ IsVar σ env.site.m b l ∧
      (c.val = none → eval G (f + 1) env (.compound n e) σ = (.err (.js "ReferenceError"), σ)) ∧
      ∀ old v w σ', c.val = some old →
        eval G f env e { σ with trace := .read env.site n l old :: σ.trace } = (.ok v, σ') →
        addVals old v = some w →
        ∃ c', σ'.heap[l]? = some c' ∧ IsVar σ' env.site.m b l ∧
          (c'.val ≠ none → ∃ σ'', eval G (f + 1) env (.compound n e) σ = (.ok w, σ'') ∧ Wrote σ' σ'' l c' w) := by
  have hn1 : NamesOk p env.site [n] := hn.sub fun x hx => by
    rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self
  obtain ⟨l, c, h1, h2, h3, _⟩ := resolved_reference hG g h hn1 hl hb 0
  refine ⟨l, c, h1, h2, fun hv => ?_, fun old v w σ' hv he hw => ?_⟩
  · simp only [eval, readRef, h3, M.bind, cellVal, h1, Option.bind_some, hv]
  · have hrd : readRef G env n false σ = (.ok old, { σ with trace := .read env.site n l old :: σ.trace }) := by
      simp only [readRef, h3, M.bind, cellVal, h1, Option.bind_some, hv, record, M.pure]
    obtain ⟨_, g1, e1, _⟩ := tri_readRef hG g h hn1 false
    rw [hrd] at g1 e1
    have ht := (tri_eval hG f).1 _ env e g1 (h.mono e1) (hn.sub fun n hn => List.mem_cons_of_mem _ hn)
    obtain ⟨_, g2, e2, _⟩ := ht
    rw [he] at g2 e2
    obtain ⟨l', c', h4, h5, h6, _⟩ := resolved_reference hG g2 ((h.mono e1).mono e2) hn1 hl hb 0
    rw [h3] at h6; cases h6
    refine ⟨c', h4, h5, fun hne => ?_⟩
    have hwr := writeRef_cell h3 h4 w
    cases hv' : c'.val with
    | none => exact absurd hv' hne
    | some x =>
      rw [hv'] at hwr
      obtain ⟨σ'', h7, h8⟩ := hwr
      exact ⟨σ'', by simp only [eval, M.bind, hrd, he, orFail, hw, M.pure, h7], h8⟩

/-- **scope.expr.evaluation, `typeof n`** of a resolved reference: the type of the current value of its variable, and,
    unlike for a global reference without a property, a ReferenceError before the initialization. -/
theorem resolved_typeof (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) (hl : env.locals.lookup n = none) {b : Binding}
    (hb : resolve (frames env.site.chain) n = some b) (f : Nat) :
    ∃ l c, σ.heap[l]? = some c ∧ IsVar σ env.site.m b l ∧
      (eval G (f + 1) env (.typeof_ n) σ).1 =
        match c.val with
        | some v => .ok (.lit (.str (typeOf v)))
        | none => .err (.js "ReferenceError") := by
  obtain ⟨l, c, h1, h2, h3, _⟩ := resolved_reference hG g h hn hl hb 0
  refine ⟨l, c, h1, h2, ?_⟩
  cases hv : c.val <;> simp only [eval, readRef, h3, M.bind, cellVal, h1, Option.bind_some, hv, record, M.pure]

/-! ## Assignments to a global reference -/

/-- **scope.global, `n++` and `n += e`**: they read the property `n` of the global object, and a missing property is
    a ReferenceError before `e` is evaluated, which creates no property; otherwise the property, and no
    other one and no variable, gets the new value. -/
theorem global_update (hG : Hygienic G p) (g : Good p σ) {env : REnv} (h : EnvOk p σ env) {n : String}
    (hn : NamesOk p env.site [n]) (hl : env.locals.lookup n = none)
    (hb : resolve (frames env.site.chain) n = none) (f : Nat) :
    (σ.globals.lookup n = none → (∀ e, (eval G (f + 1) env (.compound n e) σ).1 = .err (.js "ReferenceError") ∧
        (eval G (f + 1) env (.compound n e) σ).2.globals = σ.globals) ∧
      ∀ d pre, (eval G (f + 1) env (.update n d pre) σ).2.globals = σ.globals) ∧
    (∀ k d pre, σ.globals.lookup n = some (.lit (.num k)) → ∃ σ'',
      eval G (f + 1) env (.update n d pre) σ = (.ok (.lit (.num (if pre then k + d else k))), σ'') ∧
      σ''.globals.lookup n = some (.lit (.num (k + d))) ∧ σ''.heap = σ.heap ∧
      ∀ x, x ≠ n → σ''.globals.lookup x = σ.globals.lookup x) ∧
    ∀ old e v w σ', σ.globals.lookup n = some old →
      eval G f env e { σ with trace := .global env.site n (some old) :: σ.trace } = (.ok v, σ') →
      addVals old v = some w → (σ'.globals.lookup n).isSome = true → ∃ σ'',
        eval G (f + 1) env (.compound n e) σ = (.ok w, σ'') ∧ σ''.globals.lookup n = some w ∧
        σ''.heap = σ'.heap ∧ ∀ x, x ≠ n → σ''.globals.lookup x = σ'.globals.lookup x := by
  have hlk : look G env n = .unresolved := by
    rw [look_user hG g h hn]; unfold look; rw [hl]
    rcases chainLook_resolve (chain_of_env g h) n with ⟨_, _, _, b, _, _, _, _, _, _, hr⟩ | ⟨hr, _⟩
    · rw [hb] at hr; cases hr
    · exact hr
  refine ⟨fun hv => ⟨fun e => ?_, fun d pre => ?_⟩, fun k d pre hv => ?_, fun old e v w σ' hv he hw hs => ?_⟩
  · constructor <;> simp [eval, readRef, hlk, M.bind, get, record, hv, fail]
  · simp [eval, readRef, hlk, M.bind, get, record, hv, fail]
  · refine ⟨{ σ with
        globals := (n, .lit (.num (k + d))) :: σ.globals,
        trace := .global env.site n (some (.lit (.num k))) :: σ.trace }, ?_, by simp, rfl, fun x hx => ?_⟩
    · simp [eval, readRef, writeRef, hlk, M.bind, get, record, hv, M.pure]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hx]
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨{ σ' with globals := (n, w) :: σ'.globals }, ?_, by simp, rfl, fun x hx => ?_⟩
    · simp [eval, readRef, writeRef, hlk, M.bind, get, record, hv, M.pure, he, orFail, hw, hy]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hx]

/-! ## Reads of the same variable -/

/-- A name that no scope but the last one of a chain declares is looked up in the last one. -/
theorem chainLook_last {n : String} {a : Act} : ∀ {pre : List Act}, (∀ x ∈ pre, ActOk σ x) →
    resolve (frames pre) n = none → chainLook noGen (pre ++ [a]) n = chainLook noGen [a] n
  | [], _, _ => rfl
  | x :: pre, h, hr => by
    have h1 : x.frame.lookup n = none ∧ resolve (frames pre) n = none := by
      simp only [frames, List.map_cons, resolve] at hr
      cases hx : x.frame.lookup n with
      | none => rw [hx] at hr; exact ⟨rfl, hr⟩
      | some b => rw [hx] at hr; cases hr
    rw [List.cons_append, chainLook_skip (h x List.mem_cons_self).1 h1.1]
    exact chainLook_last (fun y hy => h y (List.mem_cons_of_mem _ hy)) h1.2

/-- **scope.per-instance, for any two reads of a run**, in one component and of one name, at any two times.
    If both find the binding in the module scope, they read the same variable, in whatever instances they
    are, or in the module script: the bindings of the module scope are created once. If one of them finds
    it in the instance scope or in a scope of the template, and the instances are different, they read
    different variables. -/
theorem run_shared (hn : NoReserved p) (hr : Reached p σ) {s s' : Site} {n : String} {l l' : Loc} {v v' : Value}
    (h : .read s n l v ∈ σ.trace) (h' : .read s' n l' v' ∈ σ.trace) (hm : s.m = s'.m) :
    (resolve (frames s.chain.dropLast) n = none → resolve (frames s'.chain.dropLast) n = none → l = l') ∧
    ((resolve (frames s.chain.dropLast) n).isSome = true → s.inst ≠ s'.inst → l ≠ l') := by
  have g := hr.good hn
  have key : ∀ {s : Site} {l : Loc} {v : Value}, .read s n l v ∈ σ.trace →
      ∃ mod, σ.mods[s.m]? = some mod ∧
        (resolve (frames s.chain.dropLast) n = none → chainLook noGen [mod] n = .cell l) := by
    intro s l v h
    obtain ⟨_, _, ht⟩ := List.append_of_mem h
    obtain ⟨h1, _, h3, _⟩ := trace_event g.trace ht
    have hch := h1.choose_spec.2.2
    obtain ⟨mod, _, h4, h5, _⟩ := owner_of_look g hch h3
    refine ⟨mod, h4, fun hnone => ?_⟩
    have he : s.chain = s.chain.dropLast ++ [mod] := by
      obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp h5
      rw [hy, List.dropLast_concat]
    rw [← h3]
    conv => rhs; rw [he]
    exact (chainLook_last (fun x hx => ((hch.mem g) x (List.dropLast_subset _ hx)).1) hnone).symm
  constructor
  · intro h1 h2
    obtain ⟨mod, h3, h4⟩ := key h
    obtain ⟨mod', h5, h6⟩ := key h'
    rw [hm, h5] at h3; cases h3
    have := (h4 h1).symm.trans (h6 h2)
    cases this; rfl
  · intro h1 hi he
    subst he
    obtain ⟨_, _, ht⟩ := List.append_of_mem h
    obtain ⟨_, _, ht'⟩ := List.append_of_mem h'
    obtain ⟨_, c, _, h2, _, h3⟩ := run_owner hn hr ht
    obtain ⟨_, c', _, h4, _, h5⟩ := run_owner hn hr ht'
    rw [h2] at h4; cases h4
    rw [ite_eq_left h1] at h3
    split at h5
    · exact hi (h3.2.symm.trans h5.2)
    · have h6 := h3.1
      rw [← h3.2, h5.2] at h6
      cases h6

end

end SvelteStatic.Pkg03Scoping07
