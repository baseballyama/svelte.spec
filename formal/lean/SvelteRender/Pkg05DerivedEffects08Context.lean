/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: the component context of the function of a
  derived (derived.component-context), on the machine of package 15-components-07.
-/
import SvelteRender.Pkg15Components07Reqs

namespace SvelteRender.Pkg05DerivedEffects08

set_option autoImplicit false

open SvelteRender.Pkg15Components06 (Lit canon)
open SvelteRender.Comp (cget)
open SvelteRender.Pkg15Components07

/-- `s` is a state in which code comes to `$derived` or `$derived.by` while `c` is the current component
    context: the variable `d` gets a derived with the function `fn`. Its number is `s.rs.length`.
    `Creates.of_init`: this is so for the code of the instance script and of the template of `c`, with the
    functions and constructors that it calls; `Creates.of_reaction`: and for the function of an effect or of a
    derived that has the context `c`, such as a `$effect.pre` that runs during the initialization. -/
structure Creates (cfg : Cfg) (s : St) (c d : Nat) (fn : List Stmt) (e : Pkg15Components07.Env) : Prop where
  reach : Pkg15Components07.Reach cfg s
  code : ∃ k, s.code = .stmt (.derived d fn) e :: k
  cur : s.x.cur = some c

/-- Code of the initialization of `c` (sec-instantiatecomponent) creates the derived. -/
theorem Creates.of_init {cfg : Cfg} {s : St} {c d : Nat} {fn : List Stmt} {e : Pkg15Components07.Env}
    (hr : Pkg15Components07.Reach cfg s) (hk : ∃ k, s.code = .stmt (.derived d fn) e :: k)
    (hi : act s.code = some (.init c)) : Creates cfg s c d fn e :=
  ⟨hr, hk, by rw [current hr, hi]; rfl⟩

/-- A run of a reaction whose context is `c` creates the derived: for example the function of a `$effect.pre`
    during the initialization of `c`. -/
theorem Creates.of_reaction {cfg : Cfg} {s : St} {c d r : Nat} {fn : List Stmt} {e : Pkg15Components07.Env}
    (hr : Pkg15Components07.Reach cfg s) (hk : ∃ k, s.code = .stmt (.derived d fn) e :: k)
    (hi : act s.code = some (.react r)) (hc : (s.rs[r]?).bind (·.ctx) = some c) : Creates cfg s c d fn e :=
  ⟨hr, hk, by rw [current hr, hi]; exact hc⟩

theorem Creates.rs {cfg : Cfg} {s : St} {c d : Nat} {fn : List Stmt} {e : Pkg15Components07.Env} (h : Creates cfg s c d fn e) :
    (step cfg s).rs = s.rs ++ [⟨.derived, some c, [⟨fn, e⟩], s.eff, true, [], false, true, [], false, 0⟩] ∧
      (step cfg s).vars = (d, s.rs.length) :: s.vars := by
  obtain ⟨k, hk⟩ := h.code
  simp only [step, hk, exec, create, h.cur, and_self]

/-- **The function of a derived is called with the context of the component that created it, whenever it is
    evaluated** (derived.component-context, sec-updatereaction step 4). Whatever the execution does after the
    creation (`Later`: the rest of the initialization, flushes, event handlers, other components, `unmount`),
    each time that UpdateReaction starts the derived, the first time or later, the code that runs next is
    its function, and the current component context is `c`. -/
theorem derived_start {cfg : Cfg} {s t : St} {c d : Nat} {fn : List Stmt} {e : Pkg15Components07.Env} (h : Creates cfg s c d fn e)
    (ht : Later cfg (step cfg s) t) {k : List Instr} (hk : t.code = .start s.rs.length :: k) :
    (step cfg t).x.cur = some c ∧ act (step cfg t).code = some (.react s.rs.length) ∧
      (step cfg t).code = stmts fn e ++ .endRun s.rs.length t.x.cur t.run t.eff :: k := by
  have hR : (step cfg s).rs[s.rs.length]? = some ⟨.derived, some c, [⟨fn, e⟩], s.eff, true, [], false, true, [], false, 0⟩ := by
    rw [h.rs.1]; simp
  obtain ⟨R', h1, h2⟩ := (grow_later (.step h.reach) ht).rs _ _ hR
  simp only [Reac.fixed, Prod.mk.injEq] at h2
  obtain ⟨_, h3, h4, _, _⟩ := h2
  have hs : (step cfg t).x.cur = some c ∧
      (step cfg t).code = stmts fn e ++ .endRun s.rs.length t.x.cur t.run t.eff :: k := by
    simp only [step, hk, h1, h3, h4, bodies, List.flatMap_cons, List.flatMap_nil, List.append_nil, and_self]
  refine ⟨hs.1, ?_, hs.2⟩
  rw [hs.2]
  have : ∀ (as : List Stmt) (l : List Instr), act (stmts as e ++ l) = act l := by
    intro as l; induction as with
    | nil => rfl
    | cons a as ih => exact ih
  rw [this]; rfl

/-- **The context functions work in the function of a derived of a component** (derived.component-context):
    whenever the code that runs is part of a run of the derived, `c` is the current component context, and
    `getContext`, `hasContext` and `getAllContexts` read the context map of `c`: they never throw
    `lifecycle_outside_component`. -/
theorem derived_context {cfg : Cfg} {s t : St} {c d : Nat} {fn : List Stmt} {e : Pkg15Components07.Env} (h : Creates cfg s c d fn e)
    (ht : Later cfg (step cfg s) t) (ha : act t.code = some (.react s.rs.length)) (k : Lit) :
    t.x.cur = some c ∧
      (query t.x (.get k)).2 = .val ((cget (canon k.val) (Pkg15Components06.mapOf t.x.recs c)).getD .undef) ∧
      (query t.x (.has k)).2 = .val (.bool (cget (canon k.val) (Pkg15Components06.mapOf t.x.recs c)).isSome) ∧
      (query t.x .all).2 = .map (Pkg15Components06.mapOf t.x.recs c) := by
  have hr : s.rs.length < (step cfg s).rs.length := by rw [h.rs.1]; simp
  exact ⟨(reaction_context h.reach (Nat.le_refl _) hr ht ha).trans h.cur,
    in_reaction_map h.reach h.cur (Nat.le_refl _) hr ht ha k⟩

/-- **A derived that is evaluated for the first time in an event handler** (derived.component-context): the
    code of the handler, which has no component context (`t.x.cur` is none), reads the variable `d`. If the
    derived has not run, then after four steps its function runs with the context `c`: Get finds it dirty
    (sec-get step 3), and UpdateReaction calls the function. After the function the handler continues without
    a context (`endRun`). -/
theorem derived_first_read {cfg : Cfg} {s t : St} {c d : Nat} {fn : List Stmt} {e e' : Pkg15Components07.Env}
    (h : Creates cfg s c d fn e) (ht : Later cfg (step cfg s) t) {k : List Instr}
    (hk : t.code = .stmt (.use d) e' :: k) (hv : t.vars.lookup d = some s.rs.length) {R : Reac}
    (hR : t.rs[s.rs.length]? = some R) (halive : R.alive = true) (hran : R.ran = false)
    (htear : R.teardowns = []) (hkids : victims t s.rs.length = []) :
    let u := step cfg (step cfg (step cfg (step cfg (step cfg t))))
    u.x.cur = some c ∧
      u.code = stmts fn e ++ .endRun s.rs.length t.x.cur t.run t.eff :: .dep s.rs.length :: k := by
  have e1 : step cfg t = { t with code := .refresh s.rs.length :: .dep s.rs.length :: k } := by
    simp only [step, hk, exec, hv]
  have e2 : step cfg (step cfg t) =
      { t with code := .tears s.rs.length :: .start s.rs.length :: .dep s.rs.length :: k } := by
    have hb : begin { t with code := .refresh s.rs.length :: .dep s.rs.length :: k } s.rs.length =
        [.tears s.rs.length, .start s.rs.length] := by
      have : victims { t with code := .refresh s.rs.length :: .dep s.rs.length :: k } s.rs.length =
          victims t s.rs.length := rfl
      simp only [begin, this, hkids, List.filter_nil, List.map_nil, List.nil_append]
    rw [e1]
    simp only [step, hR, halive, hran, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.true_or, hb, List.cons_append, List.nil_append]
  have e4 : ∃ rs', step cfg (step cfg (step cfg (step cfg t))) =
      { t with rs := rs', run := t.run, code := .start s.rs.length :: .dep s.rs.length :: k } := by
    rw [e2]
    simp only [step, hR, htear, bodies, List.flatMap_nil, List.nil_append]
    exact ⟨_, rfl⟩
  obtain ⟨rs', e4⟩ := e4
  have hl : Later cfg (step cfg s) (step cfg (step cfg (step cfg (step cfg t)))) := .step (.step (.step (.step ht)))
  have := derived_start h hl (k := .dep s.rs.length :: k) (by rw [e4])
  intro u
  refine ⟨this.1, this.2.2.trans ?_⟩
  rw [e4]

end SvelteRender.Pkg05DerivedEffects08
