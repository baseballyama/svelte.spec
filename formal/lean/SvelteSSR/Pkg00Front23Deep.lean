/-
  Annex D.7 (SvelteSSR), work package 00-front-23: snippets that render themselves (conformance.runtime.client,
  conformance.profile.hydration).

  The meaning of a recursive snippet is defined with fuel (`AppX.fuel`): where the fuel ends, the content is an instance with the
  effect `deepStmt`. `fuel_enough`: if neither the sources of the last flush nor the current ones reach such a place (`Shallow`),
  then every larger fuel gives the same meaning: the same DOM, effects, instances, handlers, and the same flush. So the fuel is
  no limit of the statements about runs, but a bound that the command checks.
-/
import SvelteSSR.Pkg00Front19Writes

namespace SvelteSSR.Pkg00Front23

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19

set_option autoImplicit false

/-- No effect marks the end of the fuel. -/
def NoDeep (xs : List Spec) : Prop := ∀ x ∈ xs, x.l ≠ deepLabel

instance (xs : List Spec) : Decidable (NoDeep xs) := inferInstanceAs (Decidable (∀ x ∈ xs, x.l ≠ deepLabel))

theorem noDeep_append {a b : List Spec} : NoDeep (a ++ b) ↔ NoDeep a ∧ NoDeep b := by
  simp only [NoDeep, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem noDeep_flatMap {α : Type} {xs : List α} {f : α → List Spec} : NoDeep (xs.flatMap f) ↔ ∀ k ∈ xs, NoDeep (f k) := by
  simp only [NoDeep, List.mem_flatMap]
  exact ⟨fun h k hk x hx => h x ⟨k, hk, hx⟩, fun h x ⟨k, hk, hx⟩ => h k hk x hx⟩

/-- Two meanings agree where `x` does not reach the end of the fuel: what depends on the current sources, what depends on those of
    the last flush, and what depends on both. -/
structure Agree (x y : Sem) : Prop where
  now : NoDeep x.effs → x.dom = y.dom ∧ x.effs = y.effs ∧ x.insts = y.insts
  old : NoDeep x.effs0 → x.effs0 = y.effs0 ∧ x.clicks = y.clicks ∧ x.used = y.used
  both : NoDeep x.effs → NoDeep x.effs0 → x.upd = y.upd ∧ x.news = y.news ∧ x.redo = y.redo ∧ x.turns = y.turns

theorem Agree.refl (x : Sem) : Agree x x := ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

variable {rd : Spec → List Dep} {late : Bool} {S0 S : Store}

theorem agree_cons {a b a' b' : Sem} (h1 : Agree a a') (h2 : Agree b b') :
    Agree ((semA rd late S0 S).cons a b) ((semA rd late S0 S).cons a' b') := by
  constructor
  · intro h
    obtain ⟨g1, g2⟩ := noDeep_append.mp h
    simp only [semA, h1.now g1, h2.now g2, and_self]
  · intro h
    obtain ⟨g1, g2⟩ := noDeep_append.mp h
    simp only [semA, h1.old g1, h2.old g2, and_self]
  · intro h h'
    obtain ⟨g1, g2⟩ := noDeep_append.mp h
    obtain ⟨g1', g2'⟩ := noDeep_append.mp h'
    simp only [semA, h1.both g1 g1', h2.both g2 g2', and_self]

theorem agree_el (n : EName) (as : List (String × CE)) (hs : List (Hnd (List CAct))) {r r' : Sem} (h : Agree r r') :
    Agree ((semA rd late S0 S).el n as hs r) ((semA rd late S0 S).el n as hs r') :=
  ⟨fun g => by simp only [semA, h.now g, and_self], fun g => by simp only [semA, h.old g, and_self],
    fun g g' => by simp only [semA, h.both g g', and_self]⟩

theorem agree_comp (L : Path) (env : Env) (ss : List Stmt) {r r' : Sem} (h : Agree r r') :
    Agree ((semA rd late S0 S).comp L env ss r) ((semA rd late S0 S).comp L env ss r') := by
  constructor
  · intro g
    have := (noDeep_append.mp (noDeep_append.mp g).1).2
    simp only [semA, h.now this, and_self]
  · intro g
    have := (noDeep_append.mp (noDeep_append.mp g).1).2
    simp only [semA, h.old this, and_self]
  · intro g g'
    have := (noDeep_append.mp (noDeep_append.mp g).1).2
    have h' := (noDeep_append.mp (noDeep_append.mp g').1).2
    simp only [semA, h.both this h', and_self]

theorem agree_ifb (c : CE) {a b a' b' : Sem} (h1 : Agree a a') (h2 : Agree b b') :
    Agree ((semA rd late S0 S).ifb c a b) ((semA rd late S0 S).ifb c a' b') := by
  cases h0 : (c.eval S0).truthy <;> cases h : (c.eval S).truthy <;> constructor <;>
    simp only [semA, h0, h, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq] <;> intro g
  · simp [h2.now g]
  · simp [h2.old g]
  · intro g'; simp [h2.both g g']
  · simp [h1.now g]
  · simp [h2.old g]
  · intro g'; simp [h1.now g, h2.old g']
  · simp [h2.now g]
  · simp [h1.old g]
  · intro g'; simp [h2.now g, h1.old g']
  · simp [h1.now g]
  · simp [h1.old g]
  · intro g'; simp [h1.both g g']

theorem flat_congr {α β : Type} {xs : List α} {f g : α → List β} (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self, ih fun y hy => h y (.tail _ hy)]

theorem any_congr {α : Type} {xs : List α} {f g : α → Bool} (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.any_cons, List.any_cons, h x List.mem_cons_self, ih fun y hy => h y (.tail _ hy)]

theorem agree_each (keyed : Bool) (e : CE) {f f' : Nat → Sem} (h : ∀ k, Agree (f k) (f' k)) :
    Agree ((semA rd late S0 S).each keyed e f) ((semA rd late S0 S).each keyed e f') := by
  constructor
  · intro g
    have g := noDeep_flatMap.mp g
    simp only [semA]
    exact ⟨flat_congr fun k hk => ((h k).now (g k hk)).1, flat_congr fun k hk => ((h k).now (g k hk)).2.1,
      flat_congr fun k hk => ((h k).now (g k hk)).2.2⟩
  · intro g
    have g := noDeep_flatMap.mp g
    simp only [semA]
    exact ⟨flat_congr fun k hk => ((h k).old (g k hk)).1,
      funext fun up => flat_congr fun k hk => congrFun ((h k).old (g k hk)).2.1 up,
      funext fun x => funext fun j => any_congr fun k hk => congrFun (congrFun ((h k).old (g k hk)).2.2 x) j⟩
  · intro g g'
    have g := noDeep_flatMap.mp g
    have g' := noDeep_flatMap.mp g'
    have hb : ∀ k, k ∈ keysOf keyed (e.eval S) → k ∈ keysOf keyed (e.eval S0) → _ := fun k h1 h2 => (h k).both (g k h1) (g' k h2)
    simp only [semA]
    refine ⟨?_, ?_, ?_, funext fun re => ?_⟩
    · congr 1
      · congr 1
        · exact flat_congr fun k hk => by rw [((h k).now (g k hk)).2.2]
        · exact flat_congr fun k hk => by rw [((h k).old (g' k hk)).1]
      · refine flat_congr fun k hk => ?_
        split
        · rename_i h2; exact (hb k hk h2).1
        · rfl
    · refine flat_congr fun k hk => ?_
      split
      · rename_i h2; exact (hb k hk h2).2.1
      · exact ((h k).now (g k hk)).2.2
    · refine any_congr fun k hk => ?_
      by_cases h1 : k ∈ keysOf keyed (e.eval S)
      · rw [((h k).old (g' k hk)).2.2, (hb k h1 hk).2.2.1]
      · simp [h1]
    · have h1 : ∀ k ∈ keysOf keyed (e.eval S), (if k ∈ keysOf keyed (e.eval S0) then (f k).turns re else fresh (f k).effs) =
          if k ∈ keysOf keyed (e.eval S0) then (f' k).turns re else fresh (f' k).effs := fun k hk => by
        split
        · rename_i h2; rw [(hb k hk h2).2.2.2]
        · rw [((h k).now (g k hk)).2.1]
      split
      · exact flat_congr h1
      · congr 1
        · refine flat_congr fun k hk => ?_
          split
          · rfl
          · rw [((h k).now (g k hk)).2.1]
        · refine flat_congr fun k hk => ?_
          split
          · rename_i h2; rw [(hb k hk h2).2.2.2]
          · rfl

/-- The end of the fuel agrees with everything. -/
theorem agree_deep (L : Path) (env : Env) (r y : Sem) : Agree ((semA rd late S0 S).comp L env [deepStmt] r) y := by
  have h : ∀ xs : List Spec, ¬ NoDeep (scriptEffs true L 0 env [deepStmt] ++ xs ++ scriptEffs false L 0 env [deepStmt]) := by
    intro xs h
    have := (noDeep_append.mp (noDeep_append.mp h).1).1
    revert this
    simp [NoDeep, scriptEffs, deepStmt, specOf]
  exact ⟨fun g => absurd g (h _), fun g => absurd g (h _), fun g _ => absurd g (h _)⟩

/-- Meanings of snippets that agree. -/
def AgreeS (sm sm' : List (List CE → Path → Sem)) : Prop :=
  sm.length = sm'.length ∧ ∀ (i : Nat) (f g : List CE → Path → Sem), sm[i]? = some f → sm'[i]? = some g → ∀ args L, Agree (f args L) (g args L)

theorem AgreeS.snoc {sm sm' : List (List CE → Path → Sem)} (h : AgreeS sm sm') {f g : List CE → Path → Sem}
    (hf : ∀ args L, Agree (f args L) (g args L)) : AgreeS (sm ++ [f]) (sm' ++ [g]) := by
  refine ⟨by simp [h.1], fun i f' g' h1 h2 args L => ?_⟩
  by_cases hi : i < sm.length
  · rw [List.getElem?_append_left hi] at h1
    rw [List.getElem?_append_left (h.1 ▸ hi)] at h2
    exact h.2 i f' g' h1 h2 args L
  · have hl : i = sm.length := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp at this; omega
    subst hl
    rw [h.1] at h2
    simp only [List.getElem?_concat_length, Option.some.injEq] at h1 h2
    subst h1 h2
    exact hf args L

theorem agree_iter {z z' : List CE → Path → Sem} {f f' : (List CE → Path → Sem) → List CE → Path → Sem}
    (hz : ∀ args L y, Agree (z args L) y)
    (hf : ∀ g g' : List CE → Path → Sem, (∀ args L, Agree (g args L) (g' args L)) → ∀ args L, Agree (f g args L) (f' g' args L)) :
    ∀ (k n : Nat), k ≤ n → ∀ args L, Agree (iter z f k args L) (iter z' f' n args L)
  | 0, _, _, args, L => hz args L _
  | k + 1, 0, h, _, _ => absurd h (by omega)
  | k + 1, n + 1, h, args, L => hf _ _ (agree_iter hz hf k n (by omega)) args L

mutual
/-- More fuel gives a meaning that agrees. -/
theorem deeper {k n : Nat} (hk : k ≤ n) : ∀ (t : Sx) (L : Path) (env : Env) (sm sm' : List (List CE → Path → Sem)), AgreeS sm sm' →
    Agree (t.sem k (semA rd late S0 S) L env sm) (t.sem n (semA rd late S0 S) L env sm')
  | .text _, _, _, _, _, _ | .html .., _, _, _, _, _ => by simp only [Sx.sem]; exact .refl _
  | .el tag as click hooks kids, L, env, sm, sm', h => by
    simp only [Sx.sem]
    split
    · exact agree_el _ _ _ (deeperL hk kids _ _ _ _ _ h)
    · exact agree_comp _ _ _ (agree_cons (agree_el _ _ _ (deeperL hk kids _ _ _ _ _ h)) (.refl _))
  | .dyn ns e as click hooks kids, L, env, sm, sm', h => by
    simp only [Sx.sem]
    exact agree_each _ _ fun k => agree_cons (.refl _) (agree_cons (agree_el _ _ _ (deeperL hk kids _ _ _ _ _ h)) (.refl _))
  | .ifb c a b, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact agree_ifb _ (deeperL hk a _ _ _ _ _ h) (deeperL hk b _ _ _ _ _ h)
  | .each keyed c body, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact agree_each _ _ fun k => deeperL hk body _ _ _ _ _ h
  | .key e body, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact agree_each _ _ fun k => deeperL hk body _ _ _ _ _ h
  | .const e rest, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact agree_comp _ _ _ (deeperL hk rest _ _ _ _ _ h)
  | .snippet n' body rest, L, env, sm, sm', h => by
    simp only [Sx.sem]
    exact agree_comp _ _ _ (deeperL hk rest _ _ _ _ _ (h.snoc fun args L' => agree_comp _ _ _ (deeperL hk body _ _ _ _ _ h)))
  | .srec n' body rest, L, env, sm, sm', h => by
    simp only [Sx.sem]
    refine agree_comp _ _ _ (deeperL hk rest _ _ _ _ _ (h.snoc fun args L' => ?_))
    refine agree_iter (fun args L y => ?_) (fun g g' hg args L => ?_) k n hk args L'
    · exact agree_deep _ _ _ _
    · exact agree_comp _ _ _ (deeperL hk body _ _ _ _ _ (h.snoc hg))
  | .render i args, L, env, sm, sm', h => by
    simp only [Sx.sem]
    cases h1 : sm[i]? with
    | none =>
      have : sm'[i]? = none := by have := h.1; rw [List.getElem?_eq_none_iff] at h1 ⊢; omega
      rw [this]; exact .refl _
    | some f =>
      have hi := (List.getElem?_eq_some_iff.mp h1).1
      have hg : sm'[i]? = some (sm'[i]'(h.1 ▸ hi)) := List.getElem?_eq_getElem _
      rw [hg]; exact h.2 i f _ h1 hg _ _
  | .boundary kids, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact agree_comp _ _ _ (deeperL hk kids _ _ _ _ _ h)
  | .comp props script body, L, env, sm, sm', h => by
    simp only [Sx.sem]; exact agree_comp _ _ _ (deeperL hk body _ _ _ _ _ h)

/-- `deeper` for a fragment. -/
theorem deeperL {k n : Nat} (hk : k ≤ n) : ∀ (ts : List Sx) (L : Path) (i : Nat) (env : Env) (sm sm' : List (List CE → Path → Sem)),
    AgreeS sm sm' → Agree (semL k (semA rd late S0 S) ts L i env sm) (semL n (semA rd late S0 S) ts L i env sm')
  | [], _, _, _, _, _, _ => by simp only [semL]; exact .refl _
  | t :: ts, L, i, env, sm, sm', h => by
    simp only [semL]; exact agree_cons (deeper hk t _ _ _ _ h) (deeperL hk ts _ _ _ _ _ h)
end

/-- The component does not reach the end of its fuel for the sources `S`. The command checks this for the sources that `mount`
    and every flush leave. -/
def Shallow (p : AppX) (S : Store) : Prop := NoDeep (effs S p.lower.tm [] [])

instance (p : AppX) (S : Store) : Decidable (Shallow p S) := inferInstanceAs (Decidable (NoDeep _))

/-- `fuel_enough` whatever the effects read at their last runs. -/
theorem sem_enough (p : AppX) {n : Nat} (hn : p.fuel ≤ n) (rd : Spec → List Dep) (late : Bool) {S0 S : Store} (h0 : Shallow p S0)
    (h : Shallow p S) : AppX.sem (semA rd late S0 S) { p with fuel := n } = p.sem (semA rd late S0 S) := by
  have ha : Agree (p.sem (semA rd late S0 S)) (AppX.sem (semA rd late S0 S) { p with fuel := n }) := by
    unfold AppX.sem
    exact agree_comp _ _ _ (deeperL hn p.body _ _ _ _ _ ⟨rfl, by simp⟩)
  have g : NoDeep (p.sem (semA rd late S0 S)).effs := by rw [← app_ok, semA_ok]; exact h
  have g0 : NoDeep (p.sem (semA rd late S0 S)).effs0 := by rw [← app_ok, semA_ok]; exact h0
  obtain ⟨a1, a2, a3⟩ := ha.now g
  obtain ⟨b1, b2, b3⟩ := ha.old g0
  obtain ⟨c1, c2, c3, c4⟩ := ha.both g g0
  generalize p.sem (semA rd late S0 S) = x at *
  generalize AppX.sem (semA rd late S0 S) _ = y at *
  cases x; cases y
  simp only at a1 a2 a3 b1 b2 b3 c1 c2 c3 c4
  subst a1 a2 a3 b1 b2 b3 c1 c2 c3 c4
  rfl

/-- `sem_enough` for what depends only on the sources of the last flush. -/
theorem sem_old (p : AppX) {n : Nat} (hn : p.fuel ≤ n) (rd : Spec → List Dep) (late : Bool) {S0 : Store} (S : Store)
    (h0 : Shallow p S0) : (AppX.sem (semA rd late S0 S) { p with fuel := n }).effs0 = (p.sem (semA rd late S0 S)).effs0 ∧
      (AppX.sem (semA rd late S0 S) { p with fuel := n }).clicks = (p.sem (semA rd late S0 S)).clicks := by
  have ha : Agree (p.sem (semA rd late S0 S)) (AppX.sem (semA rd late S0 S) { p with fuel := n }) := by
    unfold AppX.sem
    exact agree_comp _ _ _ (deeperL hn p.body _ _ _ _ _ ⟨rfl, by simp⟩)
  have g0 : NoDeep (p.sem (semA rd late S0 S)).effs0 := by rw [← app_ok, semA_ok]; exact h0
  exact ⟨(ha.old g0).1.symm, (ha.old g0).2.1.symm⟩

/-- **The fuel does not matter where it is enough** (snippet.scope.recursion): if a component does not reach the end of its fuel for the
    sources of the last flush and the current ones, then with any larger fuel it means the same: the DOM, the effects, the instances
    and the handlers, and what the flush does. -/
theorem fuel_enough (p : AppX) {n : Nat} (hn : p.fuel ≤ n) (late : Bool) {S0 S : Store} (h0 : Shallow p S0) (h : Shallow p S) :
    AppX.at { p with fuel := n } late S0 S = p.at late S0 S :=
  sem_enough p hn _ late h0 h

theorem fuel_shallow (p : AppX) {n : Nat} (hn : p.fuel ≤ n) {S : Store} (h : Shallow p S) : Shallow { p with fuel := n } S := by
  have := congrArg Sem.effs (fuel_enough p hn false h h)
  rw [app_sem, app_sem] at this
  unfold Shallow
  simp only at this
  rw [this]; exact h

/-- `fuel_enough` for a run without writing effects: if the fuel is enough for all sources, larger fuel has the same runs. -/
theorem fuel_runs (p : AppX) {n : Nat} (hn : p.fuel ≤ n) (hs : ∀ S, Shallow p S) {d : Option (Bool × Store)} {S : Store}
    {ops : List Op} {tr : List (List Ev × List (DNode Unit))} (h : RunsX p d S ops tr) : RunsX { p with fuel := n } d S ops tr := by
  have hv : ∀ S, AppX.view { p with fuel := n } S = p.view S := fun S => by simp only [AppX.view, fuel_enough p hn _ (hs _) (hs _)]
  induction h with
  | nil => exact .nil
  | event ho hr _ ih => rw [← hv]; exact .event ho (by rw [fuel_enough p hn _ (hs _) (hs _)]; exact hr) ih
  | write _ ih => rw [← hv]; exact .write ih
  | flush hf _ ih =>
    rw [← hv]
    refine .flush ⟨?_, ?_, ?_⟩ ih
    · rw [fuel_enough p hn _ (hs _) (hs _)]; exact hf.init
    · rw [fuel_enough p hn _ (hs _) (hs _)]; exact hf.frame
    · rw [fuel_enough p hn _ (hs _) (hs _), fuel_enough p hn _ (hs _) (hs _), hv]; exact hf.evs
  | none _ ih => rw [← hv]; exact .none ih
  | @unmount late S0 S ops tr _ ih =>
    rw [show (p.at late S0 S).effs0 = (AppX.at { p with fuel := n } late S0 S).effs0 by rw [fuel_enough p hn _ (hs _) (hs _)]]
    exact .unmount ih
  | goneWrite _ ih => exact .goneWrite ih
  | gone ho _ ih => exact .gone ho ih

end SvelteSSR.Pkg00Front23
