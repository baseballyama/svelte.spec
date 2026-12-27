/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: assignments, clicks, and the values that a component shows.

  * `Now`: the value of a name, defined from the declarators alone: a variable has its value, and a derived the value of
    its initializer for the current values of the names that the evaluation reads. It says nothing about versions, or
    about what a derived keeps;
  * `now_of_clean`: a clean cell has this value; `now_unique`: there is only one, unless a plain variable was assigned;
  * `Inv`, `session_inv`: after the mount and every click the instance is up to date.
-/
import SvelteRender.Pkg10TemplateTags12Create

namespace SvelteRender.Pkg10TemplateTags12

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat askQ evalE bindP out asks nullish truthy toText typeError
  referenceError strictEq)

set_option autoImplicit false

/-! ## The current values -/

/-- The name `x` of the cell `c` is a variable without a rune to which a handler has assigned (decl.let-plain). -/
def Assigned (s : Store) (c : Nat) (x : String) : Prop := ∃ sl, s.cells[c]? = some (.var false sl) ∧ sl.ver x ≠ 0

/-- `v` is the value of the name `x` of the cell `c` in the store `s`. The value of a name of a derived is what
    BindingInitialization of its pattern gives to the name, for the value of its initializer, where every name that the
    evaluation reads has its current value (decl.derived); only what it read of a plain variable to which a handler has
    assigned since is an earlier value (decl.let-plain). -/
inductive Now (s : Store) : Nat → String → Val → Prop
  | var {c : Nat} {x : String} {g : Bool} {sl : Slots} {v : Val} : s.cells[c]? = some (.var g sl) →
      sl.vals.lookup x = some v → Now s c x v
  | derived {c : Nat} {x : String} {a : Cell} {d : Dcl} {env : Scope} {v : Val} {V : Vals} {A : Answers} {cf : String → Nat}
      {w : String → Val} : s.cells[c]? = some a → a.IsComp d env → out A d.prog = .ok V → V.lookup x = some v →
      (∀ q ∈ asks A d.prog, ∃ y, q = .glob y) →
      (∀ y, .glob y ∈ asks A d.prog → env.lookup y = some (cf y) ∧ A (.glob y) = .ok (w y)) →
      (∀ y, .glob y ∈ asks A d.prog → ¬ Assigned s (cf y) y → Now s (cf y) y (w y)) → Now s c x v

/-- `a` is the result of the evaluation of `p` in the scope `env` for the current values of the names that it reads
    (`Now`). -/
def Gives (s : Store) (env : Scope) {α : Type} (p : P α) (a : α) : Prop :=
  ∃ A : Answers, out A p = .ok a ∧ ∀ q ∈ asks A p, ∃ y c w, q = .glob y ∧ env.lookup y = some c ∧ A q = .ok w ∧
    (¬ Assigned s c y → Now s c y w)

/-- The recorded read of an up-to-date result has the current value. -/
theorem read_now {s : Store} {n : Nat} (ih : ∀ c, Clean s n c → ∀ x v, (s.slots c).vals.lookup x = some v → Now s c x v)
    {d : Dep} (p : Past s d) (f : d.rd.sig = true → Clean s n d.cell ∧ s.ver d.cell d.name = d.rd.ver) :
    ¬ Assigned s d.cell d.name → Now s d.cell d.name d.rd.val := by
  intro h
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := p
  have hs : s.slots d.cell = a.slots := by unfold Store.slots; rw [h1]
  cases hsig : d.rd.sig with
  | true =>
    obtain ⟨k1, k2⟩ := f hsig
    unfold Store.ver at k2; rw [h1] at k2
    exact ih _ k1 _ _ (by rw [hs]; exact h5 k2.symm)
  | false =>
    rw [hsig] at h3
    cases a with
    | uninit => exact absurd rfl h2
    | comp _ _ _ _ => cases h3
    | var g sl =>
      cases h3
      have hv : sl.ver d.name = 0 := Decidable.byContradiction fun hv => h ⟨sl, h1, hv⟩
      simp only [Cell.slots] at h4 h5
      exact .var h1 (h5 (by omega))

/-- **A clean cell has the current values** (decl.derived). -/
theorem now_of_clean {s : Store} (g : Good s) : ∀ (n c : Nat), Clean s n c → ∀ x v,
    (s.slots c).vals.lookup x = some v → Now s c x v
  | 0, _, h, _, _, _ => h.elim
  | n + 1, c, h, x, v, hx => by
    unfold Clean at h
    split at h
    · next g' sl e =>
      have : s.slots c = sl := by unfold Store.slots; rw [e]; rfl
      rw [this] at hx
      exact .var e hx
    · next d env sl ds e =>
      have hs : s.slots c = sl := by unfold Store.slots; rw [e]; rfl
      rw [hs] at hx
      obtain ⟨A, h1, h2, h3⟩ := g.memo c d env sl ds e
      have pick : ∀ y, .glob y ∈ asks A d.prog → ∃ d' ∈ ds, d'.name = y := fun y hy => by
        rw [h2] at hy
        obtain ⟨d', k1, k2⟩ := List.mem_map.1 hy
        cases k2; exact ⟨d', k1, rfl⟩
      refine .derived (cf := fun y => (env.lookup y).getD 0)
        (w := fun y => match A (.glob y) with | .ok v => v | .error v => v) e ⟨_, _, rfl⟩ h1 hx (fun q hq => ?_) (fun y hy => ?_)
        (fun y hy hn => ?_)
      · rw [h2] at hq
        obtain ⟨d', _, rfl⟩ := List.mem_map.1 hq
        exact ⟨_, rfl⟩
      · obtain ⟨d', k1, rfl⟩ := pick y hy
        obtain ⟨q1, q2, _⟩ := h3 d' k1
        rw [q1, q2]; exact ⟨rfl, rfl⟩
      · obtain ⟨d', k1, rfl⟩ := pick y hy
        obtain ⟨q1, q2, q3⟩ := h3 d' k1
        rw [q1] at hn
        rw [q1, q2]
        exact read_now (now_of_clean g n) q3 (h d' k1) hn
    · exact h.elim

/-- An up-to-date result is the result for the current values. -/
theorem Eff.gives {C : Cfg} {s : Store} (g : Good s) {env : Scope} {α : Type} {p : P α} {ds : List Dep} {a : α}
    (h : Eff C true s env p ds a) : Gives s env p a := by
  obtain ⟨⟨A, h1, h2, h3⟩, h4⟩ := h
  refine ⟨A, h1, fun q hy => ?_⟩
  rw [h2] at hy
  obtain ⟨d, k1, rfl⟩ := List.mem_map.1 hy
  obtain ⟨q1, q2, q3⟩ := h3 d k1
  exact ⟨d.name, d.cell, d.rd.val, rfl, q1, q2, read_now (now_of_clean g _) q3 (h4 rfl d k1)⟩

theorem out_agree {α : Type} {A B : Answers} : ∀ {p : P α}, (∀ q ∈ asks A p, q ∈ asks B p → A q = B q) →
    out A p = out B p ∧ asks A p = asks B p
  | .ret _, _ => ⟨rfl, rfl⟩
  | .throw _, _ => ⟨rfl, rfl⟩
  | .note _ k, h => by
    have := out_agree (p := k) h
    exact ⟨this.1, this.2⟩
  | .ask q k, h => by
    have e := h q (by simp [asks]) (by simp [asks])
    simp only [out, asks, ← e]
    cases ha : A q with
    | error _ => exact ⟨rfl, rfl⟩
    | ok v =>
      have := out_agree (p := k v) (fun q' h1 h2 => h q' (by simp only [asks, ha]; exact List.mem_cons_of_mem _ h1)
        (by simp only [asks, ← e, ha]; exact List.mem_cons_of_mem _ h2))
      exact ⟨this.1, congrArg (q :: ·) this.2⟩

/-- **There is one current value** (decl.derived), if no handler has assigned to a variable without a rune. -/
theorem now_unique {s : Store} (hp : ∀ c x, ¬ Assigned s c x) {c : Nat} {x : String} {v v' : Val} (h : Now s c x v)
    (h' : Now s c x v') : v = v' := by
  induction h generalizing v' with
  | var h1 h2 =>
    cases h' with
    | var k1 k2 => rw [h1] at k1; cases k1; rw [h2] at k2; cases k2; rfl
    | derived k1 k2 _ _ _ _ _ => obtain ⟨_, _, rfl⟩ := k2; rw [h1] at k1; cases k1
  | @derived c x a d env v V A cf w h1 h2 h3 h4 h0 h5 h6 ih =>
    cases h' with
    | var k1 k2 => obtain ⟨_, _, rfl⟩ := h2; rw [h1] at k1; cases k1
    | @derived _ _ a' d' env' _ V' A' cf' w' k1 k2 k3 k4 k0 k5 k6 =>
      rw [h1] at k1; cases k1
      obtain ⟨_, _, rfl⟩ := h2
      obtain ⟨_, _, e⟩ := k2
      cases e
      have := out_agree (A := A) (B := A') (p := d.prog) (fun q q1 q2 => by
        obtain ⟨y, rfl⟩ := h0 q q1
        obtain ⟨m1, m2⟩ := h5 y q1
        obtain ⟨n1, n2⟩ := k5 y q2
        rw [m1] at n1
        have e : cf y = cf' y := Option.some.inj n1
        rw [m2, n2, ih y q1 (hp _ _) (by rw [e]; exact k6 y q2 (hp _ _))])
      rw [h3, k3] at this
      cases this.1
      rw [h4] at k4; cases k4; rfl

/-- The result of an evaluation for the current values is unique, too. -/
theorem gives_unique {s : Store} (hp : ∀ c x, ¬ Assigned s c x) {env : Scope} {α : Type} {p : P α} {a a' : α}
    (h : Gives s env p a) (h' : Gives s env p a') : a = a' := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨B, k1, k2⟩ := h'
  have := out_agree (A := A) (B := B) (p := p) (fun q q1 q2 => by
    obtain ⟨y, c, w, rfl, m1, m2, m3⟩ := h2 q q1
    obtain ⟨y', c', w', e, n1, n2, n3⟩ := k2 _ q2
    cases e
    rw [m1] at n1; cases n1
    rw [m2, n2, now_unique hp (m3 (hp _ _)) (n3 (hp _ _))])
  rw [h1, k1] at this
  cases this.1; rfl

/-! ## Assignments -/

theorem lookup_replace (x : String) (v : Val) : ∀ (V : Vals) (y : String),
    (V.map fun e => if e.1 = x then (x, v) else e).lookup y =
      if y = x then (V.lookup y).map (fun _ => v) else V.lookup y
  | [], y => by simp
  | (k, w) :: V, y => by
    have ih := lookup_replace x v V y
    simp only [List.map_cons, List.lookup_cons]
    by_cases hk : k = x
    · subst hk
      simp only [ite_true]
      by_cases hy : y = k
      · subst hy; simp
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 hy, ih, hy, ite_false]
    · simp only [hk, ite_false]
      by_cases hy : y = k
      · subst hy; simp [hk]
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 hy, ih]

/-- What an assignment does: nothing, or a variable gets the value with a new version. -/
theorem write_cases (c : Nat) (x : String) (v : Val) (s : Store) :
    (write c x v s).2 = s ∨ ∃ g sl w, s.cells[c]? = some (.var g sl) ∧ sl.vals.lookup x = some w ∧
      (write c x v s).2 = s.put c (.var g ⟨sl.vals.map (fun e => if e.1 = x then (x, v) else e),
        fun y => if y = x then sl.ver y + 1 else sl.ver y⟩) [] := by
  unfold write
  split
  · next g sl h =>
    split
    · next w hw =>
      split
      · exact .inl rfl
      · exact .inr ⟨g, sl, w, h, hw, rfl⟩
    · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

/-- **An assignment changes the variable** (decl.state, decl.let-plain): afterwards it has the new value. -/
theorem write_value {c : Nat} {x : String} {v w : Val} {g : Bool} {sl : Slots} {s : Store}
    (h : s.cells[c]? = some (.var g sl)) (hx : sl.vals.lookup x = some w) :
    (write c x v s).1 = .ok () ∧ ∃ sl', (write c x v s).2.cells[c]? = some (.var g sl') ∧
      sl'.vals.lookup x = some v := by
  unfold write
  simp only [h, hx]
  split
  · next e =>
    simp only [Bool.and_eq_true] at e
    exact ⟨rfl, sl, h, by rw [hx, strictEq_eq e.2]⟩
  · refine ⟨rfl, _, by rw [put_get (lt_of_get h), ite_eq_left rfl], ?_⟩
    simp only
    rw [lookup_replace, hx]; simp

theorem write_evo (c : Nat) (x : String) (v : Val) (s : Store) : Evo s (write c x v s).2 := by
  rcases write_cases c x v s with h | ⟨g, sl, w, h1, h2, h⟩
  · rw [h]; exact .refl s
  · rw [h]
    intro c' a ha
    rw [put_get (lt_of_get h1)]
    split
    · next e =>
      subst e
      rw [h1] at ha; cases ha
      refine ⟨_, rfl, fun _ => ⟨by simp, rfl, fun _ => ⟨_, _, rfl⟩, ?_, fun y => ?_, fun y => ?_⟩⟩
      · rintro d env ⟨_, _, e⟩; cases e
      · simp only [Cell.slots]; split <;> omega
      · simp only [Cell.slots]
        intro e
        split at e
        · omega
        · next hy => rw [lookup_replace, ite_eq_right hy]
    · exact ⟨a, ha, fun h => .refl h⟩

theorem write_good {c : Nat} {x : String} {v : Val} {s : Store} (g : Good s) : Good (write c x v s).2 := by
  have evo := write_evo c x v s
  rcases write_cases c x v s with h | ⟨g', sl, w, h1, h2, h⟩
  · rw [h]; exact g
  · rw [h] at evo ⊢
    refine ⟨fun c' d env sl ds h3 => ?_, fun e he => ?_, fun c' g'' sl' h3 => ?_⟩
    · rw [put_get (lt_of_get h1)] at h3
      split at h3
      · cases h3
      · exact (g.memo c' d env sl ds h3).evo evo
    · simp only [Store.put, List.append_nil] at he
      obtain ⟨a, k1, k2⟩ := g.log e he
      obtain ⟨b, m1, m2⟩ := evo _ _ k1
      exact ⟨b, m1, (m2 k2).init⟩
    · simp only [Store.put, List.append_nil]
      rw [put_get (lt_of_get h1)] at h3
      split at h3
      · next e => subst e; exact g.once _ _ _ h1
      · exact g.once _ _ _ h3

/-- What a handler does to the store: the log grows by runs of deriveds that were not clean, and variables get values. -/
structure Acts (s s' : Store) : Prop where
  evo : Evo s s'
  good : Good s → Good s'
  runs : Good s → ∀ c g sl, s.cells[c]? = some (.var g sl) → runs c s'.log = 1

theorem Acts.refl (s : Store) : Acts s s := ⟨.refl s, id, fun g => g.once⟩

theorem Acts.trans {s t u : Store} (h : Acts s t) (k : Acts t u) : Acts s u :=
  ⟨h.evo.trans k.evo, fun g => k.good (h.good g), fun g c b sl hc => by
    obtain ⟨a, h1, h2⟩ := h.evo _ _ hc
    obtain ⟨b', sl', rfl⟩ := (h2 (by simp)).var ⟨_, _, rfl⟩
    exact k.runs (h.good g) c b' sl' h1⟩

theorem Ex.acts {s t : Store} (h : Ex s t) : Acts s t :=
  ⟨h.evo, h.good, fun g c b sl hc => (h.good g).once c b sl (h.var hc)⟩

theorem write_acts (c : Nat) (x : String) (v : Val) (s : Store) : Acts s (write c x v s).2 := by
  refine ⟨write_evo c x v s, write_good, fun g c' b sl hc => ?_⟩
  obtain ⟨a, h1, h2⟩ := write_evo c x v s _ _ hc
  obtain ⟨b', sl', rfl⟩ := (h2 (by simp)).var ⟨_, _, rfl⟩
  exact (write_good g).once c' b' sl' h1

theorem assign_acts (C : Cfg) (env : Scope) (a : String × TE) (s : Store) : Acts s (assign C env a s).2 := by
  have k := run_spec C env (exprP a.2) s
  unfold assign
  generalize C.run env (exprP a.2) s = r at k
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => exact k.1.ex.acts
  | ok r =>
    simp only [Res.andThen]
    split
    · exact k.1.ex.acts.trans (write_acts _ _ _ _)
    · exact k.1.ex.acts

theorem assigns_acts (C : Cfg) (env : Scope) : ∀ (as : List (String × TE)) (s : Store),
    Acts s (assigns C env as s).2
  | [], s => .refl s
  | a :: as, s => by
    have k := assign_acts C env a s
    unfold assigns
    generalize assign C env a s = r at k
    obtain ⟨r, s1⟩ := r
    cases r with
    | error e => exact k
    | ok r => exact k.trans (assigns_acts C env as s1)

/-! ## Sessions -/

/-- The state of a component: the invariant of the store, and an instance that is up to date. -/
structure Inv (C : Cfg) (ns : List Nd) (env : Scope) (x : In) (s : Store) : Prop where
  good : Good s
  ok : OkF C true s ns env x

theorem okF_carry {C : Cfg} {fr fr' : Bool} {s t : Store} (h : Carry C fr s fr' t) {ns : List Nd} {env : Scope}
    {x : In} (k : OkF C fr s ns env x) : OkF C fr' t ns env x := k.imp h.1 fun env ks => okL_carry h ns env ks

theorem click_acts {C : Cfg} {ns : List Nd} {env : Scope} (k : Nat) {x : In} {s : Store} (h : Inv C ns env x s) :
    Acts s (click C ns env k x s).2 ∧ ∀ x', (click C ns env k x s).1 = .ok x' → Inv C ns env x' (click C ns env k x s).2 := by
  unfold click
  split
  · next b _ =>
    have a := assigns_acts C b.1 b.2 s
    have u := upF_spec C ns env (some x) (assigns C b.1 b.2 s).2 fun o e => by
      cases e; exact okF_carry (a.evo.carry (C := C)) h.ok
    exact ⟨a.trans u.1.acts, fun x' e => ⟨u.1.good (a.good h.good), u.2 x' e⟩⟩
  · exact ⟨.refl s, fun x' e => by cases e; exact h⟩

/-- **After every click the instance is up to date** (sec-flushing). -/
theorem clicks_inv {C : Cfg} {ns : List Nd} {env : Scope} : ∀ (ks : List Nat) {x : In} {s : Store}, Inv C ns env x s →
    Acts s (clicks C ns env ks x s).2 ∧ ∀ x', (clicks C ns env ks x s).1 = .ok x' →
      Inv C ns env x' (clicks C ns env ks x s).2
  | [], x, s, h => ⟨.refl s, fun x' e => by cases e; exact h⟩
  | k :: ks, x, s, h => by
    have c := click_acts k h
    unfold clicks
    generalize click C ns env k x s = r at c
    obtain ⟨r, s1⟩ := r
    cases r with
    | error e => exact ⟨c.1, fun _ e => by cases e⟩
    | ok x1 =>
      have := clicks_inv ks (c.2 x1 rfl)
      exact ⟨c.1.trans this.1, this.2⟩

theorem start_good (σ : Vals) : Good (start σ) where
  memo c d env sl ds h := by cases c <;> simp [start] at h
  log e he := by simp only [start, List.mem_singleton] at he; subst he; exact ⟨_, rfl, by simp⟩
  once c g sl h := by
    cases c with
    | zero => rfl
    | succ c => simp [start] at h

theorem mount_inv (C : Cfg) (ns : List Nd) (σ : Vals) :
    Acts (start σ) (upF C ns (scriptScope σ) none (start σ)).2 ∧ ∀ x, (upF C ns (scriptScope σ) none (start σ)).1 = .ok x →
      Inv C ns (scriptScope σ) x (upF C ns (scriptScope σ) none (start σ)).2 := by
  have u := upF_spec C ns (scriptScope σ) none (start σ) fun _ e => by cases e
  exact ⟨u.1.acts, fun x e => ⟨u.1.good (start_good σ), u.2 x e⟩⟩

/-- The states of a component: after the mount with the state variables `σ` and any number of clicks. -/
def Reach (C : Cfg) (ns : List Nd) (σ : Vals) (x : In) (s : Store) : Prop := ∃ ks, session C σ ns ks = (.ok x, s)

/-- **After the mount and every click the instance is up to date** (sec-instantiatefragment, sec-flushing). -/
theorem session_inv {C : Cfg} {ns : List Nd} {σ : Vals} {x : In} {s : Store} (h : Reach C ns σ x s) :
    Inv C ns (scriptScope σ) x s := by
  obtain ⟨ks, h⟩ := h
  have m := mount_inv C ns σ
  unfold session at h
  generalize upF C ns (scriptScope σ) none (start σ) = r at m h
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => cases h
  | ok x1 =>
    have c := clicks_inv ks (m.2 x1 rfl)
    simp only [Res.andThen] at h
    rw [h] at c
    exact c.2 x rfl

/-- A click leads from a state to a state. -/
theorem Reach.click {C : Cfg} {ns : List Nd} {σ : Vals} {x x' : In} {s s' : Store} (h : Reach C ns σ x s) {k : Nat}
    (hk : click C ns (scriptScope σ) k x s = (.ok x', s')) : Reach C ns σ x' s' := by
  obtain ⟨ks, h⟩ := h
  refine ⟨ks ++ [k], ?_⟩
  unfold session at h ⊢
  generalize upF C ns (scriptScope σ) none (start σ) = r at h
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => cases h
  | ok x1 =>
    simp only [Res.andThen] at h ⊢
    induction ks generalizing x1 s1 with
    | nil => cases h; simp only [List.nil_append, clicks, hk, Res.andThen]
    | cons j ks ih =>
      simp only [List.cons_append, clicks] at h ⊢
      generalize Pkg10TemplateTags12.click C ns (scriptScope σ) j x1 s1 = r at h
      obtain ⟨r, s2⟩ := r
      cases r with
      | error e => cases h
      | ok x2 => exact ih _ _ h

end SvelteRender.Pkg10TemplateTags12
