/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: what the events `beg` and `fin` of a trace mean
  (derived.server, derived.server.outside-render, derived.server.error). The theorems over traces say when
  the function of a derived is called; the theorems of this file say that this call is a run of the
  function that the declaration of the derived gave, in the store of the time of the read, and that its
  completion is the result of the read. They hold for every function, also for one that declares variables and
  writes state.
-/
import SvelteSSR.Pkg05DerivedEffects09Reqs
import SvelteSSR.Pkg05DerivedEffects09Replay

namespace SvelteSSR.Pkg05DerivedEffects09

/-- Cell `c` is a derived with the function `f`, created during a render (`i`) or not. -/
def IsDer (c : Nat) (f : Val) (i : Bool) (s : St) : Prop := ∃ b a k, s.heap c = some (.der f i b a k)

/-- A declaration `let x = $derived.by(e); b` runs `b` in a state in which `x` is a derived with the
  function that `e` gave, to which nothing was assigned and whose function was never called. The
  function is not called by the declaration. -/
theorem declaration (P : Prog) (n : Nat) (r : Bool) (env : Env) (x : String) (e b : Exp) (s s1 : St) (f : Val)
    (hi : Inv P s) (he : eval P n r env e s = (.val f, s1)) :
    ∃ s2, eval P (n + 1) r env (.letd x e b) s = eval P n r ((x, .cell s1.next) :: env) b s2 ∧
      Inv P s2 ∧ IsDer s1.next f r s2 ∧ s2.tr = .new s1.next r :: s1.tr ∧
      createdIn s1.next s1.tr = none ∧ assignedIn s1.next s1.tr = none ∧ openIn s1.next s1.tr = false := by
  have i1 : Inv P s1 := by have := (eval_inv P n r env e s hi).1; rw [he] at this; exact this
  have hc := i1.cells s1.next
  rw [i1.bound _ (Nat.le_refl _)] at hc
  refine ⟨s1.alloc (.der f r false none none) (.new s1.next r), ?_,
    (Rel.alloc s1 _ _ (.inr ⟨f, r, rfl, rfl⟩) i1).1, ⟨false, none, none, by simp [St.alloc, upd]⟩, rfl,
    hc.1, hc.2.1, hc.2.2.2⟩
  simp [eval, step, he, andThen]

/-- No code changes the function of a derived. -/
theorem IsDer.eval {P : Prog} {c : Nat} {f : Val} {i : Bool} {s : St} (h : IsDer c f i s) (hi : Inv P s)
    (n : Nat) (r : Bool) (env : Env) (e : Exp) : IsDer c f i (eval P n r env e s).2 := by
  obtain ⟨b, a, k, h⟩ := h
  obtain ⟨a', k', h', _⟩ := (eval_inv P n r env e s hi).2.der c f i b a k h
  exact ⟨b, a', k', h'⟩

/-- Nor does the start of a call of the function of any derived `d`. -/
theorem IsDer.started {c d : Nat} {f g : Val} {i j : Bool} {s : St} (h : IsDer c f i s) (hd : IsDer d g j s) :
    IsDer c f i (started d g j s) := by
  by_cases hcd : c = d
  · subst hcd
    obtain ⟨_, _, _, h⟩ := h
    obtain ⟨_, _, _, hd⟩ := hd
    rw [h] at hd; cases hd
    exact ⟨true, none, none, by simp [Pkg05DerivedEffects09.started, St.emit, St.put, upd]⟩
  · obtain ⟨b, a, k, h⟩ := h
    exact ⟨b, a, k, by simp only [Pkg05DerivedEffects09.started, St.emit, St.put, upd, ite_eq_right hcd]; exact h⟩

/-- **A read that has to call the function runs it** (derived.server, derived.server.outside-render). In a state of a
  run (`Inv`), let `c` be a derived with the function `f` whose function has to be called now (`Due`: nothing was
  assigned; created outside a render, or no result kept; not running). Then a read of it runs `f` from a
  store in which every other cell, so every state variable, is as it is at the time of the read. The result
  of the read is the completion of this run, a value or an exception, and the events between `beg` and `fin` are the events
  of this run. -/
theorem due_read_runs (P : Prog) (n : Nat) (r : Bool) (env : Env) (x : String) (c : Nat) (f : Val) (i : Bool) (s : St)
    (hi : Inv P s) (hx : lookup env x = some (.cell c)) (hc : IsDer c f i s) (hd : Due P c s.tr) :
    let s0 := started c f i s
    let y := callV P (eval P n) r f .undef s0
    (∀ c', c' ≠ c → s0.heap c' = s.heap c') ∧ s0.tr = .beg c :: .req c :: s.tr ∧
    (eval P (n + 1) r env (.var x) s).1 = y.1 ∧
    (eval P (n + 1) r env (.var x) s).2.tr = .rd c y.1 :: .fin c y.1 :: y.2.tr := by
  obtain ⟨b, a, k, hc⟩ := hc
  have h := hi.cells c
  rw [hc] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨d1, ⟨j, d2, d3⟩, d4⟩ := hd
  have ha : a = none := h2.symm.trans d1
  have hb : b = false := h3.symm.trans d4
  have hj : j = i := Option.some.inj (d2.symm.trans h1)
  have hk : k = none := by
    rw [h4]; cases i with
    | false => rfl
    | true => simpa using d3 hj
  subst ha hb hk
  refine ⟨fun c' hne => by simp only [started, St.emit, St.put, upd, ite_eq_right hne], rfl,
    read_is_call P n r env x c f i s hx hc, ?_⟩
  simp only [eval, step, hx, readB, readC, hc, started, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The function of a derived that was never called has to be called by a read, when nothing was assigned. -/
theorem due_first {P : Prog} {c : Nat} {f : Val} {i : Bool} {s : St} (hi : Inv P s) (hc : IsDer c f i s)
    (ha : assignedIn c s.tr = none) (hn : Ev.beg c ∉ s.tr) : Due P c s.tr := by
  obtain ⟨b, a, k, hc⟩ := hc
  have h := hi.cells c
  rw [hc] at h
  refine ⟨ha, ⟨i, h.1, fun _ => ?_⟩, ?_⟩
  · cases hk : keptIn P c s.tr with
    | none => rfl
    | some o =>
      obtain ⟨L, t, e⟩ := List.append_of_mem (keptIn_mem hk)
      have h1 := hi.evs
      rw [e] at h1
      obtain ⟨mid, t2, rfl, _⟩ := h1.split.1.2
      exact absurd (by rw [e]; simp) hn
  · have : ∀ t : List Ev, Ev.beg c ∉ t → openIn c t = false := by
      intro t
      induction t with
      | nil => intro _; rfl
      | cons e t ih =>
        intro h
        have hi := ih fun h' => h (List.mem_cons_of_mem _ h')
        cases e with
        | beg d =>
          have : ¬ d = c := by rintro rfl; exact h List.mem_cons_self
          simpa [openIn, this] using hi
        | fin d o => simp only [openIn]; split <;> first | rfl | exact hi
        | _ => simpa [openIn] using hi
    exact this _ hn

/-- The function of a derived created outside a render has to be called by every read, when nothing was
  assigned and the function is not running. -/
theorem due_outside {P : Prog} {c : Nat} {f : Val} {s : St} (hi : Inv P s) (hc : IsDer c f false s)
    (ha : assignedIn c s.tr = none) (ho : openIn c s.tr = false) : Due P c s.tr := by
  obtain ⟨b, a, k, hc⟩ := hc
  have h := hi.cells c
  rw [hc] at h
  exact ⟨ha, ⟨false, h.1, fun h => by cases h⟩, ho⟩

/-- **The first read** (derived.server), from the declaration to the read: after `let x = $derived.by(e)`
  gave the function `f` to a derived `c`, and after any code `e'`, a read of `c` runs `f` in the
  store of that time and gives its completion, when nothing was assigned to `c` and its function was
  never called. -/
theorem first_read_runs (P : Prog) (n m : Nat) (r r' r'' : Bool) (env' env'' : Env) (e' : Exp) (y : String) (f : Val)
    (s : St) (hi : Inv P s) (hy : lookup env'' y = some (.cell s.next)) :
    let s1 := (eval P m r' env' e' (s.alloc (.der f r false none none) (.new s.next r))).2
    let z := callV P (eval P n) r'' f .undef (started s.next f r s1)
    assignedIn s.next s1.tr = none → Ev.beg s.next ∉ s1.tr →
    (∀ c, c ≠ s.next → (started s.next f r s1).heap c = s1.heap c) ∧
    (eval P (n + 1) r'' env'' (.var y) s1).1 = z.1 ∧
    (eval P (n + 1) r'' env'' (.var y) s1).2.tr = .rd s.next z.1 :: .fin s.next z.1 :: z.2.tr := by
  intro s1 z ha hn
  have i0 := (Rel.alloc (P := P) s (.der f r false none none) (.new s.next r) (.inr ⟨f, r, rfl, rfl⟩) hi).1
  have d0 : IsDer s.next f r (s.alloc (.der f r false none none) (.new s.next r)) :=
    ⟨false, none, none, by simp [St.alloc, upd]⟩
  have i1 : Inv P s1 := (eval_inv P m r' env' e' _ i0).1
  have d1 : IsDer s.next f r s1 := d0.eval i0 m r' env' e'
  have h := due_read_runs P n r'' env'' y s.next f r s1 i1 hy d1 (due_first i1 d1 ha hn)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- **Every read of a derived created outside a render** (derived.server.outside-render), from the declaration to the
  read: the same, whatever was read, evaluated and written before, and with any function: the read runs `f` in the store of
  that time, with the current values of the state. -/
theorem outside_read_runs (P : Prog) (n m : Nat) (r' r'' : Bool) (env' env'' : Env) (e' : Exp) (y : String) (f : Val)
    (s : St) (hi : Inv P s) (hy : lookup env'' y = some (.cell s.next)) :
    let s1 := (eval P m r' env' e' (s.alloc (.der f false false none none) (.new s.next false))).2
    let z := callV P (eval P n) r'' f .undef (started s.next f false s1)
    assignedIn s.next s1.tr = none →
    (∀ c, c ≠ s.next → (started s.next f false s1).heap c = s1.heap c) ∧
    (eval P (n + 1) r'' env'' (.var y) s1).1 = z.1 ∧
    (eval P (n + 1) r'' env'' (.var y) s1).2.tr = .rd s.next z.1 :: .fin s.next z.1 :: z.2.tr := by
  intro s1 z ha
  have i0 := (Rel.alloc (P := P) s (.der f false false none none) (.new s.next false) (.inr ⟨f, false, rfl, rfl⟩) hi).1
  have h0 : (s.alloc (.der f false false none none) (.new s.next false)).heap s.next = some (.der f false false none none) := by
    simp [St.alloc, upd]
  obtain ⟨i1, x1⟩ := eval_inv P m r' env' e' _ i0
  obtain ⟨a, k, h1, _⟩ := x1.der _ _ _ _ _ _ h0
  have ho : openIn s.next s1.tr = false := by
    have := i1.cells s.next
    rw [h1] at this
    exact this.2.2.1
  have d1 : IsDer s.next f false s1 := ⟨false, a, k, h1⟩
  have h := due_read_runs P n r'' env'' y s.next f false s1 i1 hy d1 (due_outside i1 d1 ha ho)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- An assignment to a derived field, `e.g = v`, is an assignment to the derived of that object
  (derived.server.override): it completes with the value of `v`, and the trace has it, so `override_read` applies. -/
theorem field_assignment_event (P : Prog) (n : Nat) (r : Bool) (env : Env) (e v : Exp) (g : String) (s s1 s2 : St)
    (o w : Val) (d : Nat) (f : Val) (i b : Bool) (a : Option Val) (k : Option Out)
    (he : eval P n r env e s = (.val o, s1)) (hv : eval P n r env v s1 = (.val w, s2))
    (ho : fieldOf o g = some (.cell d)) (hc : s2.heap d = some (.der f i b a k)) :
    (eval P (n + 1) r env (.setFld e g v) s).1 = .val w ∧
      (eval P (n + 1) r env (.setFld e g v) s).2.tr = .asg d w :: s2.tr := by
  simp [eval, step, he, hv, andThen, writeB, ho, hc, St.emit, St.put]

end SvelteSSR.Pkg05DerivedEffects09
