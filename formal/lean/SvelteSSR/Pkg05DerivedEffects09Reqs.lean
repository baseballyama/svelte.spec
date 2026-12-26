/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: the requirements on deriveds during server
  rendering (derived.server, derived.server.memo, derived.server.error, derived.server.override,
  derived.server.outside-render), for every program and every run.

  A trace has the newest event first: `post ++ e :: .req d :: t0` means that a read of derived `d`
  starts after `t0`, and that `e` is what happens next.
-/
import SvelteSSR.Pkg05DerivedEffects09Later

namespace SvelteSSR.Pkg05DerivedEffects09

/-! ### Traces of allowed events -/

theorem AllOk.split {P : Prog} : ∀ {L : List Ev} {e : Ev} {t : List Ev}, AllOk P (L ++ e :: t) → Ok P e t ∧ AllOk P t
  | [], _, _, h => h
  | _ :: _, _, _, h => AllOk.split h.2

theorem AllOk.tail {P : Prog} : ∀ {L t : List Ev}, AllOk P (L ++ t) → AllOk P t
  | [], _, h => h
  | _ :: _, _, h => AllOk.tail h.2

theorem keptIn_mem {P : Prog} {d : Nat} {o : Out} : ∀ {t : List Ev}, keptIn P d t = some o → Ev.fin d o ∈ t := by
  intro t
  induction t with
  | nil => intro h; cases h
  | cons e t ih =>
    intro h
    cases e with
    | fin d' o' =>
      unfold keptIn at h
      split at h
      · rename_i hc; cases h; exact hc.1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | _ => exact List.mem_cons_of_mem _ (ih h)

theorem openIn_quiet {d : Nat} {t : List Ev} : ∀ {L : List Ev}, Quiet d L → openIn d (L ++ t) = openIn d t := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons e L ih =>
    intro h
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he => h e' (List.mem_cons_of_mem _ he)
    cases e with
    | beg d' =>
      have : ¬ d' = d := by rintro rfl; exact h1.1 rfl
      simpa [openIn, this] using h2
    | fin d' o =>
      have : ¬ d' = d := by rintro rfl; exact h1.2 o rfl
      simpa [openIn, this] using h2
    | _ => simpa [openIn] using h2

/-- A call of the function of `d` ends while that function is running. -/
theorem fin_open {P : Prog} {d : Nat} {o : Out} {t : List Ev} (h : Ok P (.fin d o) t) : openIn d t = true := by
  obtain ⟨mid, t0, rfl, hq⟩ := h.2
  rw [openIn_quiet hq]; simp [openIn]

theorem open_created {P : Prog} {d : Nat} : ∀ {t : List Ev}, AllOk P t → openIn d t = true →
    ∃ b, createdIn d t = some b ∧ (b = true → keptIn P d t = none) := by
  intro t
  induction t with
  | nil => intro _ h; cases h
  | cons e t ih =>
    intro ⟨ho, ha⟩ h
    cases e with
    | beg d' =>
      by_cases hd : d' = d
      · subst hd
        obtain ⟨t0, rfl, _, ⟨b, h1, h2⟩, _⟩ := ho.2
        exact ⟨b, by simpa [createdIn] using h1, by simpa [keptIn] using h2⟩
      · simp only [openIn, ite_eq_right hd] at h
        simpa [createdIn, keptIn] using ih ha h
    | fin d' o =>
      by_cases hd : d' = d
      · subst hd; simp [openIn] at h
      · simp only [openIn, ite_eq_right hd] at h
        simpa [createdIn, keptIn, hd] using ih ha h
    | new d' b =>
      have h' : openIn d t = true := h
      obtain ⟨b', h1, h2⟩ := ih ha h'
      by_cases hd : d' = d
      · subst hd
        have : createdIn d' t = none := ho.2
        rw [this] at h1; cases h1
      · exact ⟨b', by simpa [createdIn, hd] using h1, by simpa [keptIn] using h2⟩
    | _ => simpa [createdIn, keptIn] using ih ha h

theorem created_stable {P : Prog} {d : Nat} {b : Bool} {t : List Ev} (h : createdIn d t = some b) :
    ∀ {L : List Ev}, AllOk P (L ++ t) → createdIn d (L ++ t) = some b := by
  intro L
  induction L with
  | nil => intro _; exact h
  | cons e L ih =>
    intro ⟨ho, ha⟩
    have h1 := ih ha
    cases e with
    | new d' b' =>
      by_cases hd : d' = d
      · subst hd
        have : createdIn d' (L ++ t) = none := ho.2
        rw [this] at h1; cases h1
      · simpa [createdIn, hd] using h1
    | _ => simpa [createdIn] using h1

theorem kept_stable {P : Prog} {d : Nat} {o : Out} {t : List Ev} (hc : createdIn d t = some true)
    (h : keptIn P d t = some o) : ∀ {L : List Ev}, AllOk P (L ++ t) → keptIn P d (L ++ t) = some o := by
  intro L
  induction L with
  | nil => intro _; exact h
  | cons e L ih =>
    intro ⟨ho, ha⟩
    have h1 := ih ha
    cases e with
    | fin d' o' =>
      by_cases hd : d' = d
      · subst hd
        obtain ⟨b, h2, h3⟩ := open_created ha (fin_open ho)
        have h2 := (created_stable hc ha).symm.trans h2; cases h2
        have h3 := (h3 rfl).symm.trans h1; cases h3
      · simpa [keptIn, hd] using h1
    | _ => simpa [keptIn] using h1

/-- The result of a normal completion is kept, for a derived created during a render. -/
theorem kept_of_fin {P : Prog} {d : Nat} {v : Val} {t0 : List Ev} (ha : AllOk P t0)
    (hc : createdIn d t0 = some true) (hf : Ev.fin d (.val v) ∈ t0) : keptIn P d t0 = some (.val v) := by
  obtain ⟨L, t, rfl⟩ := List.append_of_mem hf
  have ⟨ho, ht⟩ := ha.split
  obtain ⟨b, h1, _⟩ := open_created ht (fin_open ho)
  have h2 : createdIn d (.fin d (.val v) :: t) = some b := h1
  have h3 := created_stable h2 ha
  rw [hc] at h3; cases h3
  exact kept_stable h2 (by simp [keptIn, keeps]) ha

/-! ### The requirements over runs -/

/-- The trace of every run consists of allowed events. -/
theorem run_ok (P : Prog) (n : Nat) (main : Exp) : AllOk P (run P n main).2.tr :=
  (eval_inv P n false [] main St.init (init_inv P)).1.evs

/-- **The first read calls the function** (derived.server). In every run of every program: when a read of
  a derived starts, nothing was assigned to the derived, and its function was never called, the next thing that
  happens is a call of its function. -/
theorem first_read_calls (P : Prog) (n : Nat) (main : Exp) (d : Nat) (e : Ev) (post t0 : List Ev)
    (hT : (run P n main).2.tr = post ++ e :: .req d :: t0) (ha : assignedIn d t0 = none)
    (hn : Ev.beg d ∉ t0) : e = .beg d := by
  have h := run_ok P n main
  rw [hT] at h
  obtain ⟨ho, h1⟩ := h.split
  have hopen : openIn d t0 = false := by
    clear ho hT h1 ha h
    induction t0 with
    | nil => rfl
    | cons e t ih =>
      have hi := ih fun h => hn (List.mem_cons_of_mem _ h)
      cases e with
      | beg d' =>
        have : ¬ d' = d := by rintro rfl; exact hn List.mem_cons_self
        simpa [openIn, this] using hi
      | fin d' o => simp only [openIn]; split <;> first | rfl | exact hi
      | _ => simpa [openIn] using hi
  rcases ho.1 d t0 rfl with h | ⟨o, rfl⟩
  · exact h
  · exfalso
    rcases ho.2 with ⟨t1, e1, hk⟩ | ⟨mid, t1, e1, _⟩
    · cases e1
      rcases hk with ⟨w, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h, _⟩
      · rw [ha] at h; cases h
      · obtain ⟨L, t, rfl⟩ := List.append_of_mem (keptIn_mem h)
        have h2 := (AllOk.split h1.2).1
        obtain ⟨mid, t2, rfl, _⟩ := h2.2
        exact hn (by simp)
      · rw [hopen] at h; cases h
    · cases e1

/-- **Where the result of a read comes from** (derived.server, derived.server.error). Every read of a
  derived either calls no function and gives a result that was known when it started (the assigned
  value, the kept result of a derived created during a render, or the exception of a derived that
  reads itself); or it calls the function once, and gives its completion: the value that the
  function returned, or the exception `x` that it threw. -/
theorem read_result (P : Prog) (n : Nat) (main : Exp) (d : Nat) (o : Out) (post t : List Ev)
    (hT : (run P n main).2.tr = post ++ .rd d o :: t) :
    (∃ t0, t = .req d :: t0 ∧ Known P d t0 o) ∨
    ∃ mid t0, t = .fin d o :: (mid ++ .beg d :: .req d :: t0) ∧ Quiet d mid ∧ Due P d t0 := by
  have h := run_ok P n main
  rw [hT] at h
  obtain ⟨ho, h1⟩ := h.split
  rcases ho.2 with h | ⟨mid, t0, rfl, hq⟩
  · exact .inl h
  · obtain ⟨⟨_, t1, e1, hd⟩, _⟩ := AllOk.split (L := .fin d o :: mid) h1
    cases e1
    exact .inr ⟨mid, t0, rfl, hq, hd⟩

/-- **A derived that is never read is not evaluated** (derived.server): the function of a derived is called only
  by a read of the derived, and then only when no assigned value and no kept result gives the result. -/
theorem called_by_read (P : Prog) (n : Nat) (main : Exp) (d : Nat) (post t : List Ev)
    (hT : (run P n main).2.tr = post ++ .beg d :: t) : ∃ t0, t = .req d :: t0 ∧ Due P d t0 := by
  have h := run_ok P n main
  rw [hT] at h
  exact h.split.1.2

theorem never_read (P : Prog) (n : Nat) (main : Exp) (d : Nat) (h : Ev.req d ∉ (run P n main).2.tr) :
    Ev.beg d ∉ (run P n main).2.tr := by
  intro hm
  obtain ⟨L, t, hT⟩ := List.append_of_mem hm
  obtain ⟨t0, rfl, _⟩ := called_by_read P n main d L t hT
  exact h (by rw [hT]; simp)

/-- **State has its value at that time** (derived.server, derived.server.outside-render): every read
  of a state variable, also in the function of a derived, gives the value written last before the read. -/
theorem state_current (P : Prog) (n : Nat) (main : Exp) (c : Nat) (v : Val) (post t : List Ev)
    (hT : (run P n main).2.tr = post ++ .gt c v :: t) : currentIn c t = some v := by
  have h := run_ok P n main
  rw [hT] at h
  exact h.split.1.2

/-- **Memoization** (derived.server.memo). In every run of every program: when a derived was created
  during a render, its function has completed normally with `v`, and nothing was assigned to the derived, a
  read gives `v` at once, whatever was written since; its function is not called. -/
theorem memo_read (P : Prog) (n : Nat) (main : Exp) (d : Nat) (v : Val) (e : Ev) (post t0 : List Ev)
    (hT : (run P n main).2.tr = post ++ e :: .req d :: t0) (hc : createdIn d t0 = some true)
    (ha : assignedIn d t0 = none) (hf : Ev.fin d (.val v) ∈ t0) : e = .rd d (.val v) := by
  have h := run_ok P n main
  rw [hT] at h
  obtain ⟨ho, h1⟩ := h.split
  have hk := kept_of_fin h1.2 hc hf
  rcases ho.1 d t0 rfl with rfl | ⟨o, rfl⟩
  · obtain ⟨t1, e1, _, ⟨b, h2, h3⟩, _⟩ := ho.2
    cases e1
    rw [hc] at h2; cases h2
    rw [h3 rfl] at hk; cases hk
  · rcases ho.2 with ⟨t1, e1, h2⟩ | ⟨mid, t1, e1, _⟩
    · cases e1
      rcases h2 with ⟨w, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _, _⟩
      · rw [ha] at h; cases h
      · rw [hk] at h; cases h; rfl
      · rw [h hc] at hk; cases hk
    · cases e1

/-- **At most one evaluation** (derived.server.memo): in the trace of a run, no call of the function of
  a derived created during a render starts after a call of it that completed normally. -/
theorem memo_once (P : Prog) (n : Nat) (main : Exp) (d : Nat) (v : Val) (post mid t : List Ev)
    (hT : (run P n main).2.tr = post ++ .beg d :: (mid ++ .fin d (.val v) :: t))
    (hc : createdIn d (run P n main).2.tr = some true) : False := by
  have h := run_ok P n main
  obtain ⟨t0, e0, _, ⟨b, h2, h3⟩, _⟩ := called_by_read P n main d post _ hT
  rw [hT] at h hc
  have h1 := h.split.2
  rw [e0] at h1 h hc
  have h4 : createdIn d (.beg d :: .req d :: t0) = some b := h2
  have h5 := created_stable h4 h
  rw [hc] at h5; cases h5
  have hf : Ev.fin d (.val v) ∈ t0 := by
    have : Ev.fin d (.val v) ∈ Ev.req d :: t0 := by rw [← e0]; simp
    simpa using this
  have := kept_of_fin h1.2 h2 hf
  rw [h3 rfl] at this; cases this

/-- **Assigned values** (derived.server.override). In every run of every program: after an
  assignment of any value `w` (also `undefined` or `null`) to a derived, a read of it gives `w` at once,
  whatever happens in between, except another assignment to the same derived: writes to the state that the
  derived reads, reads and evaluations of any deriveds, other components. -/
theorem override_read (P : Prog) (n : Nat) (main : Exp) (d : Nat) (w : Val) (e : Ev) (post mid t : List Ev)
    (hT : (run P n main).2.tr = post ++ e :: .req d :: (mid ++ .asg d w :: t))
    (hm : ∀ w', Ev.asg d w' ∉ mid) : e = .rd d (.val w) := by
  have h := run_ok P n main
  rw [hT] at h
  obtain ⟨ho, h1⟩ := h.split
  have ha : assignedIn d (mid ++ .asg d w :: t) = some w := by
    clear ho h1 h hT
    induction mid with
    | nil => simp [assignedIn]
    | cons e L ih =>
      have hi := ih fun w' h => hm w' (List.mem_cons_of_mem _ h)
      cases e with
      | asg d' w' =>
        have : ¬ d' = d := by rintro rfl; exact hm w' List.mem_cons_self
        simpa [assignedIn, this] using hi
      | _ => simpa [assignedIn] using hi
  rcases ho.1 d _ rfl with rfl | ⟨o, rfl⟩
  · obtain ⟨t1, e1, h2, _⟩ := ho.2
    cases e1
    rw [ha] at h2; cases h2
  · rcases ho.2 with ⟨t1, e1, h2⟩ | ⟨mid, t1, e1, _⟩
    · cases e1
      rcases h2 with ⟨w', hz, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · have hz := ha.symm.trans hz; cases hz; rfl
      · rw [ha] at h; cases h
      · rw [ha] at h; cases h
    · cases e1

/-- An assignment statement `x = e` to a derived is such an assignment: it completes with the value of `e`
  and the trace has it (derived.server.override). -/
theorem assignment_event (P : Prog) (n : Nat) (r : Bool) (env : Env) (x : String) (e : Exp) (s s1 : St) (d : Nat)
    (w : Val) (f : Val) (i b : Bool) (a : Option Val) (k : Option Out) (hx : lookup env x = some (.cell d))
    (he : eval P n r env e s = (.val w, s1)) (hc : s1.heap d = some (.der f i b a k)) :
    (eval P (n + 1) r env (.set x e) s).1 = .val w ∧
      (eval P (n + 1) r env (.set x e) s).2.tr = .asg d w :: s1.tr := by
  simp [eval, step, he, andThen, writeB, hx, hc, St.emit, St.put]

/-- **Deriveds created outside a render are evaluated again** (derived.server.outside-render). In every
  run of every program: when a derived was created outside the rendering of a component, nothing was assigned to
  it, and its function is not running, every read of it calls its function, also after earlier evaluations. -/
theorem outside_read_calls (P : Prog) (n : Nat) (main : Exp) (d : Nat) (e : Ev) (post t0 : List Ev)
    (hT : (run P n main).2.tr = post ++ e :: .req d :: t0) (hc : createdIn d t0 = some false)
    (ha : assignedIn d t0 = none) (ho : openIn d t0 = false) : e = .beg d := by
  have h := run_ok P n main
  rw [hT] at h
  obtain ⟨hk, _⟩ := h.split
  rcases hk.1 d t0 rfl with h | ⟨o, rfl⟩
  · exact h
  · exfalso
    rcases hk.2 with ⟨t1, e1, h2⟩ | ⟨mid, t1, e1, _⟩
    · cases e1
      rcases h2 with ⟨w, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · rw [ha] at h; cases h
      · rw [hc] at h; cases h
      · rw [ho] at h; cases h
    · cases e1

/-- **The value of such a read** (derived.server.outside-render): in every state of a run (`Inv`), a
  read of a derived created outside a render, without an assigned value and not running, completes
  with the completion of its function computed in the current store: the state variables have their
  current values, and so have the deriveds that it reads, directly or through others. -/
theorem outside_read_value (P : Prog) (r : Bool) (env : Env) (x : String) (c n m : Nat) (o : Out) (s : St)
    (f : Val) (k : Option Out) (hi : Inv P s) (hx : lookup env x = some (.cell c))
    (hc : s.heap c = some (.der f false false none k))
    (hf : dCall P (den P n [c] s.heap) f .undef = some o) (hm : n + 1 < m) :
    (eval P m r env (.var x) s).1 = o := by
  have hk : k = none := by
    have := hi.cells c
    rw [hc] at this
    simpa using this.2.2.2
  subst hk
  exact (read_value P r env x c (n + 1) m o s hx (by rw [value_fresh P n c f false _ hc]; exact hf) hm).1

/-- **Exceptions** (derived.server.error). In a state of a run (`Inv`), let a derived `c` without an
  assigned value and a kept result have a function that throws `v` in the current store, and let `h0` be a part of
  the store that has all the cells that the function reads, directly or through other deriveds.
  Then a read of `c` throws `v`; and over any code that runs after it, in any scope, every read of `c`
  that comes before the first change of a variable of `h0`, or of a value assigned to a derived of
  `h0`, throws `v` as well, whether or not the implementation calls the function again. (`.oom` is the
  step bound of the evaluator.) -/
theorem error_later (P : Prog) (h0 : Nat → Option Cell) (r : Bool) (env : Env) (x : String) (c n m : Nat) (v : Val)
    (s : St) (hi : Inv P s) (hx : lookup env x = some (.cell c)) (hsub : ∀ d k, h0 d = some k → s.heap d = some k)
    (hs : Settled P h0) (hv : value P n [] h0 c = some (.exc v)) (hm : n < m) :
    let s1 := (eval P m r env (.var x) s).2
    (eval P m r env (.var x) s).1 = .exc v ∧
    ∀ m' r' env' e' post pre L o, (eval P m' r' env' e' s1).2.tr = L ++ s1.tr → L = post ++ .rd c o :: pre →
      Harmless h0 pre → o = .exc v ∨ o = .oom := by
  have hg : Good P [] h0 s.heap := by
    intro d _
    cases h : h0 d with
    | none => exact .inl rfl
    | some k => exact .inr (.inl (hsub d k h))
  have hd : den P (n + 1) [] h0 env (.var x) = some (.exc v) := by
    simpa [den, dStep, hx, dRead] using hv
  obtain ⟨_, hr⟩ := eval_agrees P h0 m (n + 1) [] r env (.var x) (.exc v) s hg hd
  rcases hr with ⟨_, h1⟩ | ⟨h1, h2, _⟩
  · omega
  · refine ⟨h1, ?_⟩
    intro m' r' env' e' post pre L o hL hsp hp
    obtain ⟨i1, x1⟩ := eval_inv P m r env (.var x) s hi
    have hb : ∀ d, h0 d ≠ none → d < (eval P m r env (.var x) s).2.next := by
      intro d hd
      refine Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun hle => ?_) x1.next
      cases h : h0 d with
      | none => exact hd h
      | some k => have := hi.bound d hle; rw [hsub d k h] at this; cases this
    exact ((eval_kept hs m' r' env' e' _) i1 hb h2 L hL).1 post pre c o hsp hp n _ hv

end SvelteSSR.Pkg05DerivedEffects09
