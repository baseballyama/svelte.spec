/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: what the trace of a run says about its
  deriveds. The functions `createdIn`, `assignedIn`, `keptIn`, `openIn` and `currentIn` read a trace
  without knowing the runtime; `Ok` says which event may follow a trace. Every trace of every program
  consists of such events (`eval_inv`). A trace has the newest event first.
-/
import SvelteSSR.Pkg05DerivedEffects09

namespace SvelteSSR.Pkg05DerivedEffects09

/-- Whether derived `d` was created during a render; none if it was not created. -/
def createdIn (d : Nat) : List Ev → Option Bool
  | [] => none
  | .new d' b :: t => if d' = d then some b else createdIn d t
  | _ :: t => createdIn d t

/-- The value assigned last to derived `d`. -/
def assignedIn (d : Nat) : List Ev → Option Val
  | [] => none
  | .asg d' v :: t => if d' = d then some v else assignedIn d t
  | _ :: t => assignedIn d t

/-- The result of the last call of the function of derived `d` that leaves a result (`keeps`: every normal
  completion does). -/
def keptIn (P : Prog) (d : Nat) : List Ev → Option Out
  | [] => none
  | .fin d' o :: t => if d' = d ∧ keeps P o = true then some o else keptIn P d t
  | _ :: t => keptIn P d t

/-- Whether the function of derived `d` is running. -/
def openIn (d : Nat) : List Ev → Bool
  | [] => false
  | .beg d' :: t => if d' = d then true else openIn d t
  | .fin d' _ :: t => if d' = d then false else openIn d t
  | _ :: t => openIn d t

/-- The value written last to the plain variable `c`. -/
def currentIn (c : Nat) : List Ev → Option Val
  | [] => none
  | .wr c' v :: t => if c' = c then some v else currentIn c t
  | _ :: t => currentIn c t

/-- The function of derived `d` has to be called by a read now: nothing was assigned; if the derived was
  created during a render, no result was kept; and the function is not running. -/
def Due (P : Prog) (d : Nat) (t : List Ev) : Prop :=
  assignedIn d t = none ∧ (∃ b, createdIn d t = some b ∧ (b = true → keptIn P d t = none)) ∧ openIn d t = false

/-- The result `o` of a read of derived `d` that calls no function: the assigned value; or the kept
  result of a derived created during a render; or the exception for a derived that reads itself. -/
def Known (P : Prog) (d : Nat) (t : List Ev) (o : Out) : Prop :=
  (∃ w, assignedIn d t = some w ∧ o = .val w) ∨
  (assignedIn d t = none ∧ createdIn d t = some true ∧ keptIn P d t = some o) ∨
  (assignedIn d t = none ∧ (createdIn d t = some true → keptIn P d t = none) ∧ openIn d t = true ∧
    o = .exc .host)

/-- No call of the function of `d` starts or ends in `t`. -/
def Quiet (d : Nat) (t : List Ev) : Prop := ∀ e ∈ t, e ≠ .beg d ∧ ∀ o, e ≠ .fin d o

/-- Whether event `e` may follow the trace `t`. -/
def Ok (P : Prog) (e : Ev) (t : List Ev) : Prop :=
  (∀ d t0, t = .req d :: t0 → e = .beg d ∨ ∃ o, e = .rd d o) ∧
  match e with
  | .new d _ => createdIn d t = none
  | .gt c v => currentIn c t = some v
  | .beg d => ∃ t0, t = .req d :: t0 ∧ Due P d t0
  | .fin d _ => ∃ mid t0, t = mid ++ .beg d :: t0 ∧ Quiet d mid
  | .rd d o =>
    (∃ t0, t = .req d :: t0 ∧ Known P d t0 o) ∨
    (∃ mid t0, t = .fin d o :: (mid ++ .beg d :: .req d :: t0) ∧ Quiet d mid)
  | _ => True

def AllOk (P : Prog) : List Ev → Prop
  | [] => True
  | e :: t => Ok P e t ∧ AllOk P t

/-- What the trace says about a cell. -/
def CellOk (P : Prog) (c : Nat) (t : List Ev) : Option Cell → Prop
  | none => createdIn c t = none ∧ assignedIn c t = none ∧ keptIn P c t = none ∧ openIn c t = false
  | some (.plain v) => currentIn c t = some v
  | some (.der _ i b a k) =>
    createdIn c t = some i ∧ assignedIn c t = a ∧ openIn c t = b ∧ k = if i then keptIn P c t else none

/-- The store is what the trace says, and every event of the trace is allowed. -/
structure Inv (P : Prog) (s : St) : Prop where
  cells : ∀ c, CellOk P c s.tr (s.heap c)
  bound : ∀ c, s.next ≤ c → s.heap c = none
  evs : AllOk P s.tr
  noReq : ∀ d t0, s.tr ≠ .req d :: t0

/-- What a run keeps. -/
structure Ext (s s' : St) : Prop where
  next : s.next ≤ s'.next
  der : ∀ c f i b a k, s.heap c = some (.der f i b a k) →
    ∃ a' k', s'.heap c = some (.der f i b a' k') ∧ (b = true → k' = k)
  tr : ∃ L, s'.tr = L ++ s.tr ∧ ∀ c f i a k, s.heap c = some (.der f i true a k) → Quiet c L

theorem Ext.refl (s : St) : Ext s s :=
  ⟨Nat.le_refl _, fun _ _ _ _ a k h => ⟨a, k, h, fun _ => rfl⟩, [], rfl, fun _ _ _ _ _ _ _ h => by cases h⟩

theorem Ext.trans {a b c : St} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  refine ⟨Nat.le_trans h1.next h2.next, ?_, ?_⟩
  · intro d f i b' x k h
    obtain ⟨x1, k1, e1, q1⟩ := h1.der d f i b' x k h
    obtain ⟨x2, k2, e2, q2⟩ := h2.der d f i b' x1 k1 e1
    exact ⟨x2, k2, e2, fun hb => (q2 hb).trans (q1 hb)⟩
  · obtain ⟨L1, t1, q1⟩ := h1.tr
    obtain ⟨L2, t2, q2⟩ := h2.tr
    refine ⟨L2 ++ L1, by rw [t2, t1, List.append_assoc], ?_⟩
    intro d f i x k h e he
    obtain ⟨x1, k1, e1, _⟩ := h1.der d f i true x k h
    rcases List.mem_append.1 he with h' | h'
    · exact q2 d f i x1 k1 e1 e h'
    · exact q1 d f i x k h e h'

/-- A run from `s` to `s'` keeps the invariant. -/
def Rel (P : Prog) (s s' : St) : Prop := Inv P s → Inv P s' ∧ Ext s s'

theorem Rel.refl (P : Prog) (s : St) : Rel P s s := fun h => ⟨h, .refl s⟩

theorem Rel.trans {P : Prog} {a b c : St} (h1 : Rel P a b) (h2 : Rel P b c) : Rel P a c := fun h =>
  let ⟨i1, e1⟩ := h1 h
  let ⟨i2, e2⟩ := h2 i1
  ⟨i2, e1.trans e2⟩

theorem Rel.andThen {P : Prog} {s : St} {x : Out × St} {k : Val → St → Out × St} (hx : Rel P s x.2)
    (hk : ∀ v s', Rel P s' (k v s').2) : Rel P s (andThen x k).2 := by
  obtain ⟨o, s1⟩ := x
  cases o with
  | val v => exact hx.trans (hk v s1)
  | exc v => exact hx
  | oom => exact hx

theorem Ok.free {P : Prog} {s : St} (h : Inv P s) (e : Ev) :
    ∀ d t0, s.tr = .req d :: t0 → e = .beg d ∨ ∃ o, e = .rd d o :=
  fun d t0 ht => absurd ht (h.noReq d t0)

/-- An event that says nothing about a cell. -/
theorem Rel.emit {P : Prog} (s : St) (e : Ev) (he : (∃ v, e = .log v) ∨ (∃ x, e = .text x) ∨
    (∃ c v, e = .gt c v ∧ s.heap c = some (.plain v)) ∨ ∃ c w, e = .miss c w) : Rel P s (s.emit e) := by
  intro h
  have hc : ∀ c, CellOk P c (e :: s.tr) (s.heap c) := by
    intro c
    have := h.cells c
    rcases he with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨c, v, rfl, _⟩ | ⟨c, w, rfl⟩ <;>
      simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn] using this
  refine ⟨⟨hc, h.bound, ⟨⟨Ok.free h e, ?_⟩, h.evs⟩, ?_⟩, ⟨Nat.le_refl _, fun _ _ _ _ a k h => ⟨a, k, h, fun _ => rfl⟩, [e], rfl, ?_⟩⟩
  · rcases he with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨c, v, rfl, h2⟩ | ⟨c, w, rfl⟩
    · trivial
    · trivial
    · have := h.cells c
      rw [h2] at this
      exact this
    · trivial
  · intro d t0
    rcases he with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨c, v, rfl, _⟩ | ⟨c, w, rfl⟩ <;> simp [St.emit]
  · intro c f i a k _ e' h'
    rw [List.mem_singleton.1 h']
    rcases he with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨c, v, rfl, _⟩ | ⟨c, w, rfl⟩ <;> simp

theorem Rel.write {P : Prog} (s : St) (c : Nat) (v w : Val) (hc : s.heap c = some (.plain v)) :
    Rel P s ((s.put c (.plain w)).emit (.wr c w)) := by
  intro h
  refine ⟨⟨?_, ?_, ⟨⟨Ok.free h _, trivial⟩, h.evs⟩, by simp [St.emit]⟩, ⟨Nat.le_refl _, ?_, [.wr c w], rfl, ?_⟩⟩
  · intro d
    have := h.cells d
    by_cases hd : d = c
    · subst hd; simp [St.emit, St.put, upd, CellOk, currentIn]
    · have hd' : ¬ c = d := fun h => hd h.symm
      simp only [St.emit, St.put, upd, ite_eq_right hd]
      cases hh : s.heap d with
      | none => rw [hh] at this; simpa [CellOk, createdIn, assignedIn, keptIn, openIn] using this
      | some k =>
        rw [hh] at this
        cases k <;> simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn, hd'] using this
  · intro d hd
    have := h.bound d hd
    simp only [St.emit, St.put, upd]
    split
    · rename_i e; subst e; rw [hc] at this; cases this
    · exact this
  · intro d f i b a k hd
    have : d ≠ c := by rintro rfl; rw [hc] at hd; cases hd
    exact ⟨a, k, by simp only [St.emit, St.put, upd, ite_eq_right this]; exact hd, fun _ => rfl⟩
  · intro d f i a k _ e he
    rw [List.mem_singleton.1 he]; simp

theorem Rel.assign {P : Prog} (s : St) (c : Nat) (f : Val) (i b : Bool) (a : Option Val) (k : Option Out) (w : Val)
    (hc : s.heap c = some (.der f i b a k)) : Rel P s ((s.put c (.der f i b (some w) k)).emit (.asg c w)) := by
  intro h
  refine ⟨⟨?_, ?_, ⟨⟨Ok.free h _, trivial⟩, h.evs⟩, by simp [St.emit]⟩, ⟨Nat.le_refl _, ?_, [.asg c w], rfl, ?_⟩⟩
  · intro d
    have := h.cells d
    by_cases hd : d = c
    · subst hd
      rw [hc] at this
      simpa [St.emit, St.put, upd, CellOk, createdIn, assignedIn, keptIn, openIn, and_assoc, this.2.1] using
        And.intro this.1 this.2.2
    · have hd' : ¬ c = d := fun h => hd h.symm
      simp only [St.emit, St.put, upd, ite_eq_right hd]
      cases hh : s.heap d with
      | none => rw [hh] at this; simpa [CellOk, createdIn, assignedIn, keptIn, openIn, hd'] using this
      | some k =>
        rw [hh] at this
        cases k <;> simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn, hd'] using this
  · intro d hd
    have := h.bound d hd
    simp only [St.emit, St.put, upd]
    split
    · rename_i e; subst e; rw [hc] at this; cases this
    · exact this
  · intro d f' i' b' a' k' hd
    by_cases hdc : d = c
    · subst hdc
      rw [hc] at hd; cases hd
      exact ⟨some w, k, by simp [St.emit, St.put, upd], fun _ => rfl⟩
    · exact ⟨a', k', by simp only [St.emit, St.put, upd, ite_eq_right hdc]; exact hd, fun _ => rfl⟩
  · intro d f i a k _ e he
    rw [List.mem_singleton.1 he]; simp

theorem Rel.alloc {P : Prog} (s : St) (k : Cell) (e : Ev)
    (hk : (∃ v, k = .plain v ∧ e = .wr s.next v) ∨ ∃ f r, k = .der f r false none none ∧ e = .new s.next r) :
    Rel P s (s.alloc k e) := by
  intro h
  have hn := h.bound s.next (Nat.le_refl _)
  have hcn := h.cells s.next
  rw [hn] at hcn
  refine ⟨⟨?_, ?_, ⟨⟨Ok.free h _, ?_⟩, h.evs⟩, ?_⟩, ⟨Nat.le_succ _, ?_, [e], rfl, ?_⟩⟩
  · intro d
    have := h.cells d
    by_cases hd : d = s.next
    · subst hd
      rcases hk with ⟨v, rfl, rfl⟩ | ⟨f, r, rfl, rfl⟩
      · simp [St.alloc, upd, CellOk, currentIn]
      · obtain ⟨_, h2, h3, h4⟩ := hcn
        cases r <;> simp [St.alloc, upd, CellOk, createdIn, assignedIn, keptIn, openIn, h2, h3, h4]
    · have hd' : ¬ s.next = d := fun h => hd h.symm
      simp only [St.alloc, upd, ite_eq_right hd]
      rcases hk with ⟨v, rfl, rfl⟩ | ⟨f, r, rfl, rfl⟩ <;>
      · cases hh : s.heap d with
        | none => rw [hh] at this; simpa [CellOk, createdIn, assignedIn, keptIn, openIn, hd'] using this
        | some k =>
          rw [hh] at this
          cases k <;> simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn, hd'] using this
  · intro d hd
    have hd : s.next + 1 ≤ d := hd
    simp only [St.alloc, upd]
    rw [ite_eq_right (by omega)]
    exact h.bound d (by omega)
  · rcases hk with ⟨v, rfl, rfl⟩ | ⟨f, r, rfl, rfl⟩
    · trivial
    · exact hcn.1
  · rcases hk with ⟨v, rfl, rfl⟩ | ⟨f, r, rfl, rfl⟩ <;> simp [St.alloc]
  · intro d f' i' b' a' k' hd
    have : d ≠ s.next := by rintro rfl; rw [hn] at hd; cases hd
    exact ⟨a', k', by simp only [St.alloc, upd, ite_eq_right this]; exact hd, fun _ => rfl⟩
  · intro d f i a k _ e' he
    rw [List.mem_singleton.1 he]
    rcases hk with ⟨v, rfl, rfl⟩ | ⟨f, r, rfl, rfl⟩ <;> simp

/-- A read that calls no function. -/
theorem Rel.known {P : Prog} (s : St) (c : Nat) (o : Out) (hk : Inv P s → Known P c s.tr o) :
    Rel P s ((s.emit (.req c)).emit (.rd c o)) := by
  intro h
  refine ⟨⟨?_, h.bound, ⟨⟨?_, .inl ⟨s.tr, rfl, hk h⟩⟩, ⟨Ok.free h _, trivial⟩, h.evs⟩, by simp [St.emit]⟩,
    ⟨Nat.le_refl _, fun _ _ _ _ a k h => ⟨a, k, h, fun _ => rfl⟩, [.rd c o, .req c], rfl, ?_⟩⟩
  · intro d
    have := h.cells d
    simp only [St.emit]
    cases hh : s.heap d with
    | none => rw [hh] at this; simpa [CellOk, createdIn, assignedIn, keptIn, openIn] using this
    | some k =>
      rw [hh] at this
      cases k <;> simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn] using this
  · intro d t0 ht
    cases ht
    exact .inr ⟨o, rfl⟩
  · intro d f i a k _ e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp

def KeepsInv (P : Prog) (ev : Ev') : Prop := ∀ r env e s, Rel P s (ev r env e s).2

theorem callV_rel {P : Prog} {ev : Ev'} (hv : KeepsInv P ev) (r : Bool) (f a : Val) (s : St) :
    Rel P s (callV P ev r f a s).2 := by
  unfold callV
  split
  · split
    · exact hv _ _ _ _
    · exact .refl P s
  · exact .refl P s
  · exact .refl P s

/-- The state in which the function of a derived is called. -/
theorem started_inv {P : Prog} (c : Nat) (f : Val) (i : Bool) (s : St)
    (hc : s.heap c = some (.der f i false none none)) (h : Inv P s) :
    Inv P (((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c)) := by
  have hcell := h.cells c
  rw [hc] at hcell
  obtain ⟨h1, h2, h3, h4⟩ := hcell
  have hi : i = true → keptIn P c s.tr = none := by intro e; subst e; simpa using h4.symm
  refine ⟨?_, ?_, ⟨⟨?_, s.tr, rfl, h2, ⟨i, h1, hi⟩, h3⟩, ⟨Ok.free h _, trivial⟩, h.evs⟩, by simp [St.emit]⟩
  · intro d
    have := h.cells d
    simp only [St.emit, St.put]
    by_cases hd : d = c
    · subst hd
      simp only [upd, ite_true, CellOk, createdIn, assignedIn, keptIn, openIn]
      exact ⟨h1, h2, trivial, h4⟩
    · have hd' : ¬ c = d := fun h => hd h.symm
      simp only [upd, ite_eq_right hd]
      cases hh : s.heap d with
      | none => rw [hh] at this; simpa [CellOk, createdIn, assignedIn, keptIn, openIn, hd'] using this
      | some k =>
        rw [hh] at this
        cases k <;> simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn, hd'] using this
  · intro d hd
    have := h.bound d hd
    simp only [St.emit, St.put, upd]
    split
    · rename_i e; subst e; rw [hc] at this; cases this
    · exact this
  · intro d t0 ht; cases ht; exact .inl rfl

/-- What happens when a function is called by a read (derived.server). -/
theorem call_rel {P : Prog} {ev : Ev'} (hv : KeepsInv P ev) (r : Bool) (c : Nat) (f : Val) (i : Bool) (s : St)
    (hc : s.heap c = some (.der f i false none none)) : Rel P s (readC P ev r c s).2 := by
  intro h
  have hcell := h.cells c
  rw [hc] at hcell
  obtain ⟨h1, h2, h3, h4⟩ := hcell
  have hi : i = true → keptIn P c s.tr = none := by intro e; subst e; simpa using h4.symm
  unfold readC
  simp only [hc, Bool.false_eq_true, ite_false]
  generalize hs2 : (((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c)) = s2
  have e2 : s2.heap = upd s.heap c (.der f i true none none) := by rw [← hs2]; rfl
  have t2 : s2.tr = .beg c :: .req c :: s.tr := by rw [← hs2]; rfl
  have n2 : s2.next = s.next := by rw [← hs2]; rfl
  have i2 : Inv P s2 := hs2 ▸ started_inv c f i s hc h
  obtain ⟨i3, x3⟩ := callV_rel hv r f .undef s2 i2
  generalize callV P ev r f .undef s2 = x at i3 x3
  obtain ⟨o, s3⟩ := x
  dsimp only at i3 x3 ⊢
  obtain ⟨a3, k3, h3c, hk3⟩ := x3.der c f i true none none (by simp [e2, upd])
  have hk3 := hk3 rfl
  subst hk3
  obtain ⟨L, tL, qL⟩ := x3.tr
  have qc : Quiet c L := qL c f i none none (by simp [e2, upd])
  have hcell3 := i3.cells c
  rw [h3c] at hcell3
  obtain ⟨j1, j2, j3, j4⟩ := hcell3
  have hj : i = true → keptIn P c s3.tr = none := by intro e; subst e; simpa using j4.symm
  rw [h3c]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, by simp [St.emit]⟩, ⟨?_, ?_, ?_⟩⟩
  · intro d
    have := i3.cells d
    simp only [St.emit, St.put]
    by_cases hd : d = c
    · subst hd
      simp only [upd, ite_true, finish, CellOk, createdIn, assignedIn, openIn, keptIn]
      refine ⟨j1, j2, trivial, ?_⟩
      cases i with
      | false => simp
      | true => cases hko : keeps P o <;> simp [hj]
    · have hd' : ¬ c = d := fun h => hd h.symm
      simp only [upd, ite_eq_right hd]
      cases hh : s3.heap d with
      | none => rw [hh] at this; simpa [CellOk, createdIn, assignedIn, keptIn, openIn, hd'] using this
      | some k =>
        rw [hh] at this
        cases k <;> simpa [CellOk, createdIn, assignedIn, keptIn, openIn, currentIn, hd'] using this
  · intro d hd
    have := i3.bound d hd
    simp only [St.emit, St.put, upd]
    split
    · rename_i e; subst e; rw [h3c] at this; cases this
    · exact this
  · refine ⟨⟨?_, .inr ⟨L, s.tr, ?_, qc⟩⟩, ⟨Ok.free i3 _, L, .req c :: s.tr, ?_, qc⟩, i3.evs⟩
    · intro d t0 ht; cases ht
    · simp only [St.emit, St.put]; rw [tL, t2]
    · simp only [St.put]; rw [tL, t2]
  · exact n2 ▸ x3.next
  · intro d f' i' b' a' k' hd
    by_cases hdc : d = c
    · subst hdc
      rw [hc] at hd; cases hd
      refine ⟨a3, if i && keeps P o then some o else none, ?_, fun h => by cases h⟩
      simp only [St.emit, St.put, upd, ite_true, finish]
    · obtain ⟨a4, k4, e4, q4⟩ := x3.der d f' i' b' a' k' (by simp only [e2, upd, ite_eq_right hdc]; exact hd)
      exact ⟨a4, k4, by simp only [St.emit, St.put, upd, ite_eq_right hdc]; exact e4, q4⟩
  · refine ⟨.rd c o :: .fin c o :: (L ++ [.beg c, .req c]), ?_, ?_⟩
    · simp only [St.emit, St.put]; rw [tL, t2]; simp
    · intro d f' i' a' k' hd
      have hdc : c ≠ d := by rintro rfl; rw [hc] at hd; cases hd
      have := qL d f' i' a' k' (by simp only [e2, upd, ite_eq_right (Ne.symm hdc)]; exact hd)
      intro e he
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | he | rfl | rfl
      · simp
      · simp [hdc]
      · exact this e he
      · simp [hdc]
      · simp

theorem readC_rel {P : Prog} {ev : Ev'} (hv : KeepsInv P ev) (r : Bool) (c : Nat) (s : St) :
    Rel P s (readC P ev r c s).2 := by
  cases hc : s.heap c with
  | none => unfold readC; simp only [hc]; exact .emit s _ (.inr (.inr (.inr ⟨c, false, rfl⟩)))
  | some k =>
    cases k with
    | plain v => unfold readC; simp only [hc]; exact .emit s _ (.inr (.inr (.inl ⟨c, v, rfl, hc⟩)))
    | der f i b a k =>
      cases a with
      | some w =>
        unfold readC; simp only [hc]
        refine .known s c _ fun h => ?_
        have := h.cells c; rw [hc] at this
        exact .inl ⟨w, this.2.1, rfl⟩
      | none =>
        cases k with
        | some o =>
          unfold readC; simp only [hc]
          refine .known s c _ fun h => ?_
          have := h.cells c; rw [hc] at this
          obtain ⟨h1, h2, _, h4⟩ := this
          cases i with
          | false => simp at h4
          | true => exact .inr (.inl ⟨h2, h1, by simpa using h4.symm⟩)
        | none =>
          cases b with
          | false => exact call_rel hv r c f i s hc
          | true =>
            unfold readC; simp only [hc, ite_true]
            refine .known s c _ fun h => ?_
            have := h.cells c; rw [hc] at this
            obtain ⟨h1, h2, h3, h4⟩ := this
            refine .inr (.inr ⟨h2, ?_, h3, rfl⟩)
            intro e; rw [h1] at e; cases e; simpa using h4.symm

theorem readB_rel {P : Prog} {ev : Ev'} (hv : KeepsInv P ev) (r : Bool) (b : Option Bind) (s : St) :
    Rel P s (readB P ev r b s).2 := by
  unfold readB
  split
  · exact readC_rel hv r _ s
  · exact .refl P s
  · exact .refl P s

theorem writeB_rel {P : Prog} (b : Option Bind) (v : Val) (s : St) : Rel P s (writeB b v s).2 := by
  unfold writeB
  split
  · split
    · rename_i hc; exact .write s _ _ v hc
    · rename_i hc; exact .assign s _ _ _ _ _ _ v hc
    · exact .emit s _ (.inr (.inr (.inr ⟨_, true, rfl⟩)))
  · exact .refl P s

theorem step_rel {P : Prog} {ev : Ev'} (hv : KeepsInv P ev) : KeepsInv P (step P ev) := by
  intro r env e s
  cases e with
  | var x => exact readB_rel hv _ _ _
  | set x e => exact .andThen (hv _ _ _ _) fun v s => writeB_rel _ _ _
  | fld e f => exact .andThen (hv _ _ _ _) fun v s => readB_rel hv _ _ _
  | setFld e f v => exact .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => writeB_rel _ _ _
  | bin op a b =>
    refine .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => ?_
    split <;> exact .refl P s
  | cond c a b => exact .andThen (hv _ _ _ _) fun v s => hv _ _ _ _
  | call f a => exact .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => callV_rel hv _ _ _ _
  | comp f a => exact .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => callV_rel hv _ _ _ _
  | seq a b => exact .andThen (hv _ _ _ _) fun v s => hv _ _ _ _
  | letc x e b => exact .andThen (hv _ _ _ _) fun v s => hv _ _ _ _
  | letv x e b => exact .andThen (hv _ _ _ _) fun v s => (Rel.alloc s _ _ (.inl ⟨v, rfl, rfl⟩)).trans (hv _ _ _ _)
  | letd x e b => exact .andThen (hv _ _ _ _) fun v s => (Rel.alloc s _ _ (.inr ⟨v, r, rfl, rfl⟩)).trans (hv _ _ _ _)
  | throw e => exact .andThen (hv _ _ _ _) fun v s => .refl P s
  | tryc a x b =>
    have := hv r env a s
    dsimp only [step]
    generalize ev r env a s = y at this
    obtain ⟨o, s1⟩ := y
    cases o with
    | exc v => exact this.trans (hv _ _ _ _)
    | val v => exact this
    | oom => exact this
  | log e => exact .andThen (hv _ _ _ _) fun v s => .emit s _ (.inl ⟨v, rfl⟩)
  | text e => exact .andThen (hv _ _ _ _) fun v s => .emit s _ (.inr (.inl ⟨_, rfl⟩))
  | _ => exact .refl P s

/-- Every evaluation of every program keeps the invariant. -/
theorem eval_inv (P : Prog) : ∀ n, KeepsInv P (eval P n) := by
  intro n
  induction n with
  | zero => intro r env e s; exact .refl P s
  | succ n ih => exact step_rel ih

theorem init_inv (P : Prog) : Inv P St.init :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, trivial, by simp [St.init]⟩

end SvelteSSR.Pkg05DerivedEffects09
