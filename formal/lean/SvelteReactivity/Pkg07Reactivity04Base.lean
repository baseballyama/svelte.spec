/-
  Annex D.1, package 07-reactivity-04: the evaluation of the machine `goB` without fuel (`run`), its
  equations, a proof rule for pre- and postconditions (`hoare`), the calls that a task makes (`DCall`,
  `Path`), and the propagation of an exception through them (`path_throws`).

  Clause references: sec-reactivity-error-operations, sec-flushbatch.
-/
import SvelteReactivity.Pkg07Reactivity04Machine

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V]

/-! ### Evaluation without fuel -/

section
omit [Inhabited V] [DecidableEq V]

theorem interp_mono {r1 r2 : T V X → BS V X R → Option (BS V X R)}
    (h : ∀ t st s, r1 t st = some s → r2 t st = some s) :
    ∀ (p : Pr V X R) (s : BS V X R), p.interp r1 = some s → p.interp r2 = some s
  | .done _, _, e => e
  | .call t st k, s, e => by
    simp only [Pr.interp, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨a, h1, h2⟩ := e
    exact ⟨a, h _ _ _ h1, interp_mono h (k a) s h2⟩

@[simp] theorem interp_done (r : T V X → BS V X R → Option (BS V X R)) (s : BS V X R) : (Pr.done s).interp r = some s := rfl

@[simp] theorem interp_perform (r : T V X → BS V X R → Option (BS V X R)) (t : T V X) (st : BS V X R) :
    (perform t st).interp r = r t st := by
  simp [perform, Pr.interp]

theorem interp_bind (r : T V X → BS V X R → Option (BS V X R)) (f : BS V X R → Pr V X R) :
    ∀ p : Pr V X R, (p.bind f).interp r = (p.interp r).bind (fun s => (f s).interp r)
  | .done s => rfl
  | .call t st k => by
    simp only [Pr.bind, Pr.interp, Option.bind_assoc]
    congr 1; funext s; exact interp_bind r f (k s)

/-- `? r`, then `f`, on results. -/
def seqO (r : Option (BS V X R)) (f : BS V X R → Option (BS V X R)) : Option (BS V X R) :=
  r.bind (fun s => if s.err.isSome then some s else f s)

theorem interp_seqE (r : T V X → BS V X R → Option (BS V X R)) (f : BS V X R → Pr V X R) (p : Pr V X R) :
    (p.seqE f).interp r = seqO (p.interp r) (fun s => (f s).interp r) := by
  unfold Pr.seqE seqO
  rw [interp_bind]; congr 1; funext s; split <;> rfl

theorem seqO_some {r : Option (BS V X R)} {f : BS V X R → Option (BS V X R)} {s : BS V X R} :
    seqO r f = some s ↔ (r = some s ∧ s.err ≠ none) ∨ ∃ a, r = some a ∧ a.err = none ∧ f a = some s := by
  unfold seqO
  cases r with
  | none => simp
  | some a =>
    cases h : a.err with
    | none => simp [h]; intro h1 h2; subst h1; exact absurd h h2
    | some x =>
      simp only [Option.bind_some, h, Option.isSome_some, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h1; subst h1; exact .inl ⟨rfl, by simp [h]⟩
      · rintro (h1 | ⟨b, h1, h2, _⟩)
        · exact h1.1
        · subst h1; rw [h] at h2; cases h2
end

variable (g : BG V X R)

theorem goB_succ (n : Nat) : ∀ (t : T V X) (st s : BS V X R), goB g n t st = some s → goB g (n + 1) t st = some s := by
  induction n with
  | zero => intro t st s h; simp [goB] at h
  | succ n ih => intro t st s h; rw [goB] at h ⊢; exact interp_mono ih _ _ h

theorem goB_mono {n m : Nat} (hnm : n ≤ m) {t : T V X} {st s : BS V X R} (h : goB g n t st = some s) :
    goB g m t st = some s := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact goB_succ g _ _ _ _ ih

theorem ev_unique {t : T V X} {st a b : BS V X R} (h1 : Ev g t st a) (h2 : Ev g t st b) : a = b := by
  obtain ⟨n, h1⟩ := h1; obtain ⟨m, h2⟩ := h2
  have h1 := goB_mono g (Nat.le_max_left n m) h1
  have h2 := goB_mono g (Nat.le_max_right n m) h2
  rw [h1] at h2; exact Option.some.inj h2

open Classical in
/-- The result of task `t` from the state `st`, whatever the fuel: `none` exactly when the task does not
  end (sec-annex-d-core-executable: the command runs `goB`, whose results are those of `run`). -/
noncomputable def run (t : T V X) (st : BS V X R) : Option (BS V X R) :=
  if h : ∃ s, Ev g t st s then some h.choose else none

theorem run_iff {t : T V X} {st s : BS V X R} : run g t st = some s ↔ Ev g t st s := by
  unfold run
  constructor
  · intro h; split at h
    · rename_i h'; rw [← Option.some.inj h]; exact h'.choose_spec
    · cases h
  · intro h
    have h' : ∃ s, Ev g t st s := ⟨s, h⟩
    simp only [h', ↓reduceDIte]
    exact congrArg some (ev_unique g h'.choose_spec h)

theorem run_goB {n : Nat} {t : T V X} {st s : BS V X R} (h : goB g n t st = some s) : run g t st = some s :=
  (run_iff g).2 ⟨n, h⟩

theorem interp_run : ∀ (p : Pr V X R) (s : BS V X R), p.interp (run g) = some s → ∃ n, p.interp (goB g n) = some s
  | .done _, s, h => ⟨0, h⟩
  | .call t st k, s, h => by
    simp only [Pr.interp, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨n, h1⟩ := (run_iff g).1 h1
    obtain ⟨m, h2⟩ := interp_run (k a) s h2
    exact ⟨max n m, a, goB_mono g (Nat.le_max_left _ _) h1,
      interp_mono (fun _ _ _ => goB_mono g (Nat.le_max_right _ _)) _ _ h2⟩

/-- The equation of the machine: a task is its step, whose sub-tasks are evaluated by `run`. -/
theorem run_eq (t : T V X) (st : BS V X R) : run g t st = (stepB g t st).interp (run g) := by
  apply Option.ext; intro s
  constructor
  · intro h
    obtain ⟨n, h⟩ := (run_iff g).1 h
    cases n with
    | zero => simp [goB] at h
    | succ n => rw [goB] at h; exact interp_mono (fun _ _ _ h => run_goB g h) _ _ h
  · intro h
    obtain ⟨n, h⟩ := interp_run g _ s h
    exact run_goB g (n := n + 1) (by rw [goB]; exact h)

/-! ### Pre- and postconditions -/

section
omit [Inhabited V] [DecidableEq V]

/-- `p` satisfies the postcondition `Q` if every task that it performs satisfies the precondition `J`, given
  the postcondition `K` of tasks. -/
def Pr.All (J : T V X → BS V X R → Prop) (K : T V X → BS V X R → BS V X R → Prop) (Q : BS V X R → Prop) : Pr V X R → Prop
  | .done s => Q s
  | .call t st k => J t st ∧ ∀ s, K t st s → (k s).All J K Q

variable {J : T V X → BS V X R → Prop} {K : T V X → BS V X R → BS V X R → Prop} {Q : BS V X R → Prop}

@[simp] theorem all_done (s : BS V X R) : (Pr.done s).All J K Q ↔ Q s := Iff.rfl
@[simp] theorem all_perform (t : T V X) (st : BS V X R) :
    (perform t st).All J K Q ↔ J t st ∧ ∀ s, K t st s → Q s := Iff.rfl

@[simp] theorem all_bind (f : BS V X R → Pr V X R) : ∀ (p : Pr V X R),
    (p.bind f).All J K Q ↔ p.All J K (fun s => (f s).All J K Q)
  | .done s => Iff.rfl
  | .call t st k => by
    simp only [Pr.bind, Pr.All]
    exact and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => all_bind f (k s)

@[simp] theorem all_seqE (f : BS V X R → Pr V X R) (p : Pr V X R) :
    (p.seqE f).All J K Q ↔ p.All J K (fun s => (s.err ≠ none → Q s) ∧ (s.err = none → (f s).All J K Q)) := by
  unfold Pr.seqE
  rw [all_bind]
  have : (fun s : BS V X R => (if s.err.isSome then Pr.done s else f s).All J K Q) =
      fun s => (s.err ≠ none → Q s) ∧ (s.err = none → (f s).All J K Q) := by
    funext s
    cases h : s.err <;> simp
  rw [this]

theorem Pr.All.mono {Q' : BS V X R → Prop} (hQ : ∀ s, Q s → Q' s) : ∀ {p : Pr V X R}, p.All J K Q → p.All J K Q'
  | .done _, h => hQ _ h
  | .call _ _ _, h => ⟨h.1, fun s hs => (h.2 s hs).mono hQ⟩

theorem all_interp {r : T V X → BS V X R → Option (BS V X R)}
    (hr : ∀ t st s, r t st = some s → J t st → K t st s) :
    ∀ (p : Pr V X R) (s : BS V X R), p.All J K Q → p.interp r = some s → Q s
  | .done _, s, h, e => by cases e; exact h
  | .call t st k, s, h, e => by
    simp only [Pr.interp, Option.bind_eq_some_iff] at e
    obtain ⟨a, h1, h2⟩ := e
    exact all_interp hr (k a) s (h.2 a (hr _ _ _ h1 h.1)) h2
end

/-- The proof rule of the machine: if one step of every task that satisfies its precondition satisfies the
  postcondition, given that the tasks it performs do, then so does every evaluation. -/
theorem hoare {J : T V X → BS V X R → Prop} {K : T V X → BS V X R → BS V X R → Prop}
    (h : ∀ t st, J t st → (stepB g t st).All J K (K t st)) {t : T V X} {st s : BS V X R}
    (hr : run g t st = some s) (hj : J t st) : K t st s := by
  obtain ⟨n, hn⟩ := (run_iff g).1 hr
  clear hr
  induction n generalizing t st s with
  | zero => simp [goB] at hn
  | succ n ih => rw [goB] at hn; exact all_interp (J := J) (K := K) (r := goB g n) (fun t st s h1 h2 => ih h2 h1) _ _ (h t st hj) hn

section
omit [Inhabited V] [DecidableEq V]

theorem all_and {J : T V X → BS V X R → Prop} {K K' : T V X → BS V X R → BS V X R → Prop} {Q Q' : BS V X R → Prop} :
    ∀ {p : Pr V X R}, p.All J K Q → p.All (fun _ _ => True) (fun t st s => K t st s ∧ K' t st s) Q' →
      p.All J (fun t st s => K t st s ∧ K' t st s) (fun s => Q s ∧ Q' s)
  | .done _, h, h' => ⟨h, h'⟩
  | .call _ _ _, h, h' => ⟨h.1, fun s hs => all_and (h.2 s hs.1) (h'.2 s hs)⟩

theorem all_true {K : T V X → BS V X R → BS V X R → Prop} {Q : BS V X R → Prop} (hQ : ∀ s, Q s) :
    ∀ (p : Pr V X R), p.All (fun _ _ => True) K Q
  | .done s => hQ s
  | .call _ _ k => ⟨trivial, fun s _ => all_true hQ (k s)⟩
end

/-- A further postcondition `K'`, given that all tasks satisfy `J` and `K`. -/
theorem hoare_add {J : T V X → BS V X R → Prop} {K K' : T V X → BS V X R → BS V X R → Prop}
    (h : ∀ t st, J t st → (stepB g t st).All J K (K t st))
    (h' : ∀ t st, J t st → (stepB g t st).All (fun _ _ => True) (fun t st s => K t st s ∧ K' t st s) (K' t st))
    {t : T V X} {st s : BS V X R} (hr : run g t st = some s) (hj : J t st) : K' t st s :=
  (hoare g (J := J) (K := fun t st s => K t st s ∧ K' t st s) (fun t st hj => all_and (h t st hj) (h' t st hj)) hr hj).2

/-! ### The calls of a task -/

/-- `p` performs the task of `c` when the tasks before it end, and goes on with `k`. -/
inductive PCall : Pr V X R → T V X × BS V X R → (BS V X R → Pr V X R) → Prop
  | head (t : T V X) (st : BS V X R) (k : BS V X R → Pr V X R) : PCall (.call t st k) (t, st) k
  | tail {t : T V X} {st s : BS V X R} {k k' : BS V X R → Pr V X R} {c : T V X × BS V X R} :
      run g t st = some s → PCall (k s) c k' → PCall (.call t st k) c k'

/-- The task of `c` performs that of `c'` itself, not through another task. -/
def DCall (c c' : T V X × BS V X R) : Prop := ∃ k, PCall g (stepB g c.1 c.2) c' k

/-- The task of `c` performs that of `c'`, itself or through tasks, where each task and the next one are
  related by `A`. -/
inductive Path (A : T V X → T V X → Prop) : T V X × BS V X R → T V X × BS V X R → Prop
  | refl (c : T V X × BS V X R) : Path A c c
  | step {a b c : T V X × BS V X R} : A a.1 b.1 → DCall g a b → Path A b c → Path A a c

/-- Every task that `p` performs satisfies the precondition. -/
theorem pcall_pre {J : T V X → BS V X R → Prop} {K : T V X → BS V X R → BS V X R → Prop} {Q : BS V X R → Prop}
    (hk : ∀ t st s, run g t st = some s → J t st → K t st s) {p : Pr V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R}
    (h : PCall g p c k) (hp : p.All J K Q) : J c.1 c.2 := by
  induction h with
  | head => exact hp.1
  | tail hr _ ih => exact ih (hp.2 _ (hk _ _ _ hr hp.1))

theorem path_pre {J : T V X → BS V X R → Prop} {K : T V X → BS V X R → BS V X R → Prop}
    (h : ∀ t st, J t st → (stepB g t st).All J K (K t st)) {A : T V X → T V X → Prop} {c c' : T V X × BS V X R}
    (hc : Path g A c c') (hj : J c.1 c.2) : J c'.1 c'.2 := by
  induction hc with
  | refl => exact hj
  | step _ hd _ ih => obtain ⟨k, hk⟩ := hd; exact ih (pcall_pre g (fun _ _ _ hr hj => hoare g h hr hj) hk (h _ _ hj))

theorem Path.trans {A : T V X → T V X → Prop} {a b c : T V X × BS V X R} (h1 : Path g A a b) (h2 : Path g A b c) : Path g A a c := by
  induction h1 with
  | refl => exact h2
  | step ha hd _ ih => exact .step ha hd (ih h2)

theorem Path.mono {A B : T V X → T V X → Prop} (hAB : ∀ t t', A t t' → B t t') {a b : T V X × BS V X R} (h : Path g A a b) : Path g B a b := by
  induction h with
  | refl => exact .refl _
  | step ha hd _ ih => exact .step (hAB _ _ ha) hd ih

theorem pcall_bind {f : BS V X R → Pr V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R}
    {p : Pr V X R} : PCall g (p.bind f) c k →
      (∃ k', PCall g p c k' ∧ k = fun s => (k' s).bind f) ∨ ∃ s, p.interp (run g) = some s ∧ PCall g (f s) c k := by
  induction p with
  | done s => exact fun h => .inr ⟨s, rfl, h⟩
  | call t st k0 ih =>
    intro h
    generalize hq : (Pr.call t st k0).bind f = q at h
    cases h with
    | head => cases hq; exact .inl ⟨k0, .head _ _ _, rfl⟩
    | @tail _ _ s _ _ _ hr h =>
      cases hq
      rcases ih s h with ⟨k', h1, h2⟩ | ⟨a, h1, h2⟩
      · exact .inl ⟨k', .tail hr h1, h2⟩
      · exact .inr ⟨a, by simp only [Pr.interp, hr, Option.bind_some]; exact h1, h2⟩

theorem pcall_done {s : BS V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R} : ¬ PCall g (.done s) c k := by
  intro h; cases h

theorem pcall_perform {t : T V X} {st : BS V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R}
    (h : PCall g (perform t st) c k) : c = (t, st) ∧ k = .done := by
  cases h with
  | head => exact ⟨rfl, rfl⟩
  | tail _ h => cases h

/-- `pcall_bind` for `? p`, then `f`. -/
theorem pcall_seqE {f : BS V X R → Pr V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R} {p : Pr V X R}
    (h : PCall g (p.seqE f) c k) :
    (∃ k', PCall g p c k' ∧ k = fun s => (k' s).seqE f) ∨ ∃ s, p.interp (run g) = some s ∧ s.err = none ∧ PCall g (f s) c k := by
  rcases pcall_bind g h with h | ⟨s, h1, h2⟩
  · exact .inl h
  · split at h2
    · exact absurd h2 (pcall_done g)
    · rename_i he; exact .inr ⟨s, h1, by simpa using he, h2⟩

/-- A step ends if the tasks that it performs end. -/
theorem interp_total : ∀ (p : Pr V X R), (∀ c k, PCall g p c k → ∃ s, run g c.1 c.2 = some s) →
    ∃ s, p.interp (run g) = some s
  | .done s, _ => ⟨s, rfl⟩
  | .call t st k, h => by
    obtain ⟨a, ha⟩ := h _ _ (.head t st k)
    obtain ⟨s, hs⟩ := interp_total (k a) (fun c k' hc => h c k' (.tail ha hc))
    exact ⟨s, by simp only [Pr.interp, ha, Option.bind_some]; exact hs⟩

/-- A task ends if the tasks that it performs end. -/
theorem run_total {t : T V X} {st : BS V X R} (h : ∀ c, DCall g (t, st) c → ∃ s, run g c.1 c.2 = some s) :
    ∃ s, run g t st = some s := by
  rw [run_eq]
  exact interp_total g _ (fun c k hc => h c ⟨k, hc⟩)

/-- A step does not end if a task that it performs does not. -/
theorem pcall_none {p : Pr V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R} (h : PCall g p c k)
    (hn : run g c.1 c.2 = none) : p.interp (run g) = none := by
  induction h with
  | head t st k => simp only [Pr.interp]; rw [hn]; rfl
  | tail hr _ ih => simp only [Pr.interp, hr, Option.bind_some]; exact ih hn

/-- The result of a step is that of its continuation after a task that it performs. -/
theorem pcall_run {p : Pr V X R} {c : T V X × BS V X R} {k : BS V X R → Pr V X R} {s : BS V X R} (h : PCall g p c k)
    (hs : run g c.1 c.2 = some s) : p.interp (run g) = (k s).interp (run g) := by
  induction h with
  | head t st k => simp only [Pr.interp]; rw [hs]; rfl
  | tail hr _ ih => simp only [Pr.interp, hr, Option.bind_some]; exact ih hs

theorem path_none {A : T V X → T V X → Prop} {c c' : T V X × BS V X R} (h : Path g A c c') (hn : run g c'.1 c'.2 = none) :
    run g c.1 c.2 = none := by
  induction h with
  | refl => exact hn
  | step _ hd _ ih => obtain ⟨k, hk⟩ := hd; rw [run_eq]; exact pcall_none g hk (ih hn)

/-! ### The step of each task -/

theorem step_invoke (x : Err X) (a : Option Nat) (st : BS V X R) : stepB g (T.invoke x a) st =
    (match a with
    | none => perform (.up x none) st
    | some e => if st.m.dead e then .done st else perform (.up x (some e)) st) := rfl

theorem step_up (x : Err X) (a : Option Nat) (st : BS V X R) : stepB g (T.up x a) st =
    (match a with
    | none => .done (st.throwing (some x))
    | some e =>
      if liveB g st e then
        if ranB st.m e then
          Pr.bind (perform (.handle e x) st) (fun s => match s.err with
            | none => .done s
            | some y => perform (.up y (parentOf s.m e)) (s.throwing none))
        else .done (st.throwing (some x))
      else perform (.up x (parentOf st.m e)) st) := rfl

theorem step_handle (b : Nat) (x : Err X) (st : BS V X R) : stepB g (T.handle b x) st =
    (let st1 := st.emit (.pass b x)
    if (match st.m.effs b with | some r => (g.handler r.t).able | none => false) then
      Pr.seqE (perform (.kids (kidsOf st.m b)) (st1.up (clearKids b))) (fun s => .done { s with tasks := s.tasks ++ [(b, x)] })
    else .done (st1.throwing (some x))) := rfl

theorem step_tear (e : Nat) (st : BS V X R) : stepB g (T.tear e) st =
    (match st.m.effs e with
    | none => .done st
    | some r =>
      if r.td.isSome then
        let st1 := (st.up (teardownE g.mg e)).emit (.td e)
        match st.tx e with
        | some x => perform (.invoke (.user x) r.parent) st1
        | none => .done st1
      else .done st) := rfl

theorem step_kids (cs : List Nat) (st : BS V X R) : stepB g (T.kids cs) st =
    (match cs with
    | [] => .done st
    | c :: cs =>
      if kindOf g st.m c = some .root then perform (.kids cs) (st.up (detach c))
      else Pr.seqE (perform (.destroy c) st) (perform (.kids cs))) := rfl

theorem step_destroy (e : Nat) (st : BS V X R) : stepB g (T.destroy e) st =
    (if st.m.live e then
      Pr.seqE (perform (.kids (kidsOf st.m e)) { st with m := clearKids e st.m, dying := fset st.dying e true }) (fun s =>
      Pr.seqE (perform (.tear e) s) (fun s => .done (s.up (markDead e))))
    else .done st) := rfl

theorem step_run (e : Nat) (st : BS V X R) : stepB g (T.run e) st =
    (if st.m.live e then
      Pr.seqE (perform (.kids (kidsOf st.m e)) (st.up (clearKids e))) (fun s =>
      Pr.seqE (perform (.tear e) s) (fun s =>
        match s.m.effs e with
        | none => .done s
        | some r => if r.dead then .done s else perform (.exec (g.prog r.t)) ((s.up (startRun g.mg e)).emit (.run e))))
    else .done st) := rfl

theorem step_spawn (par : Option Nat) (t : Nat) (st : BS V X R) : stepB g (T.spawn par t) st =
    (let c := st.m.next
    let st1 := st.up (createP par t)
    if g.kind t = .user then .done (st1.up (fun m => attachB c (schedule (ensureBatch m) c)))
    else
      Pr.bind (perform (.exec (g.prog t)) ((st1.up (startRun g.mg c)).emit (.run c))) (fun s =>
        match s.err with
        | none => .done (s.up (attachB c))
        | some x =>
          let s0 := s.throwing none
          if g.kind t = .boundary then
            Pr.bind (perform (.handle c x) (s0.up (setRan c false))) (fun s => match s.err with
              | none => .done ((s.up (setRan c true)).up (attachB c))
              | some y => Pr.bind (perform (.destroy c) (s.throwing none)) (fun s => .done (s.throwing (some (s.err.getD y)))))
          else Pr.bind (perform (.destroy c) s0) (fun s => .done (s.throwing (some (s.err.getD x)))))) := rfl

theorem step_visits (es : List Nat) (fs : List (List Nat)) (st : BS V X R) : stepB g (T.visits es fs) st =
    (match es with
    | [] => .done (st.up (fun m => { m with frames := fs }))
    | e :: es =>
      let st1 := st.up (fun m => { m with frames := es :: fs })
      if st.m.live e then
        let r := isDirtyE g.mg e st1.m
        if r.1 then Pr.seqE (perform (.run e) { st1 with m := r.2 }) (perform (.visits es fs))
        else perform (.visits es fs) { st1 with m := r.2 }
      else perform (.visits es fs) st1) := rfl

theorem step_round  (st : BS V X R) : stepB g (T.round) st =
    (let l := visitList g st.m
    let us := l.filter (isUser g st.m)
    let fs := st.m.frames
    Pr.seqE (perform (.visits (l.filter (fun e => !isUser g st.m e)) (us :: fs)) (st.up (fun m => { m with sched := [] }))) (fun s =>
      if s.m.sched = [] then perform (.visits us fs) s
      else .done (s.up (fun m => { m with sched := us.filter (fun e => !m.sched.contains e) ++ m.sched, frames := fs })))) := rfl

theorem step_flush  (st : BS V X R) : stepB g (T.flush) st =
    (let fs := st.m.frames
    let stop (s : BS V X R) : Pr V X R := .done (dropB fs s)
    let loop (s : BS V X R) : Pr V X R :=
      Pr.bind (perform .round s) (fun s => if s.err.isSome then stop s else perform .flush s)
    if st.m.sched = [] then .done (st.up (fun m => { m with bopen := false }))
    else if g.limit < st.m.count then
      let st1 := (tick st).emit .exceeded
      if g.hard < st.m.count then stop (st1.throwing (some .depth))
      else Pr.bind (perform (.invoke .depth st.m.sched.getLast?) st1) (fun s => if s.err.isSome then stop s else loop s)
    else loop (tick st)) := rfl

theorem step_tasks  (st : BS V X R) : stepB g (T.tasks) st =
    (match st.tasks with
    | [] => .done st
    | (b, x) :: ts =>
      let st1 := { st with tasks := ts }
      match st.m.effs b with
      | none => perform .tasks st1
      | some r =>
        if r.dead || st.dying b then perform .tasks st1 else
        let h := g.handler r.t
        let failed (s : BS V X R) : Pr V X R :=
          match h.failed with
          | none => perform .tasks s
          | some t =>
            if !s.m.live b || s.dying b then perform .tasks s else
            Pr.bind (perform (.spawn (some b) t) s) (fun s => match s.err with
              | none => perform .tasks s
              | some y => Pr.seqE (perform (.invoke y (parentOf s.m b)) (s.throwing none)) (perform .tasks))
        match h.onerror with
        | none => failed st1
        | some f =>
          let s := (st1.emit (.onerror b x)).up (wrList g.mg (f x).1)
          match (f x).2 with
          | none => failed s
          | some y => Pr.seqE (perform (.invoke y (parentOf s.m b)) s) failed) := rfl

theorem step_sync  (st : BS V X R) : stepB g (T.sync) st =
    (Pr.seqE (perform .tasks st) (fun s =>
      if s.m.sched = [] then .done s
      else Pr.bind (perform .flush (startBatch s)) (fun s => Pr.seqE (.done (endBatch s)) (perform .sync)))) := rfl

theorem step_ret (td : Option (List (Nat × V))) (tx : Option X) (st : BS V X R) : stepB g (.exec (.ret td tx)) st =
    (match st.m.stk with
      | [] => .done st
      | f :: _ =>
        if st.m.dead f.e then
          match td with
          | none => .done (st.up (commitRun g.mg none))
          | some ws =>
            match tx with
            | some x => perform (.invoke (.user x) (parentOf st.m f.e)) (((st.up (commitRun g.mg none)).up (wrList g.mg ws)).emit (.td f.e))
            | none => .done (((st.up (commitRun g.mg none)).up (wrList g.mg ws)).emit (.td f.e))
        else .done { st with m := commitRun g.mg td st.m, tx := fset st.tx f.e (if td.isSome then tx else none) }) := rfl

theorem step_throw (x : Err X) (st : BS V X R) : stepB g (.exec (.throw x)) st =
    (match st.m.stk with
      | [] => .done (st.throwing (some x))
      | f :: _ =>
        if ranB st.m f.e || isUser g st.m f.e then perform (.invoke x (some f.e)) (st.up popRun)
        else .done ((st.up popRun).throwing (some x))) := rfl

theorem step_read (s : Sig) (k : Except X V → BP V X) (st : BS V X R) : stepB g (.exec (.read s k)) st =
    perform (.exec (k (readE g.mg (tracksTop g.mg st.m) s st.m).2)) { st with m := (readE g.mg (tracksTop g.mg st.m) s st.m).1 } := rfl

theorem step_readU (s : Sig) (k : Except X V → BP V X) (st : BS V X R) : stepB g (.exec (.readU s k)) st =
    perform (.exec (k (readE g.mg false s st.m).2)) { st with m := (readE g.mg false s st.m).1 } := rfl

theorem step_write (i : Nat) (v : V) (next : BP V X) (st : BS V X R) : stepB g (.exec (.write i v next)) st =
    perform (.exec next) (st.up (fun m => wr g.mg (tracksTop g.mg m) m i v)) := rfl

theorem step_assign (d : Nat) (v : V) (next : BP V X) (st : BS V X R) : stepB g (.exec (.assign d v next)) st =
    perform (.exec next) (st.up (asgE g.mg d v)) := rfl

theorem step_exec_spawn (t : Nat) (k : Except (Err X) Nat → BP V X) (st : BS V X R) : stepB g (.exec (.spawn t k)) st =
    Pr.bind (perform (.spawn (topEff st.m) t) st) (fun s =>
      perform (.exec (k (match s.err with | some x => .error x | none => .ok st.m.next))) (s.throwing none)) := rfl

theorem step_exec_destroy (e : Nat) (k : Option (Err X) → BP V X) (st : BS V X R) : stepB g (.exec (.destroy e k)) st =
    Pr.bind (perform (.destroy e) st) (fun s => perform (.exec (k s.err)) (s.throwing none)) := rfl

theorem step_exec_flush (k : Option (Err X) → BP V X) (st : BS V X R) : stepB g (.exec (.flush k)) st =
    Pr.bind (perform .sync st) (fun s => perform (.exec (k s.err)) (s.throwing none)) := rfl

/-! ### Exceptions that end the caller -/

/-- `s'` is `s` after the ends of flushes by an exception (step 3.b of sec-flushbatch): the exception is the
  same, nothing ran, the effects are the same, and each such flush has dropped its batch. -/
structure Dropped (s s' : BS V X R) : Prop where
  err : s'.err = s.err
  effs : s'.m.effs = s.m.effs
  next : s'.m.next = s.m.next
  d : s'.m.d = s.m.d
  stk : s'.m.stk = s.m.stk
  tasks : s'.tasks = s.tasks
  dying : s'.dying = s.dying
  tx : s'.tx = s.tx
  log : ∃ n, s'.log = s.log ++ List.replicate n .dropped
  sched : s'.m.sched = s.m.sched ∨ s'.m.sched = []

omit [Inhabited V] [DecidableEq V] in
theorem Dropped.refl (s : BS V X R) : Dropped s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨0, by simp⟩, .inl rfl⟩

omit [Inhabited V] [DecidableEq V] in
theorem Dropped.trans {a b c : BS V X R} (h1 : Dropped a b) (h2 : Dropped b c) : Dropped a c := by
  refine ⟨h2.err.trans h1.err, h2.effs.trans h1.effs, h2.next.trans h1.next, h2.d.trans h1.d, h2.stk.trans h1.stk,
    h2.tasks.trans h1.tasks, h2.dying.trans h1.dying, h2.tx.trans h1.tx, ?_, ?_⟩
  · obtain ⟨n, h1⟩ := h1.log; obtain ⟨m, h2⟩ := h2.log
    exact ⟨n + m, by rw [h2, h1, List.append_assoc, List.replicate_append_replicate]⟩
  · rcases h2.sched with h | h
    · rcases h1.sched with h' | h'
      · exact .inl (h.trans h')
      · exact .inr (h.trans h')
    · exact .inr h

omit [Inhabited V] [DecidableEq V] in
theorem dropB_dropped (fs : List (List Nat)) (s : BS V X R) : Dropped s (dropB fs s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨1, rfl⟩, .inr rfl⟩

/-- An exception of the task that `p` performs ends `p`, with that exception. -/
def Passes (k : BS V X R → Pr V X R) : Prop := ∀ s, s.err ≠ none → ∃ s', k s = .done s' ∧ Dropped s s'

/-- The tasks of a flush that call the functions of effects and destroy effects: FlushBatch, a round, a
  traversal, RunEffect, DestroyEffect and DestroyEffectChildren (sec-flushbatch, sec-processbatch,
  sec-runeffect, sec-destroyeffect), and Flush. -/
def FT : T V X → Prop
  | .flush | .round | .visits _ _ | .run _ | .destroy _ | .kids _ | .sync => True
  | _ => False

omit [Inhabited V] [DecidableEq V] in
theorem passes_done : Passes (V := V) (X := X) (R := R) .done := fun s _ => ⟨s, rfl, .refl s⟩

omit [Inhabited V] [DecidableEq V] in
theorem passes_bind {k : BS V X R → Pr V X R} {f : BS V X R → Pr V X R} (h : Passes k) (hf : Passes f) :
    Passes (fun s => (k s).bind f) := by
  intro s hs
  obtain ⟨a, h1, h2⟩ := h s hs
  obtain ⟨b, h3, h4⟩ := hf a (by rw [h2.err]; exact hs)
  exact ⟨b, by simp only [h1, Pr.bind]; exact h3, h2.trans h4⟩

theorem all_passes_bind {p : Pr V X R} {f : BS V X R → Pr V X R} (hp : ∀ c k, PCall g p c k → Passes k) (hf : Passes f)
    (h : ∀ s c k, PCall g (f s) c k → Passes k) : ∀ c k, PCall g (p.bind f) c k → Passes k := by
  intro c k hc
  rcases pcall_bind g hc with ⟨k', h1, h2⟩ | ⟨s, _, h2⟩
  · rw [h2]; exact passes_bind (hp c k' h1) hf
  · exact h s c k h2

theorem all_passes_seqE {p : Pr V X R} {f : BS V X R → Pr V X R} (hp : ∀ c k, PCall g p c k → Passes k)
    (h : ∀ s c k, PCall g (f s) c k → Passes k) : ∀ c k, PCall g (p.seqE f) c k → Passes k := by
  refine all_passes_bind g hp (fun s hs => ⟨s, ?_, .refl s⟩) (fun s c k hc => ?_)
  · cases h : s.err with
    | none => exact absurd h hs
    | some x => rfl
  · split at hc
    · exact absurd hc (pcall_done g)
    · exact h s c k hc

theorem all_passes_perform (t : T V X) (st : BS V X R) : ∀ c k, PCall g (perform t st) c k → Passes k := by
  intro c k h; rw [(pcall_perform g h).2]; exact passes_done

theorem all_passes_done (s : BS V X R) : ∀ c k, PCall g (.done s) c k → Passes k := fun _ _ h => absurd h (pcall_done g)

/-- Every exception of a task that one of the tasks `FT` performs ends that task. -/
theorem ft_passes {t : T V X} (h : FT t) (st : BS V X R) : ∀ c k, PCall g (stepB g t st) c k → Passes k := by
  have loop : ∀ s : BS V X R, ∀ c k, PCall g ((perform .round s).bind (fun s =>
      if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) c k → Passes k := by
    intro s
    refine all_passes_bind g (all_passes_perform g _ _) (fun s hs => ⟨dropB st.m.frames s, ?_, dropB_dropped _ _⟩) (fun s => ?_)
    · cases h : s.err with
      | none => exact absurd h hs
      | some x => rfl
    · split
      · exact all_passes_done g _
      · exact all_passes_perform g _ _
  cases t with
  | flush =>
    rw [step_flush]; dsimp only
    split
    · exact all_passes_done g _
    split
    · split
      · exact all_passes_done g _
      · refine all_passes_bind g (all_passes_perform g _ _) (fun s hs => ⟨dropB st.m.frames s, ?_, dropB_dropped _ _⟩) (fun s => ?_)
        · cases h : s.err with
          | none => exact absurd h hs
          | some x => rfl
        · split
          · exact all_passes_done g _
          · exact loop s
    · exact loop _
  | round =>
    rw [step_round]; dsimp only
    refine all_passes_seqE g (all_passes_perform g _ _) (fun s => ?_)
    split
    · exact all_passes_perform g _ _
    · exact all_passes_done g _
  | visits es fs =>
    rw [step_visits]
    cases es with
    | nil => exact all_passes_done g _
    | cons e es =>
      dsimp only; split
      · split
        · exact all_passes_seqE g (all_passes_perform g _ _) (fun s => all_passes_perform g _ _)
        · exact all_passes_perform g _ _
      · exact all_passes_perform g _ _
  | run e =>
    rw [step_run]; split
    · refine all_passes_seqE g (all_passes_perform g _ _) (fun s => all_passes_seqE g (all_passes_perform g _ _) (fun s => ?_))
      split
      · exact all_passes_done g _
      · split
        · exact all_passes_done g _
        · exact all_passes_perform g _ _
    · exact all_passes_done g _
  | destroy e =>
    rw [step_destroy]; split
    · exact all_passes_seqE g (all_passes_perform g _ _) (fun s => all_passes_seqE g (all_passes_perform g _ _) (fun s => all_passes_done g _))
    · exact all_passes_done g _
  | kids cs =>
    rw [step_kids]
    cases cs with
    | nil => exact all_passes_done g _
    | cons c cs =>
      dsimp only; split
      · exact all_passes_perform g _ _
      · exact all_passes_seqE g (all_passes_perform g _ _) (fun s => all_passes_perform g _ _)
  | sync =>
    rw [step_sync]
    refine all_passes_seqE g (all_passes_perform g _ _) (fun s => ?_)
    split
    · exact all_passes_done g _
    · refine all_passes_bind g (all_passes_perform g _ _) (fun s hs => ⟨endBatch s, ?_, ?_⟩) (fun s => ?_)
      · unfold Pr.seqE Pr.bind
        have he : (endBatch s).err = s.err := by unfold endBatch; split <;> rfl
        cases h : s.err with
        | none => exact absurd h hs
        | some x => simp [he, h]
      · unfold endBatch; split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨0, by simp [BS.up]⟩, .inl rfl⟩
        · exact .refl s
      · exact all_passes_seqE g (all_passes_done g _) (fun s => all_passes_perform g _ _)
  | _ => cases h

/-- Whether the task is the rest of a function. -/
def IsEx : T V X → Prop
  | .exec _ => True
  | _ => False

/-- The task `t` performs `t'` as part of a flush or of a destruction, or `t'` is what remains of the function
  `t` after one more step. In both cases an exception of `t'` is one of `t`: no user code can catch it in
  between. -/
def ET (t t' : T V X) : Prop := FT t ∨ (IsEx t ∧ IsEx t')

/-- After a step of a function, what remains of it decides how it ends. -/
theorem exec_last {p : BP V X} {st : BS V X R} {q : BP V X} {st' : BS V X R} {k : BS V X R → Pr V X R}
    (h : PCall g (stepB g (.exec p) st) (.exec q, st') k) : k = .done := by
  have hb : ∀ {t : T V X} {s : BS V X R} {f : BS V X R → Pr V X R} (_ : ¬ IsEx t)
      (_ : ∀ s, ∃ q s', f s = perform (.exec q) s'), PCall g ((perform t s).bind f) (.exec q, st') k → k = .done := by
    intro t s f ht hf h
    rcases pcall_bind g h with ⟨k', h1, _⟩ | ⟨a, _, h1⟩
    · have := (pcall_perform g h1).1; cases this; exact absurd trivial ht
    · obtain ⟨q1, s1, h2⟩ := hf a; rw [h2] at h1; exact (pcall_perform g h1).2
  cases p with
  | ret td tx =>
    rw [step_ret] at h; repeat' split at h
    all_goals first | exact absurd h (pcall_done g) | exact (pcall_perform g h).2
  | throw x =>
    rw [step_throw] at h; repeat' split at h
    all_goals first | exact absurd h (pcall_done g) | exact (pcall_perform g h).2
  | read s k => rw [step_read] at h; exact (pcall_perform g h).2
  | readU s k => rw [step_readU] at h; exact (pcall_perform g h).2
  | write i v n => rw [step_write] at h; exact (pcall_perform g h).2
  | assign i v n => rw [step_assign] at h; exact (pcall_perform g h).2
  | spawn t k => rw [step_exec_spawn] at h; exact hb (by simp [IsEx]) (fun s => ⟨_, _, rfl⟩) h
  | destroy t k => rw [step_exec_destroy] at h; exact hb (by simp [IsEx]) (fun s => ⟨_, _, rfl⟩) h
  | flush k => rw [step_exec_flush] at h; exact hb (by simp [IsEx]) (fun s => ⟨_, _, rfl⟩) h

theorem et_passes {t t' : T V X} (h : ET t t') {st st' : BS V X R} {k : BS V X R → Pr V X R}
    (hk : PCall g (stepB g t st) (t', st') k) : Passes k := by
  rcases h with h | ⟨h1, h2⟩
  · exact ft_passes g h st _ k hk
  · cases t <;> first | cases h1; done | skip
    cases t' <;> first | cases h2; done | skip
    rw [exec_last g hk]; exact passes_done

/-- **An exception ends every task between the operation and its throw** (sec-flushbatch, step 3.b). If the task of `c` performs that of
  `c'` through the tasks of a flush or of a destruction, and `c'` ends with an exception, then `c` ends with
  the same exception, and nothing runs in between. -/
theorem path_throws {c c' : T V X × BS V X R} (h : Path g ET c c') {s : BS V X R} (hs : run g c'.1 c'.2 = some s)
    (he : s.err ≠ none) : ∃ s', run g c.1 c.2 = some s' ∧ Dropped s s' := by
  induction h with
  | refl => exact ⟨s, hs, .refl s⟩
  | step ha hd _ ih =>
    obtain ⟨a, h1, h2⟩ := ih hs
    obtain ⟨k, hk⟩ := hd
    obtain ⟨b, h3, h4⟩ := et_passes g ha hk a (by rw [h2.err]; exact he)
    refine ⟨b, ?_, h2.trans h4⟩
    rw [run_eq, pcall_run g hk h1, h3]; rfl

/-- A function ends as what remains of it after some steps ends. -/
theorem fn_run {c c' : T V X × BS V X R} (h : Path g (fun t t' => IsEx t ∧ IsEx t') c c') : run g c.1 c.2 = run g c'.1 c'.2 := by
  induction h with
  | refl => rfl
  | @step a b c ha hd _ ih =>
    obtain ⟨ta, sa⟩ := a; obtain ⟨tb, sb⟩ := b
    obtain ⟨k, hk⟩ := hd
    rw [← ih]
    obtain ⟨h1, h2⟩ := ha
    cases ta <;> first | cases h1; done | skip
    cases tb <;> first | cases h2; done | skip
    have hl := exec_last g hk
    show run g _ sa = run g _ sb
    cases hr : run g _ sb with
    | none => rw [run_eq]; exact pcall_none g hk hr
    | some s => rw [run_eq, pcall_run g hk hr, hl]; rfl

end SvelteReactivity.Pkg07Reactivity04
