/-
  Annex D.1, package 07-reactivity-11: the machine of `Pkg07Reactivity11Machine.lean` and the
  requirements: every read of every teardown of every program is as `Pkg07Reactivity11Reqs.lean` says,
  and a teardown records no dependency.

  Clause references: reactivity.inv.teardown-view, reactivity.effect.teardown-own-writes, sec-runteardown.
-/
import SvelteReactivity.Pkg07Reactivity11Reqs

namespace SvelteReactivity.Pkg07Reactivity11

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects06 (valueOf)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V] {P : Prg V}

/-! ### Every program -/

/-- **Every read of a teardown in every program** (reactivity.inv.teardown-view): whatever the functions
  of the effects do, `flushSync()` at any depth included, after any task from any state, a read `rd s v`
  of the history has the value that `Sees` determines. The state holds the proof that it is one of
  `Run`, so the other theorems of `Pkg07Reactivity11Reqs.lean` apply to it in the same way. -/
theorem machine_teardown_view (n : Nat) (t : Task V) (m : M P) {A B : List (Ev V)} {s : Sig} {v : V}
    (hs : (go P n t m).1.c.1.log = A ++ .rd s v :: B) :
    ∃ f, Sees P.vals A f ∧ (∀ f', Sees P.vals A f' → f' = f) ∧ v = valueOf P.g f s :=
  teardown_view_inv P.acyclic P.std (go P n t m).1.c.2 hs

/-- As `machine_teardown_view`, for a whole program from the start. -/
theorem program_teardown_view (fuel : Nat) (l : List (Fn V)) {A B : List (Ev V)} {s : Sig} {v : V}
    (hs : (runAll P fuel l (M.init P)).c.1.log = A ++ .rd s v :: B) :
    ∃ f, Sees P.vals A f ∧ (∀ f', Sees P.vals A f' → f' = f) ∧ v = valueOf P.g f s :=
  teardown_view_inv P.acyclic P.std (runAll P fuel l (M.init P)).c.2 hs

/-- What the function of a teardown gets from a read is what the history records: the value of the
  theorems. -/
theorem callTd_read (s : Sig) (k : V → Td V) (m : M P) :
    ∃ v m', M.callTd (.read s k) m = M.callTd (k v) m' ∧ m'.c.1.log = m.c.1.log ++ [.rd s v] :=
  ⟨_, _, rfl, rfl⟩

/-! ### A teardown records nothing -/

/-- Nothing that depends on the reads of a reaction has changed: the [[Deps]] of the effects and the
  deriveds, the [[Reactions]] of the signals, which deriveds are connected, and the [[Reads]] of the runs
  in progress. -/
structure SameDeps (m m' : M P) : Prop where
  effs : ∀ e, (m'.effs e).deps = (m.effs e).deps
  ders : m'.c.1.ds.deps = m.c.1.ds.deps
  rx : m'.c.1.ds.rx = m.c.1.ds.rx
  conn : m'.c.1.ds.conn = m.c.1.ds.conn
  runs : m'.runs.map (fun r => (r.e, r.reads)) = m.runs.map (fun r => (r.e, r.reads))

theorem SameDeps.refl (m : M P) : SameDeps m m := ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem SameDeps.trans {a b c : M P} (h : SameDeps a b) (h' : SameDeps b c) : SameDeps a c :=
  ⟨fun e => (h'.effs e).trans (h.effs e), h'.ders.trans h.ders, h'.rx.trans h.rx, h'.conn.trans h.conn,
    h'.runs.trans h.runs⟩

theorem mod_status (m : M P) (e : Nat) (f : ER V → Status) :
    SameDeps m (m.mod e (fun x => { x with status := f x })) := by
  refine ⟨fun x => ?_, rfl, rfl, rfl, rfl⟩
  show (fset m.effs e _ x).deps = _
  by_cases h : x = e
  · subst h; rw [fset_same]
  · rw [fset_ne _ _ h]

theorem ensure_ds (c : Core V) : c.ensure.ds = c.ds := by
  unfold Core.ensure; cases c.cur <;> rfl

theorem store_ds (g : Graph V) (i : Nat) (v : V) (c : Core V) : (c.store g i v).ds.deps = c.ds.deps ∧
    (c.store g i v).ds.rx = c.ds.rx ∧ (c.store g i v).ds.conn = c.ds.conn := by
  unfold Core.store SvelteReactivity.set
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem tdWrite_ds (g : Graph V) (i : Nat) (v : V) (c : Core V) : (c.tdWrite g i v).ds.deps = c.ds.deps ∧
    (c.tdWrite g i v).ds.rx = c.ds.rx ∧ (c.tdWrite g i v).ds.conn = c.ds.conn := by
  unfold Core.tdWrite
  split
  · exact ⟨rfl, rfl, rfl⟩
  · have := store_ds g i v c.ensure
    rw [ensure_ds] at this; exact this

theorem schedule_same (e : Nat) (st : Status) (m : M P) : SameDeps m (m.schedule e st) := by
  have h0 : SameDeps m { m with c := ⟨m.c.1.ensure, .ensure m.c.2⟩ } := by
    refine ⟨fun _ => rfl, ?_, ?_, ?_, rfl⟩
    · show m.c.1.ensure.ds.deps = _; rw [ensure_ds]
    · show m.c.1.ensure.ds.rx = _; rw [ensure_ds]
    · show m.c.1.ensure.ds.conn = _; rw [ensure_ds]
  refine h0.trans ?_
  unfold M.schedule
  dsimp only
  split
  · exact ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
  · refine (mod_status _ e (fun x => worse x.status _)).trans ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem markOne_same (i : Nat) (m : M P) (e : Nat) : SameDeps m (m.markOne i e) := by
  unfold M.markOne
  dsimp only
  split
  · exact .refl m
  · split
    · exact (mod_status m e (fun _ => _)).trans ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
    · exact schedule_same _ _ _

theorem recordWrite_same (i : Nat) (m : M P) : SameDeps m (m.recordWrite i) := by
  unfold M.recordWrite
  split
  · rename_i f l a hr ha
    split
    · refine ⟨fun _ => rfl, rfl, rfl, rfl, ?_⟩
      show _ = m.runs.map _
      rw [hr]; rfl
    · exact .refl m
  · exact .refl m

theorem set_same (i : Nat) (v : V) (m : M P) : SameDeps m (m.set true i v) := by
  have h0 : SameDeps m { m with c := ⟨m.c.1.tdWrite P.g i v, .tdWrite i v m.c.2⟩ } := by
    obtain ⟨a, b, c⟩ := tdWrite_ds P.g i v m.c.1
    exact ⟨fun _ => rfl, a, b, c, rfl⟩
  unfold M.set
  dsimp only
  simp only [↓reduceIte]
  split
  · exact h0
  · refine h0.trans (SameDeps.trans ?_ (recordWrite_same i _))
    generalize ({ m with c := ⟨m.c.1.tdWrite P.g i v, .tdWrite i v m.c.2⟩ } : M P) = m1
    generalize List.range m.next = l
    induction l generalizing m1 with
    | nil => exact .refl _
    | cons e l ih => exact (markOne_same i m1 e).trans (ih _)

/-- **A teardown records no dependency** (reactivity.inv.teardown-view): whatever it reads and writes,
  the dependencies of every effect and derived, the edges, the connections and the reads of the runs in
  progress (the effect whose re-run calls the teardown, and those that called `flushSync()`) are the same
  after it. -/
theorem teardown_records_nothing : ∀ (t : Td V) (m : M P), SameDeps m (M.callTd t m).1
  | .done, m => .refl m
  | .throw, m => .refl m
  | .read s k, m =>
    SameDeps.trans (b := { m with c := ⟨(m.c.1.read P.g s).1, .read s m.c.2⟩ }) ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩
      (teardown_records_nothing (k _) _)
  | .write i v next, m => (set_same i v m).trans (teardown_records_nothing next _)

end SvelteReactivity.Pkg07Reactivity11
