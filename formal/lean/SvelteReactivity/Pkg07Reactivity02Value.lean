/-
  Annex D.1, package 07-reactivity-02: TeardownValue (sec-teardownvalue) as an algorithm.

  The base machine gives a derived that a teardown reads the meaning of its function for the source
  values of the view (`viewVal`). The specification computes it: the value that the derived has now is
  kept when all its dependencies have, in the view, the versions that its last run read (step 3.b);
  otherwise the function is evaluated in the view, and the result gets the greatest version of what it
  read, or the version of the current value when it is equal to it (step 3.c). `tdValue` is this
  algorithm, and `tdValue_eq` proves that in every state that satisfies the invariant `Known` of
  `Pkg07Reactivity02Versions.lean` it returns the meaning, so a teardown that reads through it runs as
  the one of the base machine (`runTdA_eq`).

  Not modelled: the cache of step 3.d (it is emptied when an entry of the view changes and when a batch
  starts, so it only avoids evaluations), error values and assigned deriveds (as in the base machine).

  Clause references: sec-teardownvalue, sec-teardown-view, sec-teardownwrite, sec-runteardown,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes.
-/
import SvelteReactivity.Pkg07Reactivity02Versions

namespace SvelteReactivity.Pkg07Reactivity02

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V)

/-- Step 3.c of TeardownValue: the function of a derived evaluated with Get reading through the view
  (`rd`: the value and the version of a signal in the view), with the greatest version read, `m` being
  the greatest so far. -/
def evalIn (rd : Sig → V × Nat) : Prog V → Nat → V × Nat
  | .pure v, m => (v, m)
  | .read s k, m => evalIn rd (k (rd s).1) (max m (rd s).2)

/-- Steps 1, 2 and 4 of TeardownValue for source `i`: the entry of TeardownView if a flush is in
  progress and there is one, the current value and version otherwise. -/
def tdSrc (st : St V) (i : Nat) : V × Nat :=
  if st.flushing = false then (st.src.val i, st.src.ver i)
  else match st.tview i with
    | some e => e
    | none => (st.src.val i, st.src.ver i)

/-- Step 3 of TeardownValue for derived `k`: the value and its version in the view. The recursion goes
  to deriveds with a smaller number (the numbering is topological). -/
def tdDer (st : St V) (k : Nat) : V × Nat :=
  let rd : Sig → V × Nat := fun s => match s with
    | .src i => tdSrc st i
    | .der j => if _h : j < k then tdDer st j else (default, 0)
  match st.ds.val k with
  | some v =>
    if (st.ds.deps k).all (fun d => (rd d.sig).2 == d.ver) = true then (v, st.ds.ver k) else
    let r := evalIn rd (g.fn k) 0
    if st.ds.ver k < r.2 ∧ g.derEquals k r.1 v = true then (r.1, st.ds.ver k) else r
  | none => evalIn rd (g.fn k) 0
termination_by k

/-- TeardownValue (sec-teardownvalue): the value of a signal, and its version, that a teardown sees. -/
def tdValue (st : St V) : Sig → V × Nat
  | .src i => tdSrc st i
  | .der j => tdDer g st j

/-- What `tdDer` answers to a read made while derived `k` is evaluated. -/
def tdRd (st : St V) (k : Nat) : Sig → V × Nat := fun s => match s with
  | .src i => tdSrc st i
  | .der j => if _h : j < k then tdDer g st j else (default, 0)

theorem tdDer_eq (st : St V) (k : Nat) : tdDer g st k =
    match st.ds.val k with
    | some v =>
      if (st.ds.deps k).all (fun d => (tdRd g st k d.sig).2 == d.ver) = true then (v, st.ds.ver k) else
      if st.ds.ver k < (evalIn (tdRd g st k) (g.fn k) 0).2 ∧
          g.derEquals k (evalIn (tdRd g st k) (g.fn k) 0).1 v = true then
        ((evalIn (tdRd g st k) (g.fn k) 0).1, st.ds.ver k) else evalIn (tdRd g st k) (g.fn k) 0
    | none => evalIn (tdRd g st k) (g.fn k) 0 := by
  rw [tdDer]; rfl

theorem evalIn_fst (rd : Sig → V × Nat) : ∀ (p : Prog V) (m : Nat),
    (evalIn rd p m).1 = p.eval (fun s => (rd s).1)
  | .pure _, _ => rfl
  | .read s k, m => by simp only [evalIn, Prog.eval]; exact evalIn_fst rd _ _

/-- The version of a result is one of the versions read, or 0. -/
theorem evalIn_snd (rd : Sig → V × Nat) (P : Nat → Prop) : ∀ (p : Prog V) (m : Nat),
    (∀ s ∈ p.reads (fun s => (rd s).1), P (rd s).2) → P m → P (evalIn rd p m).2
  | .pure _, _, _, hm => hm
  | .read s k, m, h, hm => by
    simp only [evalIn]
    refine evalIn_snd rd P _ _ (fun s' hs' => h s' (by simp only [Prog.reads, List.mem_cons]; exact Or.inr hs')) ?_
    have hs := h s (by simp [Prog.reads])
    rcases Nat.le_total m (rd s).2 with hle | hle
    · rwa [Nat.max_eq_right hle]
    · rwa [Nat.max_eq_left hle]

theorem tdSrc_fst (st : St V) (i : Nat) : (tdSrc st i).1 = viewSrc st i := by
  unfold tdSrc viewSrc
  split
  · rfl
  · cases st.tview i <;> rfl

/-- The version `n` does not belong to a derived with a number above `k`, nor to `k`: it is 0, or its
  owner is a source or a derived below `k`. -/
def Under (H : Nat → Sig × V) (k n : Nat) : Prop :=
  n = 0 ∨ ∀ j, (H n).1 = .der j → j < k

/-- **TeardownValue is right** (sec-teardownvalue): in every state in which versions identify values,
  it gives a derived the result of its function for the source values of the view. In particular step
  3.b, which keeps the present value without evaluating the function, never gives a value that the
  sources of the view do not have, also when some sources of the view have their value from before the
  batch and others their present one. -/
theorem tdDer_val (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Known g st) :
    ∀ k, (tdDer g st k).1 = trueDer g ⟨viewSrc st, st.src.ver⟩ k := by
  obtain ⟨hg, _, H, a0, e1, e2, e3, _⟩ := h
  -- the version of a source in the view belongs to the value that the view gives
  have hsrc : ∀ i, Own H a0 st.ds.wv (.src i) (tdSrc st i).2 (tdSrc st i).1 := by
    intro i
    unfold tdSrc
    split
    · exact e1 _ _ _ ⟨i, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · split
      · rename_i e he; exact e1 _ _ _ ⟨i, rfl, Or.inr (Or.inr he)⟩
      · exact e1 _ _ _ ⟨i, rfl, Or.inl ⟨rfl, rfl⟩⟩
  suffices hk : ∀ k, (tdDer g st k).1 = trueDer g ⟨viewSrc st, st.src.ver⟩ k ∧
      ((st.ds.val k = some (tdDer g st k).1 ∧ (tdDer g st k).2 = st.ds.ver k) ∨ Under H k (tdDer g st k).2) from
    fun k => (hk k).1
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  -- the versions that owners below `k` have
  have hund : ∀ n s v, Own H a0 st.ds.wv s n v → (∀ j, s = .der j → j < k) → Under H k n := by
    intro n s v ho hs
    by_cases hn : n = 0
    · exact Or.inl hn
    · obtain ⟨_, ho⟩ := ho
      rw [ite_eq_right hn] at ho
      exact Or.inr (fun j hj => hs j (by rw [ho] at hj; exact hj))
  have hrd : ∀ s, (∀ j, s = .der j → j < k) → (tdRd g st k s).1 = trueVal g ⟨viewSrc st, st.src.ver⟩ s ∧
      Under H k (tdRd g st k s).2 := by
    intro s hs
    cases s with
    | src i => exact ⟨tdSrc_fst st i, hund _ _ _ (hsrc i) (fun j h => by cases h)⟩
    | der j =>
      have hj := hs j rfl
      simp only [tdRd, hj, dite_true]
      obtain ⟨h1, h2⟩ := ih j hj
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨h2, h3⟩ | h2 | h2
      · rw [h3]; exact hund _ _ _ (e2 j _ h2) (fun j' h => by cases h; exact hj)
      · exact Or.inl h2
      · exact Or.inr (fun j' hj' => Nat.lt_trans (h2 j' hj') hj)
  -- the evaluation in the view
  have hev1 : (evalIn (tdRd g st k) (g.fn k) 0).1 = trueDer g ⟨viewSrc st, st.src.ver⟩ k := by
    rw [evalIn_fst, trueDer_eq g hgr]
    refine (Prog.eval_congr _ _ _ (fun s hs => ?_)).1
    exact (hrd s (fun j hj => Prog.below_reads _ _ (hgr k) j (hj ▸ hs))).1
  have hev2 : Under H k (evalIn (tdRd g st k) (g.fn k) 0).2 := by
    refine evalIn_snd _ (Under H k) _ _ (fun s hs => ?_) (Or.inl rfl)
    exact (hrd s (fun j hj => Prog.below_reads _ _ (hgr k) j (hj ▸ hs))).2
  rw [tdDer_eq]
  cases hv : st.ds.val k with
  | none => exact ⟨hev1, Or.inr hev2⟩
  | some v =>
    dsimp only
    obtain ⟨ht1, ht2⟩ := hg.trace k v hv
    split
    · -- step 3.b: every dependency has the version that the run read, so also the value
      rename_i hall
      rw [List.all_eq_true] at hall
      refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
      dsimp only
      rw [trueDer_eq g hgr, ← ht1]
      refine (Prog.eval_congr _ _ _ (fun s hs => ?_)).1
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (ht2 s hs)
      obtain ⟨d, hd, rfl, hdv⟩ := lookup_mem hw
      have hb : ∀ j, d.sig = .der j → j < k := hg.below k d hd
      have hver : (tdRd g st k d.sig).2 = d.ver := by simpa using hall d hd
      have hown := e3 k d hd
      rw [← (hrd d.sig hb).1]
      simp only [oracle, hw, Option.getD_some, ← hdv]
      cases hs' : d.sig with
      | src i =>
        rw [hs'] at hver hown
        have := hsrc i
        simp only [tdRd] at hver
        rw [hver] at this
        simp only [tdRd]
        exact hown.unique this
      | der j =>
        have hj := hb j hs'
        rw [hs'] at hver hown
        simp only [tdRd, hj, dite_true] at hver ⊢
        rcases (ih j hj).2 with ⟨h2, h3⟩ | h2
        · have := e2 j _ h2
          rw [← h3, hver] at this
          exact hown.unique this
        · -- a version that is not of `j`: no run read `j` with it
          exfalso
          rw [hver] at h2
          obtain ⟨_, hown⟩ := hown
          split at hown
          · obtain ⟨i, hi, _⟩ := hown; cases hi
          · rename_i h0
            rcases h2 with h2 | h2
            · exact h0 h2
            · exact Nat.lt_irrefl j (h2 j (by rw [hown]))
    · split
      · -- step 3.c, an equal result keeps the version of the present value
        rename_i heq
        refine ⟨hev1, Or.inl ⟨?_, rfl⟩⟩
        dsimp only
        rw [hrm.2 k _ _ heq.2 ⟨_, (evalIn_fst _ _ _).symm⟩ ⟨_, ht1⟩]
      · exact ⟨hev1, Or.inr hev2⟩

/-- The same for every signal: TeardownValue gives what the base machine reads. -/
theorem tdValue_eq (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Known g st) (s : Sig) :
    (tdValue g st s).1 = viewVal g st s := by
  cases s with
  | src i => exact tdSrc_fst st i
  | der j => exact tdDer_val g hgr hrm h j

/-- Call(teardown) (step 5 of sec-runteardown) with reads answered by TeardownValue. -/
def runTdA : Eff V → St V → St V
  | .done, st => st
  | .read s k, st => runTdA (k (tdValue g st s).1) st
  | .readU s k, st => runTdA (k (tdValue g st s).1) st
  | .write i v next, st => runTdA next (TView.tdw g st i v)
  | .throw, st => st

/-- **A teardown that reads through TeardownValue runs as the one of the machine**
  (sec-runteardown). -/
theorem runTdA_eq (hgr : g.Acyclic) (hrm : g.Std) : ∀ (p : Eff V) (st : St V), Known g st →
    runTdA g p st = runTd g p st
  | .done, _, _ => rfl
  | .throw, _, _ => rfl
  | .read s k, st, h => by
    simp only [runTdA, runTd, tdValue_eq g hgr hrm h s]; exact runTdA_eq hgr hrm _ st h
  | .readU s k, st, h => by
    simp only [runTdA, runTd, tdValue_eq g hgr hrm h s]; exact runTdA_eq hgr hrm _ st h
  | .write i v next, st, h => by
    simp only [runTdA, runTd]; exact runTdA_eq hgr hrm next _ (tdw_known g h i v)

/-- **A teardown records nothing** (reactivity.inv.teardown-view, last sentence): whatever it reads and
  writes, the dependencies of every effect and derived, the [[Reactions]] of every signal and the
  connection of every derived are after it what they were before it, and no derived was evaluated in
  the graph. A teardown that only reads changes nothing at all. -/
theorem runTdA_records_nothing : ∀ (p : Eff V) (st : St V),
    (runTdA g p st).effDeps = st.effDeps ∧ (runTdA g p st).ds.deps = st.ds.deps ∧
    (runTdA g p st).ds.rx = st.ds.rx ∧ (runTdA g p st).ds.conn = st.ds.conn ∧
    (runTdA g p st).ds.val = st.ds.val ∧ (runTdA g p st).ds.ver = st.ds.ver ∧
    (runTdA g p st).ds.runs = st.ds.runs ∧ (p.NoWrite → runTdA g p st = st)
  | .done, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | .throw, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | .read s k, st => by
    obtain ⟨a, b, c, d, e, f, h, i⟩ := runTdA_records_nothing (k (tdValue g st s).1) st
    exact ⟨a, b, c, d, e, f, h, fun hp => i (hp _)⟩
  | .readU s k, st => by
    obtain ⟨a, b, c, d, e, f, h, i⟩ := runTdA_records_nothing (k (tdValue g st s).1) st
    exact ⟨a, b, c, d, e, f, h, fun hp => i (hp _)⟩
  | .write i v next, st => by
    obtain ⟨a, b, c, d, e, f, h, _⟩ := runTdA_records_nothing next (TView.tdw g st i v)
    obtain ⟨k1, k2, k3, k4, _, k6, _⟩ := set_ds g st i v
    simp only [runTdA]
    refine ⟨a.trans k6, b.trans k4, c.trans k3, d.trans k2, e.trans ?_, f.trans ?_, h.trans ?_, fun hp => hp.elim⟩
    · funext x; exact (k1 x).1
    · funext x; exact (k1 x).2.1
    · funext x; exact (k1 x).2.2.2

end

end SvelteReactivity.Pkg07Reactivity02
