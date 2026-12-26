/-
  Annex D.1, package 06-props-08: assignments to state inside an `$inspect` (inspect.unsafe-mutation).

  `Performs` says that a program arrives at an operation, in a given memory: at any depth of the
  program, after any other operations that complete, inside any number of `untrack`. If the program
  runs in the eager effect of an `$inspect` and the operation assigns state that existed when the run
  began (`Assigns`), CheckMutation throws `state_unsafe_mutation` and nothing is written
  (`unsafe_anywhere`), whether the program is the inspected expressions (`unsafe_in_thunk`: the
  exception ends the run, inspect.exception), the callback expression or the callback
  (`unsafe_in_expression`, `unsafe_in_callback`: it propagates to `$inspect` or to the operation that
  caused the run, `unsafe_init`, `unsafe_update`).

  Clause references: sec-evaluateinspect, sec-inspect-rune-client, sec-checkmutation, sec-untrack,
  sec-reactivity-owned-sources, sec-updatereaction.
-/
import SvelteReactivity.Pkg06Props08Reqs
import SvelteReactivity.StateIntMut

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-- The memory `h` belongs to a run of an eager effect that began in `h0` (sec-updatereaction): the sources
  that the run owns are later ones, and the proxies of `h0` still have their [[Version]]. -/
structure EagerRun (h0 h : H P) : Prop where
  rx : h.rx = some .eager
  nsrc : h0.nsrc ≤ h.nsrc
  owned : ∀ s ∈ h.owned, h0.nsrc ≤ s
  ver : ∀ j r, prxAt h0 j = some r → ∃ r', prxAt h j = some r' ∧ r'.version = r.version

theorem EagerRun.enter (w : W P) : EagerRun w.h (w.enter .eager) :=
  ⟨rfl, Nat.le_refl _, fun _ hs => (by cases hs), fun _ r hr => ⟨r, hr, rfl⟩⟩

theorem EagerRun.same {h0 h h' : H P} (a : EagerRun h0 h) (b : SameRun h h') : EagerRun h0 h' := by
  refine ⟨b.rx.trans a.rx, Nat.le_trans a.nsrc b.nsrc, fun s hs => ?_, fun j r hr => ?_⟩
  · rcases b.newOwned s hs with h1 | h1
    · exact a.owned s h1
    · exact Nat.le_trans a.nsrc h1
  · obtain ⟨r1, h1, v1⟩ := a.ver j r hr
    obtain ⟨r2, h2, v2⟩ := b.ver j r1 h1
    exact ⟨r2, h2, v2.trans v1⟩

/-- `op` assigns state that exists in `h0` (sec-state-unsafe-mutation): a state variable, or a property of a
  state proxy, by assignment, `delete` or `Object.defineProperty`. -/
inductive Assigns (E : Env P) (h0 : H P) : M P Unit → Prop
  | var (s : Nat) (raw : Bool) (v : XJ P) : s < h0.nsrc → Assigns E h0 (setVar E s raw v)
  | set (i : Nat) (r : PR P) (k : PKey) (v : XJ P) : prxAt h0 i = some r → r.version < h0.nsrc → Assigns E h0 (proxySet E i k v)
  | delete (i : Nat) (r : PR P) (k : PKey) : prxAt h0 i = some r → r.version < h0.nsrc → Assigns E h0 (pdelete E i k)
  | define (i : Nat) (r : PR P) (k : PKey) (d : DIn P) (v : XJ P) : prxAt h0 i = some r → r.version < h0.nsrc → d.value = some v →
      ¬ (d.accessor ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false) → Assigns E h0 (pdefine E i k d)

/-- Such an assignment throws in the run, and does nothing else (sec-checkmutation). -/
theorem Assigns.throws {E : Env P} {h0 h : H P} {op : M P Unit} (a : Assigns E h0 op) (e : EagerRun h0 h) :
    op h = .ret (.err (.rt "state_unsafe_mutation") h) := by
  have hg : Guarded h := ⟨.eager, e.rx, Or.inr (Or.inr rfl), Or.inr rfl⟩
  have no : ∀ s, s < h0.nsrc → s ∉ h.owned := fun s hs hin => absurd (e.owned s hin) (Nat.not_le.mpr hs)
  cases a with
  | var s raw v hs => exact unsafe_var E h s raw v hg (no s hs)
  | set i r k v hr hs => obtain ⟨r', h1, h2⟩ := e.ver i r hr; exact unsafe_set E h i r' k v h1 hg (no _ (by rw [h2]; exact hs))
  | delete i r k hr hs => obtain ⟨r', h1, h2⟩ := e.ver i r hr; exact unsafe_delete E h i r' k h1 hg (no _ (by rw [h2]; exact hs))
  | define i r k d v hr hs hv hd => obtain ⟨r', h1, h2⟩ := e.ver i r hr; exact unsafe_define E h i r' k d v h1 hv hd hg (no _ (by rw [h2]; exact hs))

/-- The program `m`, run from the memory `h` and the values `σ`, arrives at the operation `op` in the memory
  `h1` with the values `σ1`: as its first operation, or after operations `m` that complete and stay in
  the run (`Keeps`: proved for all the internal methods, sec-updatereaction), or inside `untrack`. -/
inductive Performs (eq : Nat → SV P → SV P → Bool) (op : M P Unit) (h1 : H P) (σ1 : Nat → SV P) : {β : Type} → M P β → H P → (Nat → SV P) → Prop
  | here : Performs eq op h1 σ1 op h1 σ1
  | first {α β : Type} (m : M P α) (f : α → M P β) (h : H P) (σ : Nat → SV P) : Performs eq op h1 σ1 m h σ → Performs eq op h1 σ1 (M.bind m f) h σ
  | next {α β : Type} (m : M P α) (f : α → M P β) (h : H P) (σ : Nat → SV P) (a : α) (h' : H P) : Keeps m → ((m h).exec eq σ).1 = .ok a h' →
      Performs eq op h1 σ1 (f a) h' ((m h).exec eq σ).2.2 → Performs eq op h1 σ1 (M.bind m f) h σ
  | untracked {α : Type} (m : M P α) (h : H P) (σ : Nat → SV P) : Performs eq op h1 σ1 m { h with untrack := true } σ →
      Performs eq op h1 σ1 (untrack m) h σ

theorem Performs.run {eq : Nat → SV P → SV P → Bool} {op : M P Unit} {h0 h1 : H P} {σ1 : Nat → SV P} {β : Type} {m : M P β} {h : H P} {σ : Nat → SV P}
    (p : Performs eq op h1 σ1 m h σ) : EagerRun h0 h → EagerRun h0 h1 := by
  induction p with
  | here => exact id
  | first _ _ _ _ _ ih => exact ih
  | next m f h σ a h' hm hr _ ih =>
    intro e
    have := Prg.All.exec eq σ _ (hm h)
    rw [hr] at this
    exact ih (e.same this)
  | untracked _ _ _ _ ih => exact fun e => ih ⟨e.rx, e.nsrc, e.owned, e.ver⟩

/-- An exception of the operation is that of the program, which writes nothing more. -/
theorem Performs.throw {eq : Nat → SV P → SV P → Bool} {op : M P Unit} {h1 : H P} {σ1 : Nat → SV P} {β : Type} {m : M P β} {h : H P} {σ : Nat → SV P}
    (p : Performs eq op h1 σ1 m h σ) {er : Err} (ho : op h1 = .ret (.err er h1)) :
    (∃ h2, ((m h).exec eq σ).1 = .err er h2) ∧ ((m h).exec eq σ).2.2 = σ1 := by
  induction p with
  | here => rw [ho]; exact ⟨⟨h1, rfl⟩, rfl⟩
  | first m f h σ _ ih =>
    obtain ⟨⟨h2, i1⟩, i2⟩ := ih
    unfold M.bind
    rw [Prg.exec_bind, i1]
    exact ⟨⟨h2, rfl⟩, i2⟩
  | next m f h σ a h' _ hr _ ih =>
    obtain ⟨⟨h2, i1⟩, i2⟩ := ih
    unfold M.bind
    rw [Prg.exec_bind, hr]
    exact ⟨⟨h2, i1⟩, i2⟩
  | untracked m h σ _ ih =>
    obtain ⟨⟨h2, i1⟩, i2⟩ := ih
    unfold untrack
    rw [Prg.exec_bind, i1]
    exact ⟨⟨_, rfl⟩, i2⟩

/-- **Assigning state that the run did not create throws, wherever it happens (inspect.unsafe-mutation).** A
  program that runs in the eager effect and arrives at an assignment of state that existed when the run
  began throws `state_unsafe_mutation`; the values of the sources stay those from before the
  assignment. -/
theorem unsafe_anywhere {E : Env P} {eq : Nat → SV P → SV P → Bool} {op : M P Unit} {h0 h1 : H P} {σ1 : Nat → SV P} {β : Type} {m : M P β} {h : H P} {σ : Nat → SV P}
    (a : Assigns E h0 op) (e : EagerRun h0 h) (p : Performs eq op h1 σ1 m h σ) :
    (∃ h2, ((m h).exec eq σ).1 = .err (.rt "state_unsafe_mutation") h2) ∧ ((m h).exec eq σ).2.2 = σ1 :=
  p.throw (a.throws (p.run e))

/-! ### The copy keeps the run -/

section keeps
variable {E : Env P} {it : List (HObj P) → XJ P → List Nat} (hE : EnvKeeps E)
include hE

theorem keeps_cloneIdxC (rc : XJ P → CS P → M P (CV P × CS P)) (hrc : ∀ x st, Keeps (rc x st)) (v : XJ P) :
    ∀ ns st, Keeps (cloneIdxC E rc v ns st)
  | [], _ => Keeps.pure _
  | n :: ns, st => by
    unfold cloneIdxC
    refine Keeps.bind (keeps_vHas hE v _) (fun b => ?_)
    split
    · exact Keeps.bind (keeps_vGet hE v _) (fun x => Keeps.bind (hrc x st) (fun r => Keeps.bind (keeps_cloneIdxC rc hrc v ns r.2) (fun _ => Keeps.pure _)))
    · exact keeps_cloneIdxC rc hrc v ns st

theorem keeps_cloneKeysC (rc : XJ P → CS P → M P (CV P × CS P)) (hrc : ∀ x st, Keeps (rc x st)) (v : XJ P) :
    ∀ ks st, Keeps (cloneKeysC E rc v ks st)
  | [], _ => Keeps.pure _
  | k :: ks, st => Keeps.bind (keeps_vGet hE v k) (fun x => Keeps.bind (hrc x st) (fun r => Keeps.bind (keeps_cloneKeysC rc hrc v ks r.2) (fun _ => Keeps.pure _)))

theorem keeps_readAll : ∀ l, Keeps (readAll l : M P Unit)
  | [] => Keeps.pure _
  | s :: l => Keeps.bind (Keeps.getS s) (fun _ => keeps_readAll l)

theorem keeps_cloneC : ∀ (n : Nat) (v : XJ P) (st : CS P), Keeps (cloneC E it n v st)
  | 0, _, _ => Keeps.throw _
  | n + 1, v, st => by
    intro h
    have ih := keeps_cloneC n
    have p : ∀ x : CV P × CS P, (M.pure x h : Prg (SV P) (Res P (CV P × CS P))).All (fun r => SameRun h r.mem) := fun x => Keeps.pure x h
    have a := fun l => (Keeps.bind (keeps_cloneIdxC hE _ ih v (List.range (lenJ E l)) ((v, .node st.2.length) :: st.1, st.2 ++ [.ord true [] (lenJ E l)]))
      (fun q => Keeps.pure ((CV.node st.2.length : CV P), (q.2.1, lset q.2.2 st.2.length (.ord true q.1 (lenJ E l))))))
    have b := fun ks => (Keeps.bind (keeps_cloneKeysC hE _ ih v ks ((v, .node st.2.length) :: st.1, st.2 ++ [.ord false [] 0]))
      (fun q => Keeps.pure ((CV.node st.2.length : CV P), (q.2.1, lset q.2.2 st.2.length (.ord false q.1 0)))))
    unfold cloneC
    split
    · exact p _
    · exact p _
    · split
      · exact p _
      · dsimp only
        split
        · exact Keeps.bind (keeps_readAll hE _) (fun _ => Keeps.pure _) h
        · exact Keeps.bind (keeps_readAll hE _) (fun _ => Keeps.pure _) h
        · exact Keeps.bind (keeps_vGet hE v _) a h
        · exact Keeps.bind (keeps_vKeys hE v) b h
        · exact Keeps.bind (keeps_readAll hE _) (fun _ => Keeps.pure _) h
        · exact p _
        · exact p _

theorem keeps_cloneL (n : Nat) : ∀ vs st, Keeps (cloneL E it n vs st)
  | [], _ => Keeps.pure _
  | v :: vs, st => Keeps.bind (keeps_cloneC hE n v st) (fun r => Keeps.bind (keeps_cloneL n vs r.2) (fun _ => Keeps.pure _))

end keeps

/-- InspectSnapshot stays in the run (sec-evaluateinspect). -/
theorem keeps_snapC (C : Ctx P) (hE : EnvKeeps C.E) (vals : List (XJ P)) : Keeps (snapC C vals) :=
  Keeps.bind (keeps_cloneL hE C.fuel vals ([], [])) (fun _ => Keeps.keep (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

theorem EagerRun.step {h0 h h' : H P} {σ : Nat → SV P} {eq : Nat → SV P → SV P → Bool} {α : Type} {m : M P α} {a : α} (e : EagerRun h0 h) (hm : Keeps m)
    (hr : ((m h).exec eq σ).1 = .ok a h') : EagerRun h0 h' := by
  have := Prg.All.exec eq σ _ (hm h)
  rw [hr] at this
  exact e.same this

/-! ### The three places -/

/-- **An assignment in the inspected expressions (inspect.unsafe-mutation).** Any run of the `$inspect`, from any
  state `w`: if the inspected expressions arrive at an assignment of state that existed when the run
  began, they throw `state_unsafe_mutation`; as inspect.exception says, that ends the run, without an
  exception and without a call, and the state is not assigned. -/
theorem unsafe_in_thunk (C : Ctx P) (i : Nat) (I : Inspect P) (b : Bool) (w : W P) {op : M P Unit} (ha : Assigns C.E w.h op) {h1 : H P} {σ1 : Nat → SV P}
    (p : Performs (eqs C.E) op h1 σ1 I.thunk (w.enter .eager) w.σ) :
    (∃ h2, ((I.thunk (w.enter .eager)).exec (eqs C.E) w.σ).1 = .err (.rt "state_unsafe_mutation") h2) ∧
      (inspRun C i I b (w.enter .eager) w.σ).evs = [.thunk i] ∧ (inspRun C i I b (w.enter .eager) w.σ).exc = none ∧
      (inspRun C i I b (w.enter .eager) w.σ).val = σ1 := by
  obtain ⟨⟨h2, t1⟩, t2⟩ := unsafe_anywhere ha (EagerRun.enter w) p
  obtain ⟨r1, r2, _⟩ := exception_stays C i I b _ w.σ _ h2 t1
  refine ⟨⟨h2, t1⟩, r2, r1, ?_⟩
  unfold inspRun
  simp only [t1]
  exact t2

/-- **An assignment in the callback (inspect.unsafe-mutation).** Any run, from any state `w`, that calls the
  callback `p.f` (`Completes`): if the callback arrives at an assignment of state that existed when the
  run began, the run throws `state_unsafe_mutation`, and the state is not assigned. Untrack, in which the
  callback runs, does not change this. -/
theorem unsafe_in_callback (C : Ctx P) (hE : EnvKeeps C.E) (i : Nat) (I : Inspect P) (hI : Keeps I.thunk) (b : Bool) (w : W P) (p : Path P)
    (c : Completes C I (w.enter .eager) w.σ p) {op : M P Unit} (ha : Assigns C.E w.h op) {h1 : H P} {σ1 : Nat → SV P}
    (q : Performs (eqs C.E) op h1 σ1 (untrack (C.E.fns p.f .undef (typeOf I b :: p.cs))) p.h3 p.σ3) :
    (inspRun C i I b (w.enter .eager) w.σ).exc = some (.rt "state_unsafe_mutation") ∧ (inspRun C i I b (w.enter .eager) w.σ).val = σ1 := by
  have e1 := (EagerRun.enter w).step hI c.thunk.1
  have e2 := e1.step (keeps_snapC C hE p.vals) c.snap.1
  have e3 := e2.step (keeps_untrack _ (hE.fns _ _ _)) c.expr.1
  obtain ⟨⟨h2, t1⟩, t2⟩ := unsafe_anywhere ha e3 q
  unfold inspRun
  simp only [c.thunk.1, c.thunk.2, c.snap.1, c.snap.2, c.form, ↓reduceIte, c.expr.1, c.expr.2, c.fn, t1]
  exact ⟨trivial, t2⟩

/-- **An assignment in the callback expression (inspect.unsafe-mutation)** also throws out of the run. -/
theorem unsafe_in_expression (C : Ctx P) (hE : EnvKeeps C.E) (i : Nat) (I : Inspect P) (hw : I.withType = true) (hI : Keeps I.thunk) (b : Bool) (w : W P)
    {vals cs : List (XJ P)} {h1 h2 : H P} (ht : ((I.thunk (w.enter .eager)).exec (eqs C.E) w.σ).1 = .ok vals h1)
    (hs : ((snapC C vals h1).exec (eqs C.E) ((I.thunk (w.enter .eager)).exec (eqs C.E) w.σ).2.2).1 = .ok cs h2)
    {op : M P Unit} (ha : Assigns C.E w.h op) {h3 : H P} {σ3 : Nat → SV P}
    (q : Performs (eqs C.E) op h3 σ3 (untrack (C.E.fns I.inspector .undef [])) h2
      ((snapC C vals h1).exec (eqs C.E) ((I.thunk (w.enter .eager)).exec (eqs C.E) w.σ).2.2).2.2) :
    (inspRun C i I b (w.enter .eager) w.σ).exc = some (.rt "state_unsafe_mutation") ∧ (inspRun C i I b (w.enter .eager) w.σ).evs = [.thunk i, .cbExpr i] ∧
      (inspRun C i I b (w.enter .eager) w.σ).val = σ3 := by
  have e2 := ((EagerRun.enter w).step hI ht).step (keeps_snapC C hE vals) hs
  obtain ⟨⟨h4, t1⟩, t2⟩ := unsafe_anywhere ha e2 q
  unfold inspRun
  simp only [ht, hs, hw, ↓reduceIte, t1]
  exact ⟨trivial, trivial, t2⟩

/-- An exception of the first run is an exception of the `$inspect` expression (inspect.unsafe-mutation). -/
theorem unsafe_init (C : Ctx P) (I : Inspect P) (w : W P) (e : Err) (h : (inspRun C w.insps.length I true (w.enter .eager) w.σ).exc = some e) :
    (evalInspect C I w).1 = .error e := by
  unfold evalInspect; dsimp only
  split <;> (rename_i heq; have h2 := congrArg Prod.fst heq; change (inspRun C w.insps.length I true (w.enter .eager) w.σ).exc = _ at h2; rw [h] at h2; cases h2)
  rfl

/-- **An exception of a later run propagates out of the operation that changed the state
  (inspect.unsafe-mutation).** In the situation of `op_runs`, when the runs of the `$inspect` effects
  created before the number `i` do not throw (`w1` is the state after them), and its own run throws
  `e`, the operation throws `e`. -/
theorem unsafe_update {α : Type} (C : Ctx P) (m : M P α) (w w1 : W P) (i : Nat) (x : Insp P) (hx : w.insps[i]? = some x) (hd : w.deferred = false)
    (ha : Affects C m w i x) (hb : runDirty C (List.range i) (after C.E m w) = (none, w1)) (e : Err)
    (he : (inspRun C i x.I x.initial (w1.enter .eager) w1.σ).exc = some e) : (opStep C m w).1 = .error e := by
  obtain ⟨hne, hh⟩ := ha.hit
  have hlt : i < (after C.E m w).insps.length := lt_of_some (after_get C.E m w i x hx)
  have hr := range_split hlt
  have a1 := runDirty_aside C i (List.range i) (after C.E m w) (by simp)
  rw [hb] at a1
  have hx1 := a1.insp.trans (after_get C.E m w i x hx)
  have hn := hh.needs a1
  have hs : ∃ w', settle C (after C.E m w) = (some e, w') := by
    unfold settle
    rw [show (after C.E m w).deferred = false from hd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr, runDirty_append, hb]
    dsimp only
    refine ⟨(runInsp C i { x with rcd := x.rcd.mark (changes (eqs C.E) w.σ (m w.h)) } w1).2, ?_⟩
    simp only [runDirty, hx1, hn, ↓reduceIte]
    have : runInsp C i { x with rcd := x.rcd.mark (changes (eqs C.E) w.σ (m w.h)) } w1 = (some e, (runInsp C i { x with rcd := x.rcd.mark (changes (eqs C.E) w.σ (m w.h)) } w1).2) :=
      Prod.ext he rfl
    rw [this]
  obtain ⟨w', hs⟩ := hs
  unfold opStep
  dsimp only
  rw [ite_eq_right hne, hs]

end SvelteReactivity.Pkg06Props08
