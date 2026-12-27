/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: what the code of `Pkg21StdlibMotion12.lean` does on the machine,
  statement by statement, for every amount of resources of the host. Clause references: those of `Pkg21StdlibMotion12.lean`.
-/
import SvelteStdlib.Pkg21StdlibMotion12

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

/-! ### One step -/

theorem exec_step {n : Nat} {p p' : Prog MV} {st st' : St MV} (h : next cfg (go cfg n) p st = some (p', st')) :
    go cfg (n + 1) (.exec p) st = go cfg n (.exec p') st' := by
  show body cfg _ _ _ = _
  simp only [body, h]

theorem exec_ret (n : Nat) (v : MV) (st : St MV) : go cfg (n + 1) (.exec (.ret v)) st = (st, .ok (.val v)) := rfl

theorem exec_throw (n : Nat) (x : Err MV) (st : St MV) : go cfg (n + 1) (.exec (.throw x)) st = (st, .error x) := rfl

theorem exec_zero (t : SvelteReactivity.Pkg07Reactivity09.Task MV) (st : St MV) : go cfg 0 t st = (st, .error .overflow) := rfl

theorem exec_rd {n : Nat} {u : Bool} {i : Nat} {k : MV → Prog MV} {st : St MV} (hi : i < st.ns) :
    go cfg (n + 2) (.exec (rd u i k)) st = go cfg (n + 1) (.exec (k (st.sval i))) (record u (.src i) st) := by
  refine exec_step ?_
  have : go cfg (n + 1) (.get u (.src i)) st = (record u (.src i) st, .ok (.val (st.sval i))) := by
    show body cfg _ _ _ = _
    simp [body, St.has, hi]
  simp only [rd, next, this, asVal, orThrow]

/-- A function that completes normally has read an existing source. -/
theorem rd_ok {n : Nat} {u : Bool} {i : Nat} {k : MV → Prog MV} {st st' : St MV} {o : Out MV}
    (h : go cfg n (.exec (rd u i k)) st = (st', .ok o)) :
    i < st.ns ∧ ∃ m, m < n ∧ go cfg m (.exec (k (st.sval i))) (record u (.src i) st) = (st', .ok o) := by
  match n with
  | 0 => cases h
  | 1 =>
    have : go cfg 1 (.exec (rd u i k)) st = go cfg 0 (.exec (orThrow k (.error .overflow))) st := exec_step rfl
    rw [this] at h; cases h
  | n + 2 =>
    by_cases hi : i < st.ns
    · rw [exec_rd hi] at h; exact ⟨hi, n + 1, Nat.lt_succ_self _, h⟩
    · have : go cfg (n + 2) (.exec (rd u i k)) st = go cfg (n + 1) (.exec (.throw .missing)) st := by
        refine exec_step ?_
        have : go cfg (n + 1) (.get u (.src i)) st = (st, .error .missing) := by
          show body cfg _ _ _ = _
          simp [body, St.has, hi]
        simp only [rd, next, this, asVal, orThrow]
      rw [this] at h; cases h

/-! ### Writes -/

/-- No live or later effect of the state is an eager one: the program does not use `$inspect`. (sec-reactivity-effect-kinds) -/
def NoInspect (st : St MV) : Prop := ∀ x, x < st.ne → (st.effs x).kind ≠ .eager

theorem no_eager {st : St MV} (h : NoInspect st) (i : Nat) : eagerHits i st = [] := by
  unfold eagerHits
  refine List.filter_eq_nil_iff.mpr (fun x hx hc => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact h x (List.mem_range.mp hx) hc.2

/-- The state after an assignment that passes CheckMutation: InternalSet does nothing for the same value. (sec-internalset step 1) -/
def wrote (i : Nat) (v : MV) (st : St MV) : St MV := if same v (st.sval i) then st else wr i v st

/-- An assignment that CheckMutation rejects throws, and changes nothing. -/
theorem exec_asg_unsafe {n : Nat} {u : Bool} {i : Nat} {v : MV} {k : Prog MV} {st : St MV} (h : checkMutation u i st = some .unsafeMutation) :
    go cfg (n + 2) (.exec (asg u i v k)) st = (st, .error .unsafeMutation) :=
  exec_step (n := n + 1) (next_unsafe h)

theorem exec_asg {n : Nat} {u : Bool} {i : Nat} {v : MV} {k : Prog MV} {st : St MV} (h : checkMutation u i st = none) (hi : i < st.ns)
    (he : NoInspect st) : go cfg (n + 2) (.exec (asg u i v k)) st = go cfg (n + 1) (.exec k) (wrote i v st) := by
  refine exec_step ?_
  unfold wrote asg
  cases hs : same v (st.sval i) with
  | true => simp only [next, h, hi, show cfg.eqv = same from rfl, hs, ite_true, orThrow]
  | false =>
    rw [next_write h hi hs, no_eager he]
    rfl

theorem asg_ok {n : Nat} {u : Bool} {i : Nat} {v : MV} {k : Prog MV} {st st' : St MV} {o : Out MV} (he : NoInspect st)
    (h : go cfg n (.exec (asg u i v k)) st = (st', .ok o)) :
    checkMutation u i st = none ∧ i < st.ns ∧ ∃ m, m < n ∧ go cfg m (.exec k) (wrote i v st) = (st', .ok o) := by
  have hc : checkMutation u i st = none ∨ checkMutation u i st = some .unsafeMutation := check_cases u i st
  match n with
  | 0 => cases h
  | 1 =>
    exfalso
    have : ∃ q s, next cfg (go cfg 0) (asg u i v k) st = some (q, s) := by
      unfold asg; simp only [next]; repeat' split
      all_goals exact ⟨_, _, rfl⟩
    obtain ⟨q, s, e⟩ := this
    rw [exec_step e] at h; cases h
  | n + 2 =>
    rcases hc with hc | hc
    · by_cases hi : i < st.ns
      · rw [exec_asg hc hi he] at h; exact ⟨hc, hi, n + 1, Nat.lt_succ_self _, h⟩
      · have : go cfg (n + 2) (.exec (asg u i v k)) st = go cfg (n + 1) (.exec (.throw .missing)) st :=
          exec_step (by simp only [asg, next, hc, hi, ite_false, orThrow])
        rw [this] at h; cases h
    · rw [exec_asg_unsafe hc] at h; cases h

/-! ### The rest of a function -/

/-- A function that completes normally with a continuation has returned a value to it. -/
theorem bind_ok : ∀ (n : Nat) {p : Prog MV} {f : MV → Prog MV} {st st' : St MV} {o : Out MV},
    go cfg n (.exec (p.bind f)) st = (st', .ok o) →
    ∃ m v s1, m ≤ n ∧ Arrives cfg n p st m (.ret v) s1 ∧ go cfg m (.exec (f v)) s1 = (st', .ok o) := by
  intro n
  induction n with
  | zero => intro p f st st' o h; cases h
  | succ n ih =>
    intro p f st st' o h
    cases hp : next cfg (go cfg n) p st with
    | none =>
      cases p with
      | ret v => exact ⟨n + 1, v, st, Nat.le_refl _, .here, h⟩
      | throw x => cases h
      | write u i v k =>
        exfalso; simp only [next] at hp; repeat' split at hp
        all_goals cases hp
      | _ => cases hp
    | some r =>
      obtain ⟨p1, s1⟩ := r
      rw [exec_step (next_bind f hp)] at h
      obtain ⟨m, v, s2, hm, ha, hg⟩ := ih h
      exact ⟨m, v, s2, Nat.le_succ_of_le hm, .step hp ha, hg⟩

/-! ### What reads and writes leave -/

/-- The parts of the state that the code of the classes uses. -/
structure Mem (a b : St MV) : Prop where
  ns : b.ns = a.ns
  ne : b.ne = a.ne
  sval : b.sval = a.sval
  sver : b.sver = a.sver
  effs : b.effs = a.effs
  shape : Shape a b
  own : b.runs.map (fun F => F.own) = a.runs.map (fun F => F.own)

theorem Mem.refl (a : St MV) : Mem a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Mem.trans {a b c : St MV} (h1 : Mem a b) (h2 : Mem b c) : Mem a c :=
  ⟨h2.ns.trans h1.ns, h2.ne.trans h1.ne, h2.sval.trans h1.sval, h2.sver.trans h1.sver, h2.effs.trans h1.effs, h1.shape.trans h2.shape,
    h2.own.trans h1.own⟩

theorem record_mem (u : Bool) (s : Sig) (st : St MV) : Mem st (record u s st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, record_shape u s st, ?_⟩ <;> unfold record <;> split <;> first | rfl | (rename_i h; rw [h]; rfl)

theorem NoInspect.of {a b : St MV} (h : NoInspect a) (h1 : b.ne = a.ne) (h2 : ∀ x, (b.effs x).kind = (a.effs x).kind) : NoInspect b := by
  intro x hx; rw [h2]; exact h x (h1 ▸ hx)

/-- CheckMutation depends on the innermost run and on the kinds of effects. -/
theorem check_congr {a b : St MV} (hs : Shape a b) (ho : b.runs.map (fun F => F.own) = a.runs.map (fun F => F.own))
    (hk : ∀ x, (b.effs x).kind = (a.effs x).kind) (u : Bool) (i : Nat) : checkMutation u i b = checkMutation u i a := by
  unfold checkMutation
  cases ha : a.runs with
  | nil => rw [hs.nil ha]
  | cons F rest =>
    obtain ⟨G, rest', hb, hG, _⟩ := hs.cons ha
    rw [hb, ha] at ho
    simp only [List.map_cons, List.cons.injEq] at ho
    simp only [Run.key, Prod.mk.injEq] at hG
    have e1 : isEager b G.rx = isEager a F.rx := by rw [hG.2.1]; unfold isEager; split <;> simp [hk]
    have e2 : checked b G.rx = checked a F.rx := by rw [hG.2.1]; unfold checked; split <;> simp [hk]
    rw [hb]; simp only [e1, e2, ho.1]

theorem Mem.check {a b : St MV} (h : Mem a b) (u : Bool) (i : Nat) : checkMutation u i b = checkMutation u i a :=
  check_congr h.shape h.own (fun x => by rw [h.effs]) u i

theorem Mem.quiet {a b : St MV} (h : Mem a b) (hn : NoInspect a) : NoInspect b := hn.of h.ne (fun x => by rw [h.effs])

/-- What a write leaves. -/
structure Wrote (a b : St MV) : Prop where
  ns : b.ns = a.ns
  ne : b.ne = a.ne
  kind : ∀ x, (b.effs x).kind = (a.effs x).kind
  shape : Shape a b
  own : b.runs.map (fun F => F.own) = a.runs.map (fun F => F.own)

theorem Wrote.refl (a : St MV) : Wrote a a := ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem Wrote.trans {a b c : St MV} (h1 : Wrote a b) (h2 : Wrote b c) : Wrote a c :=
  ⟨h2.ns.trans h1.ns, h2.ne.trans h1.ne, fun x => (h2.kind x).trans (h1.kind x), h1.shape.trans h2.shape, h2.own.trans h1.own⟩

theorem Mem.wrote {a b : St MV} (h : Mem a b) : Wrote a b := ⟨h.ns, h.ne, fun x => by rw [h.effs], h.shape, h.own⟩

theorem Wrote.check {a b : St MV} (h : Wrote a b) (u : Bool) (i : Nat) : checkMutation u i b = checkMutation u i a :=
  check_congr h.shape h.own h.kind u i

theorem Wrote.quiet {a b : St MV} (h : Wrote a b) (hn : NoInspect a) : NoInspect b := hn.of h.ne h.kind

/-- The value of a source after an assignment: the old one is kept if the new one is strictly equal. (sec-internalset step 1) -/
def taken (new old : MV) : MV := if same new old then old else new

theorem taken_same (new old : MV) : taken new old = new ∨ same new (taken new old) = true := by
  unfold taken; split
  · next h => exact .inr h
  · exact .inl rfl

theorem wr_sval (i : Nat) (v : MV) (st : St MV) : (wr i v st).sval = fset st.sval i v := by
  unfold wr; rw [(noteWrite_rest i _).2.2.2.2.2.2.2.2.1]; rfl

theorem wrote_sval (i : Nat) (v : MV) (st : St MV) (j : Nat) :
    (wrote i v st).sval j = if j = i then taken v (st.sval i) else st.sval j := by
  unfold wrote taken
  by_cases hs : same v (st.sval i) = true
  · simp only [hs, ite_true]; split
    · next h => rw [h]
    · rfl
  · simp only [hs, Bool.false_eq_true, ite_false, wr_sval]
    split
    · next h => rw [h, fset_same]
    · next h => rw [fset_ne _ _ h]

theorem wrote_rest (i : Nat) (v : MV) (st : St MV) : Wrote st (wrote i v st) := by
  unfold wrote
  split
  · exact .refl _
  · obtain ⟨e1, _, _, _, e5, _, e7, _⟩ := noteWrite_rest i (mark i (put i v st))
    refine ⟨by unfold wr; rw [e5]; rfl, by unfold wr; rw [e7]; rfl, fun x => ?_, wr_shape i v st, ?_⟩
    · unfold wr; rw [e1, mark_effs]; split <;> rfl
    · unfold wr noteWrite
      have : (mark i (put i v st)).runs = st.runs := rfl
      split
      · rename_i F rest h; rw [this] at h; rw [h]; rfl
      · rename_i h; rfl

/-- What code of the classes does to the state: it is a sequence of reads and writes, so it creates nothing. -/
theorem wrote_steps {i : Nat} {v : MV} {st : St MV} (hi : i < st.ns) : Steps cfg false st (wrote i v st) := by
  unfold wrote; split
  · exact .refl
  · exact (Step.wr i v hi).one

theorem record_steps {u : Bool} {i : Nat} {st : St MV} (hi : i < st.ns) : Steps cfg false st (record u (.src i) st) :=
  (Step.record u (.src i) (by simp [St.has, hi])).one

/-! ### The reads that a run has recorded -/

/-- The runs in progress have recorded the same reads. (sec-adddependency) -/
def Acc (a b : St MV) : Prop := b.runs.map (fun F => F.acc) = a.runs.map (fun F => F.acc)

theorem Acc.trans {a b c : St MV} (h1 : Acc a b) (h2 : Acc b c) : Acc a c := Eq.trans h2 h1

/-- `[[Value]]` is no read of a reaction, and neither is a read of a plain variable. (sec-get step 4) -/
theorem record_acc (s : Sig) (st : St MV) : Acc st (record true s st) := by
  unfold Acc record; split
  · rename_i F rest h; rw [h]; rfl
  · rfl

theorem wrote_acc (i : Nat) (v : MV) (st : St MV) : Acc st (wrote i v st) := by
  unfold Acc wrote; split
  · rfl
  · unfold wr noteWrite
    have : (mark i (put i v st)).runs = st.runs := rfl
    split
    · rename_i F rest h; rw [this] at h; rw [h]; rfl
    · rfl

/-! ### Reads of several sources -/

/-- The state after reads of the sources `is`. -/
def recordAll (u : Bool) (is : List Nat) (st : St MV) : St MV := is.foldl (fun st i => record u (.src i) st) st

theorem recordAll_mem (u : Bool) : ∀ (is : List Nat) (st : St MV), Mem st (recordAll u is st)
  | [], st => .refl st
  | i :: is, st => (record_mem u (.src i) st).trans (recordAll_mem u is _)

theorem recordAll_acc : ∀ (is : List Nat) (st : St MV), Acc st (recordAll true is st)
  | [], _ => rfl
  | i :: is, st => (record_acc (.src i) st).trans (recordAll_acc is _)

theorem exec_readAll {u : Bool} : ∀ (is : List Nat) {f : List MV → Prog MV} {n : Nat} {st : St MV}, (∀ i ∈ is, i < st.ns) →
    go cfg (n + 1 + is.length) (.exec (readAll u is f)) st = go cfg (n + 1) (.exec (f (is.map st.sval))) (recordAll u is st)
  | [], f, n, st, _ => rfl
  | i :: is, f, n, st, h => by
    have h1 := record_mem u (.src i) st
    rw [show n + 1 + (i :: is).length = n + is.length + 2 by simp only [List.length_cons]; omega]
    show go cfg (n + is.length + 2) (.exec (rd u i fun v => readAll u is fun vs => f (v :: vs))) st = _
    rw [exec_rd (h i List.mem_cons_self), show n + is.length + 1 = n + 1 + is.length by omega,
      exec_readAll is (fun j hj => by rw [h1.ns]; exact h j (List.mem_cons_of_mem _ hj)), h1.sval]
    rfl

theorem readAll_ok {u : Bool} : ∀ (is : List Nat) {f : List MV → Prog MV} {n : Nat} {st st' : St MV} {o : Out MV},
    go cfg n (.exec (readAll u is f)) st = (st', .ok o) →
    (∀ i ∈ is, i < st.ns) ∧ ∃ m, m ≤ n ∧ go cfg m (.exec (f (is.map st.sval))) (recordAll u is st) = (st', .ok o)
  | [], f, n, st, st', o, h => ⟨by simp, n, Nat.le_refl _, h⟩
  | i :: is, f, n, st, st', o, h => by
    have h1 := record_mem u (.src i) st
    obtain ⟨hi, m, hm, h⟩ := rd_ok h
    obtain ⟨hs, m', hm', h⟩ := readAll_ok is h
    rw [h1.sval] at h
    refine ⟨fun j hj => ?_, m', Nat.le_of_lt (Nat.lt_of_le_of_lt hm' hm), h⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · rw [← h1.ns]; exact hs j hj

theorem readAll_bind {u : Bool} : ∀ (is : List Nat) (f : List MV → Prog MV) (g : MV → Prog MV),
    (readAll u is f).bind g = readAll u is fun vs => (f vs).bind g
  | [], _, _ => rfl
  | i :: is, f, g => by
    simp only [readAll, rd, Prog.bind, Prog.read.injEq, true_and]
    funext r
    cases r with
    | ok v => exact readAll_bind is _ g
    | error x => rfl

/-- An exception of a function that is not caught is the exception of the function with what follows it. -/
theorem bind_error : ∀ (n : Nat) {p : Prog MV} {f : MV → Prog MV} {st st' : St MV} {x : Err MV},
    go cfg n (.exec p) st = (st', .error x) → go cfg n (.exec (p.bind f)) st = (st', .error x) := by
  intro n
  induction n with
  | zero => intro p f st st' x h; exact h
  | succ n ih =>
    intro p f st st' x h
    cases hp : next cfg (go cfg n) p st with
    | none =>
      cases p with
      | ret v => cases h
      | throw y => exact h
      | write u i v k =>
        exfalso; simp only [next] at hp; repeat' split at hp
        all_goals cases hp
      | _ => cases hp
    | some r =>
      obtain ⟨p1, s1⟩ := r
      rw [exec_step hp] at h
      rw [exec_step (next_bind f hp)]
      exact ih h

end Pkg21StdlibMotion12
end SvelteStdlib
