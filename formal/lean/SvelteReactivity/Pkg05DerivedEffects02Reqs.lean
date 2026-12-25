/-
  Annex D.1, package 05-derived-effects-02: the theorems of `derived.memo`, `derived.error`,
  `derived.equality`, `derived.lazy` and `derived.override.reset` on the machine of
  `Pkg05DerivedEffects02Machine.lean`.

  A history is any list of operations: declarations, event handlers with any code, flushes that run any
  effects, and disconnections (`runOps`). `g` is any program: the functions of deriveds and effects are any
  code, with untracked reads, exceptions that are caught or not, and mutations of objects.

  Clause references: sec-derived-runtime-client, sec-evaluatederived, sec-derived-override, sec-isdirty,
  sec-setderivedvalue, sec-assignderived.
-/
import SvelteReactivity.Pkg05DerivedEffects02History

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-! ### Reads -/

/-- The code that completes as `r`. -/
def Code.done : Cmp P → Code P
  | .ok v => .ret v
  | .error x => .throw x

/-- An event handler that reads derived `d` and completes as the read does. -/
def readOp (d : Nat) : Op P := .handler (.act (.get true (.der d)) Code.done)

/-- The state after a read of derived `d` (sec-get): the read is counted and `d` is brought up to date. -/
def readSt (g : Graph P) (d : Nat) (st : St P) : St P := upd g d { st with rd := fset st.rd d (st.rd d + 1) }

/-- A read of a declared derived, by any reader (an event handler, an effect, or another derived that may read
  it) and whether tracked or not, brings it up to date and completes with its value or its error. -/
theorem readSig_der (g : Graph P) {m : Mode} (t : Bool) {d : Nat} {st : St P} (r : Run P) (hd : st.made d = true)
    (hm : m.below d = true) :
    (readSig (upd g) m t (.der d) st r).st = readSt g d st ∧
      (readSig (upd g) m t (.der d) st r).res = (readSt g d st).d.cur (.der d) := by
  simp [readSig, hd, hm, readSt]

theorem exec_done (N : Ora P) (up : Nat → St P → St P) (m : Mode) (x : Cmp P) (st : St P) (r : Run P) :
    exec N up m (.done x) st r = ⟨st, x, r⟩ := by
  cases x <;> rfl

theorem readOp_run (g : Graph P) {d : Nat} {w : W P} (hd : w.st.made d = true) :
    (readOp d).run g w = ({ w with st := readSt g d w.st }, (readSt g d w.st).d.cur (.der d)) := by
  obtain ⟨h1, h2⟩ := readSig_der g (m := .none) true {} hd rfl
  simp only [readOp, Op.run, exec, step, exec_done, h1, h2]

/-- A read: the state after it (`b`) is a later state of the invariant in which the derived is up to date, and
  its outcome is that of UpdateDerived. -/
theorem read_ok (g : Graph P) (d : Nat) {st : St P} (hi : Inv g.N st) :
    Eval (d + 1) st.nsrc st (readSt g d st) ∧ Inv g.N (readSt g d st) ∧ XM.fresh (readSt g d st).d (.der d) ∧
      (readSt g d st).d.dval d ≠ none ∧
      Outcome g.N (upBelow g d) (g.decl d) d { st with rd := fset st.rd d (st.rd d + 1) } (readSt g d st) := by
  have hq : Quiet st.nsrc st { st with rd := fset st.rd d (st.rd d + 1) } :=
    { Quiet.refl st.nsrc st with rd := fun i => by simp only [fset]; split <;> simp_all }
  have hi' := hq.inv hi
  obtain ⟨a, b, c⟩ := upd_ok g d _ hi' (.inl (by simp))
  refine ⟨hq.eval.trans a, b, c, ?_, upd_cases g d _ hi' (.inl (by simp))⟩
  have := c; rw [XM.fresh_der] at this
  exact Option.isSome_iff_ne_none.mp this.1

/-- The dependencies that derived `d` had in state `a` have not changed in state `b`: each has in `b` the
  version it had in `a` (sec-newversion; `version_new` says what gives a derived a new version, and
  `XM.setS` gives one to a source exactly for a value that is not strictly equal). -/
def Unchanged (d : Nat) (a b : St P) : Prop := ∀ e ∈ a.d.deps d, b.d.curVer e.sig = a.d.curVer e.sig

/-- Between two states with no disconnection that aborted a signal of `d` and no changed dependency, an
  evaluated derived that is up to date in the first is not evaluated. -/
theorem no_eval {d : Nat} {a b : St P} (hg : Grows a b) (hf : XM.fresh a.d (.der d)) (hc : b.cuts d = a.cuts d)
    (hu : Unchanged d a b) : Kept d a b := by
  rcases hg.der d with h | h
  · exact h
  · exfalso
    rw [XM.fresh_der] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    rcases h.why with hw | hw | hw | ⟨e, he, hw⟩
    · rw [hw] at h1; cases h1
    · rw [h2] at hw; cases hw
    · omega
    · have := hu e he; have := (h3 e he).1; omega

/-! ### derived.memo, derived.error -/

/-- **Memoization** (derived.memo). Read derived `d` in any state `w` of a program; let any operations follow
  (any event handlers, which may read `d` any number of times and write anything, flushes, declarations,
  disconnections). If at the end no dependency of `d` has changed, then the function of `d` was called at
  most once: at most once by the first read, and never after it. The hypothesis on `cuts` excludes the
  disconnections that aborted an abort signal of `d`, as the requirement does.

  A dependency that is a derived may have been evaluated again in between, any number of times: it is unchanged
  when the results were strictly equal (`Stored.eq`), so this covers a write that reaches `d` only through
  a derived whose value stays the same. -/
theorem memo (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true) (ops : List (Op P)) :
    let w1 := ((readOp d).run g w).1
    let w2 := runOps g w1 ops
    w2.st.cuts d = w1.st.cuts d → Unchanged d w1.st w2.st →
    w2.st.d.runs d = w1.st.d.runs d ∧ w1.st.d.runs d ≤ w.st.d.runs d + 1 := by
  intro w1 w2 hc hu
  have e1 : w1.st = readSt g d w.st := by show ((readOp d).run g w).1.st = _; rw [readOp_run g hd]
  obtain ⟨_, _, hf, _, ho⟩ := read_ok g d hw.st
  have hl := (runOps_ok g ops (op_ok g (readOp d) hw).1).2
  refine ⟨(no_eval hl.st (e1 ▸ hf) hc hu).runs, ?_⟩
  rw [e1]
  cases ho with
  | kept h => rw [h.runs]; exact Nat.le_succ _
  | evaluated _ _ _ _ _ h => rw [h.runs]; exact Nat.le_refl _

/-- **A read returns the memoized completion** (derived.memo, derived.error). If, moreover, `d` was not assigned
  in between, a later read of `d` completes as the first one: with the same value (the same object), or by
  throwing the same exception. The dependencies are compared after the later read, since the read brings
  them up to date. -/
theorem memo_value (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true) (ops : List (Op P)) :
    let r1 := (readOp d).run g w
    let w2 := runOps g r1.1 ops
    let r3 := (readOp d).run g w2
    r3.1.st.cuts d = r1.1.st.cuts d → r3.1.st.asn d = r1.1.st.asn d → Unchanged d r1.1.st r3.1.st →
    r3.2 = r1.2 ∧ r3.1.st.d.runs d = r1.1.st.d.runs d := by
  intro r1 w2 r3 hc ha hu
  have hw1 := (op_ok g (readOp d) hw).1
  obtain ⟨hw2, hl2⟩ := runOps_ok g ops hw1
  obtain ⟨hw3, hl3⟩ := op_ok g (readOp d) hw2
  have hl := hl2.trans hl3
  have e1 : r1 = _ := readOp_run g hd
  have hd2 : w2.st.made d = true := hl2.st.made d ((op_ok g (readOp d) hw).2.st.made d hd)
  have e3 : r3 = _ := readOp_run g hd2
  obtain ⟨_, _, hf, _, _⟩ := read_ok g d hw.st
  have hk := no_eval hl.st (show XM.fresh r1.1.st.d (.der d) by rw [e1]; exact hf) hc hu
  refine ⟨?_, hk.runs⟩
  have hv := (hk.val (hk.ver ha)).1
  have h3 : r3.2 = r3.1.st.d.cur (.der d) := by rw [e3]
  have h1 : r1.2 = r1.1.st.d.cur (.der d) := by rw [e1]
  rw [h3, h1]; simp only [XM.DS.cur]
  rw [show r3.1.st.d.dval d = r1.1.st.d.dval d from hv]

/-- **An exception of the function is thrown by the read** (derived.error). When a read evaluates `d` and its
  function throws `x`, the read throws the same value `x`; it is kept, with its identity, until the next
  evaluation (`memo_value`). -/
theorem error_thrown (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true) (x : JV P)
    (hr : ((readOp d).run g w).1.st.d.runs d ≠ w.st.d.runs d)
    (hx : ((readOp d).run g w).1.st.last d = some (.error x)) :
    ((readOp d).run g w).2 = .error x := by
  rw [readOp_run g hd] at hr hx ⊢
  dsimp only at hr hx ⊢
  obtain ⟨_, _, _, _, ho⟩ := read_ok g d hw.st
  cases ho with
  | kept h => exact absurd h.runs hr
  | evaluated s _ _ _ _ h =>
    rw [h.last] at hx
    have h' := h.ne (by rw [Option.some.inj hx]; simp [same])
    simp only [XM.DS.cur]; rw [h'.1, Option.some.inj hx]; rfl

/-- **A changed dependency** (derived.error, derived.override.reset, derived.lazy.recompute): when, after a
  later read of `d`, some dependency that `d` had in an earlier state `a` in which it was up to date has
  another version than it had in `a`, the function of `d` was called again in between; and if `d` was not
  assigned in between, it does not hold an assigned value. -/
theorem changed_reruns {d : Nat} {a b : St P} (hg : Grows a b) (ha : XM.fresh a.d (.der d))
    (hb : XM.fresh b.d (.der d)) (hch : ∃ e ∈ a.d.deps d, b.d.curVer e.sig ≠ a.d.curVer e.sig) :
    a.d.runs d < b.d.runs d ∧ (b.asn d = a.asn d → b.d.asg d = false) := by
  obtain ⟨e, he, hne⟩ := hch
  rcases hg.der d with h | h
  · exfalso
    rw [XM.fresh_der] at ha hb
    have h1 := (hb.2.2 e (h.deps ▸ he)).1
    have h2 := (ha.2.2 e he).1
    exact hne (h1.trans h2.symm)
  · exact ⟨h.runs, h.asg⟩

/-- **After a changed dependency, the derived is evaluated again** (derived.error: until one of the
  dependencies read before the exception changes). Read `d` in `w`, let any operations follow, and read `d`
  again: if some dependency of the first read's state has changed, the function was called again. The
  dependencies are the signals that the last evaluation read, which for an exception are those read before
  it (`deps_are_reads`). -/
theorem changed_dependency_reruns (g : Graph P) {w : W P} (hw : WInv g.N w) (d : Nat) (hd : w.st.made d = true)
    (ops : List (Op P)) :
    let w1 := ((readOp d).run g w).1
    let w3 := ((readOp d).run g (runOps g w1 ops)).1
    (∃ e ∈ w1.st.d.deps d, w3.st.d.curVer e.sig ≠ w1.st.d.curVer e.sig) →
    w1.st.d.runs d < w3.st.d.runs d := by
  intro w1 w3 hch
  have hw1 := (op_ok g (readOp d) hw).1
  obtain ⟨hw2, hl2⟩ := runOps_ok g ops hw1
  obtain ⟨_, hl3⟩ := op_ok g (readOp d) hw2
  have hd2 : (runOps g w1 ops).st.made d = true := hl2.st.made d ((op_ok g (readOp d) hw).2.st.made d hd)
  have f1 : XM.fresh w1.st.d (.der d) := by
    show XM.fresh ((readOp d).run g w).1.st.d _; rw [readOp_run g hd]; exact (read_ok g d hw.st).2.2.1
  have f3 : XM.fresh w3.st.d (.der d) := by
    show XM.fresh ((readOp d).run g (runOps g w1 ops)).1.st.d _
    rw [readOp_run g hd2]; exact (read_ok g d hw2.st).2.2.1
  exact (changed_reruns (hl2.trans hl3).st f1 f3 hch).1

/-! ### The dependencies are the tracked reads -/

/-- The signal that an operation reads tracked, if any (sec-adddependency): a tracked Get, the source of a
  property of a state proxy, and the derived of an update expression. -/
def Act.reads (a : Act P) (st : St P) : Option Sig :=
  match a with
  | .get true s => some s
  | .prop (.obj a) key =>
    match st.heap[a]? with
    | some (.proxy ver keys) => (propSrc ver keys key).map .src
    | _ => none
  | .update d _ _ => some (.der d)
  | _ => none

/-- Whether a tracked read of `s` is recorded: not for a source that the run created, and not for a derived
  whose declaration was not evaluated or that the running derived may not read (the read throws). -/
def recorded (m : Mode) (s : Sig) (st : St P) (r : Run P) : Bool :=
  match s with
  | .src i => !(r.own.contains i)
  | .der j => st.made j && m.below j

/-- The tracked reads that a run of a program makes, in order: those of its operations until it returns or
  throws. -/
def treads (N : Ora P) (up : Nat → St P → St P) (m : Mode) : Code P → St P → Run P → List Sig
  | .ret _, _, _ => []
  | .throw _, _, _ => []
  | .act a k, st, r =>
    let o := step N up m a st r
    ((a.reads st).filter (fun s => recorded m s st r)).toList ++ treads N up m (k o.res) o.st o.run
  | .var v k, st, r => let q := newVar v st r; treads N up m (k q.2.1) q.1 q.2.2

theorem recordX_sigs (acc : List (Dep (Cmp P))) (s : Sig) (ver : Nat) (x : Cmp P) (t : Sig) :
    (∃ e ∈ XM.recordX acc s ver x, e.sig = t) ↔ (∃ e ∈ acc, e.sig = t) ∨ t = s := by
  unfold XM.recordX
  split
  · rename_i h
    refine ⟨.inl, fun h' => ?_⟩
    rcases h' with h' | h'
    · exact h'
    · subst h'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨e, he, hs, _⟩ := lookup_mem hv
      exact ⟨e, he, hs⟩
  · constructor
    · rintro ⟨e, he, hs⟩
      rcases List.mem_append.mp he with h | h
      · exact .inl ⟨e, h, hs⟩
      · simp only [List.mem_singleton] at h; subst h; exact .inr hs.symm
    · rintro (⟨e, he, hs⟩ | h)
      · exact ⟨e, List.mem_append_left _ he, hs⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), h.symm⟩

theorem readSig_sigs (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) (t : Bool) (s : Sig) (st : St P) (r : Run P)
    (x : Sig) : (∃ e ∈ (readSig up m t s st r).run.acc, e.sig = x) ↔
      (∃ e ∈ r.acc, e.sig = x) ∨ (t = true ∧ recorded m s st r = true ∧ x = s) := by
  have hm' : (m != .none) = true := by simpa using hm
  cases s with
  | src i =>
    simp only [readSig, note, hm', recorded, Run.owns]
    cases t <;> cases h : r.own.contains i <;> simp [recordX_sigs, h]
  | der j =>
    simp only [readSig, recorded]
    cases h1 : st.made j
    · simp [throwErr]
    · cases h2 : m.below j
      · simp [throwErr]
      · simp only [note, hm', Run.owns]
        cases t <;> simp [recordX_sigs]

theorem throwErr_run (kind : String) (st : St P) (r : Run P) : (throwErr kind st r).run = r := rfl

theorem proxify_acc (v : JV P) (st : St P) (r : Run P) : (proxify v st r).2.2.acc = r.acc := by
  unfold proxify; split
  · split <;> rfl
  · rfl

theorem assignD_run (N : Ora P) (up : Nat → St P → St P) (m : Mode) (d : Nat) (v : JV P) (st : St P) (r : Run P) :
    (assignD N up m d v st r).run = r := by
  unfold assignD; split
  · rfl
  · split <;> rfl

theorem step_sigs (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) (a : Act P) (st : St P) (r : Run P)
    (x : Sig) : (∃ e ∈ (step N up m a st r).run.acc, e.sig = x) ↔
      (∃ e ∈ r.acc, e.sig = x) ∨ x ∈ ((a.reads st).filter (fun s => recorded m s st r)).toList := by
  cases a with
  | get t s =>
    simp only [step]; rw [readSig_sigs up hm]
    cases t <;> simp [Act.reads, Option.filter]
    · by_cases h : recorded m s st r = true <;> simp [h, eq_comm]
  | prop o key =>
    cases o with
    | obj a =>
      cases h : st.heap[a]? with
      | none => simp [step, Act.reads, h]
      | some ob =>
        cases ob with
        | plain ps => simp [step, Act.reads, h]
        | err k => simp [step, Act.reads, h]
        | proxy ver keys =>
          cases h' : propSrc ver keys key with
          | none => simp [step, Act.reads, h, h']
          | some i =>
            simp only [step, Act.reads, h, h']; rw [readSig_sigs up hm]
            simp only [Option.map_some, Option.filter]
            by_cases h : recorded m (.src i) st r = true <;> simp [h, eq_comm]
    | undef => simp [step, Act.reads, throwErr_run]
    | prim p => simp [step, Act.reads]
  | setProp o key v =>
    have : (step N up m (.setProp o key v) st r).run.acc = r.acc := by
      simp only [step]
      split
      · split
        · rfl
        · split
          · rfl
          · split
            · exact proxify_acc v st r
            · rfl
        · rfl
      · rfl
      · rfl
    rw [this]; simp [Act.reads]
  | set i v =>
    have : (step N up m (.set i v) st r).run.acc = r.acc := by
      simp only [step]; split
      · rfl
      · exact proxify_acc v st r
    rw [this]; simp [Act.reads]
  | assign d v => simp only [step]; rw [assignD_run]; simp [Act.reads]
  | update d pre inc =>
    have : (step N up m (.update d pre inc) st r).run = (readSig up m true (.der d) st r).run := by
      simp only [step]
      split
      · rfl
      · split
        · rfl
        · exact assignD_run ..
    rw [this, readSig_sigs up hm]
    simp only [Act.reads, Option.filter]
    by_cases h : recorded m (.der d) st r = true <;> simp [h, eq_comm]
  | obj ps => simp [step, Act.reads]
  | state v => simp only [step]; rw [proxify_acc]; simp [Act.reads]
  | signal => simp [step, Act.reads]

/-- **The recorded dependencies of a run are the signals that it read tracked** before it returned or threw
  (sec-adddependency, derived.deps.sync, derived.error). -/
theorem exec_sigs (N : Ora P) (up : Nat → St P → St P) {m : Mode} (hm : m ≠ .none) : ∀ (c : Code P) (st : St P) (r : Run P)
    (x : Sig), (∃ e ∈ (exec N up m c st r).run.acc, e.sig = x) ↔ (∃ e ∈ r.acc, e.sig = x) ∨ x ∈ treads N up m c st r
  | .ret _, st, r, x => by simp [exec, treads]
  | .throw _, st, r, x => by simp [exec, treads]
  | .act a k, st, r, x => by
    simp only [exec, treads]
    rw [exec_sigs N up hm (k (step N up m a st r).res), step_sigs N up hm, List.mem_append, or_assoc]
  | .var v k, st, r, x => by
    simp only [exec, treads]
    rw [exec_sigs N up hm (k (newVar v st r).2.1)]
    simp only [newVar, proxify_acc]

/-- The code that an evaluation of a derived runs: its function, if it is callable. -/
def Decl.code? : Decl P → Option (Code P)
  | .expr c => some c
  | .byFn c => some c
  | .byVal _ => none

/-- **The dependencies of a derived after an evaluation** (derived.error: "the dependencies read before the
  exception"; derived.override.reset: also when an assignment caused the evaluation): when UpdateDerived evaluates `d`,
  its dependencies are the signals that its function read tracked in that call, until it returned or threw. -/
theorem deps_are_reads (g : Graph P) {st : St P} (hi : Inv g.N st) (d : Nat) (hr : 0 < st.rd d ∨ 0 < st.asn d) (c : Code P)
    (hc : (g.decl d).code? = some c) (hrun : (upd g d st).d.runs d ≠ st.d.runs d) :
    ∃ s, Grows st s ∧ ∀ x, (∃ e ∈ (upd g d st).d.deps d, e.sig = x) ↔ x ∈ treads g.N (upBelow g d) (.derived d) c s {} := by
  have ho := upd_cases g d st hi hr
  cases ho with
  | kept h => exact absurd h.runs hrun
  | evaluated s h1 _ _ _ _ h2 =>
    refine ⟨s, h1.toGrows, fun x => ?_⟩
    rw [h2]
    have : call g.N (upBelow g d) d (g.decl d) s = exec g.N (upBelow g d) (.derived d) c s {} := by
      cases h : g.decl d <;> rw [h] at hc <;> simp [Decl.code?] at hc <;> subst hc <;> rfl
    rw [this, exec_sigs g.N _ (by simp)]
    simp

end SvelteReactivity.Pkg05DerivedEffects02
