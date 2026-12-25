/-
  Annex D.1, labelled statements at the top level of the instance script
  (sec-annex-d-lean-script-labels): req mode.runes.other-labels says that in runes mode a statement
  with a label other than `$` "is evaluated once, when the instance script is evaluated, as
  ECMAScript specifies; it is not reactive and MUST NOT be evaluated again when state that it reads
  changes".

  The module has two descriptions of an instance script and compares them. `ev` is the evaluation
  that ECMA-262 specifies for the statements of the model, with completion records and
  LabelledEvaluation. `comp` compiles a script to the function of an effect of the extended machine
  (`MachineEffects.lean`), where state variables are sources, reads and writes are Get and Set, and
  output to the console is a write of a source that never compares equal, so the machine's record of
  writes is the console. `component` is the graph of a component: the instance script is the function
  of a root effect, and in legacy mode every top-level statement with the label `$` is an effect of
  its own (sec-legacy-reactive-syntax), which is the behaviour that other labels must not have.

  Simplifications: the values of the state variables are natural numbers; the statements are blocks,
  output, assignment, `if`, `break` with a label and labelled statements; the instance script is the
  function of a root effect, since the effect that mounts a component runs its function once like a
  root effect does; legacy statements run in source order.

  Clause references: sec-mode-determination, sec-createeffect, sec-get, sec-set, sec-flushbatch.
-/
import SvelteReactivity.MachineUnifyRootRuns

namespace SvelteReactivity.Pkg01SourceText02

open SvelteReactivity SvelteReactivity.XM

/-! ### Scripts and their evaluation in ECMAScript -/

/-- An expression over the state variables (sec-get). -/
inductive Exp where
  | num (n : Nat)
  | var (i : Nat)
  | add (a b : Exp)

/-- A statement of the instance script (req mode.runes.other-labels): `log` writes a value to the
  console, `set` assigns a state variable, `labeled` is a labelled statement and `brk` is `break`
  with a label. -/
inductive Stm where
  | skip
  | seq (a b : Stm)
  | log (e : Exp)
  | set (i : Nat) (e : Exp)
  | cond (c : Exp) (a b : Stm)
  | labeled (l : String) (s : Stm)
  | brk (l : String)

/-- The values of the state variables. -/
abbrev Env := Nat → Nat

/-- The value of an expression. -/
def Exp.val (env : Env) : Exp → Nat
  | .num n => n
  | .var i => env i
  | .add a b => a.val env + b.val env

/-- The result of a statement: its completion (`none` is normal, `some l` is a break completion with
  target `l`), the values of the state variables and the output. -/
structure Res where
  c : Option String
  env : Env
  out : List Nat

/-- The evaluation of a statement as ECMA-262 specifies it (req mode.runes.other-labels): a list of
  statements stops at the first abrupt completion, and a labelled statement evaluates its body once
  and turns a break completion whose target is its label into a normal completion. -/
def ev : Stm → Env → Res
  | .skip, env => ⟨none, env, []⟩
  | .seq a b, env =>
    let r := ev a env
    match r.c with
    | none => let q := ev b r.env; ⟨q.c, q.env, r.out ++ q.out⟩
    | some _ => r
  | .log e, env => ⟨none, env, [e.val env]⟩
  | .set i e, env => ⟨none, fset env i (e.val env), []⟩
  | .cond c a b, env => if c.val env = 0 then ev b env else ev a env
  | .labeled l s, env =>
    let r := ev s env
    if r.c = some l then ⟨none, r.env, r.out⟩ else r
  | .brk l, env => ⟨some l, env, []⟩

/-! ### The compiled script -/

/-- The source of a state variable; source 0 is the console. -/
def cell (i : Nat) : Sig := .src (i + 1)

/-- Evaluates an expression with Get (sec-get) and passes its value on. -/
def readX : Exp → (Nat → EP Nat Unit) → EP Nat Unit
  | .num n, k => k n
  | .var i, k => .read (cell i) fun r => match r with
    | .ok v => k v
    | .error _ => .throw
  | .add a b, k => readX a fun x => readX b fun y => k (x + y)

/-- The compiled form of a statement, with the continuation for its completion. A labelled statement
  is its body: nothing is created for it (req mode.runes.other-labels). -/
def comp : Stm → (Option String → EP Nat Unit) → EP Nat Unit
  | .skip, k => k none
  | .seq a b, k => comp a fun c => match c with
    | none => comp b k
    | some l => k (some l)
  | .log e, k => readX e fun v => .write 0 v (k none)
  | .set i e, k => readX e fun v => .write (i + 1) v (k none)
  | .cond c a b, k => readX c fun v => if v = 0 then comp b k else comp a k
  | .labeled l s, k => comp s fun c => if c = some l then k none else k c
  | .brk l, k => k (some l)

/-- A top-level statement of the instance script with its label, if any. -/
structure Item where
  label : Option String
  body : Stm

/-- The mode of the component and the top-level statements of its instance script
  (sec-mode-determination). -/
structure Script where
  runes : Bool
  items : List Item

/-- Whether a top-level statement is a legacy reactive statement: in legacy mode, one with the label
  `$` (req mode.runes.reactive-statement, req mode.runes.other-labels). -/
def reactive (runes : Bool) (it : Item) : Bool := !runes && it.label == some "$"

/-- The statement that an item is in ECMAScript. -/
def Item.stm (it : Item) : Stm :=
  match it.label with
  | none => it.body
  | some l => .labeled l it.body

/-- A statement list. -/
def block : List Stm → Stm
  | [] => .skip
  | s :: ss => .seq s (block ss)

/-- The statements that the instance script evaluates itself. -/
def Script.own (S : Script) : List Item := S.items.filter (fun it => !reactive S.runes it)

/-- The legacy reactive statements of the script. -/
def Script.react (S : Script) : List Item := S.items.filter (reactive S.runes)

/-- Creates the effects of templates `t, …, t + n - 1` (sec-createeffect). -/
def spawnAll : Nat → Nat → EP Nat Unit
  | 0, _ => .done none
  | n + 1, t => .spawn t (spawnAll n (t + 1))

/-- The function of the effect that evaluates the instance script. -/
def Script.fn (S : Script) : EP Nat Unit :=
  comp (block (S.own.map Item.stm)) fun _ => spawnAll S.react.length 1

/-- The graph of a component (sec-createeffect): template 0 is the root effect that evaluates the
  instance script, template `k + 1` the effect of the legacy reactive statement `k`. A write to the
  console is never a write of an equal value. -/
def component (S : Script) : MG Nat Unit Unit where
  x := { fn := fun _ => .ret 0, srcEq := some fun i v w => i != 0 && v == w,
         strictEq := fun a b => a == b, stale := (), isError := fun _ => false }
  kind t := if t = 0 then .root else .sync
  prog t := match t with
    | 0 => S.fn
    | k + 1 => match S.react[k]? with
      | some it => comp it.stm fun _ => .done none
      | none => .done none
  limit := 1000

/-- The output so far: the writes of source 0 in the order in which they were made. -/
def console (st : MS Nat Unit Unit) : List Nat :=
  st.bws.filterMap fun w => if w.2.1 = 0 then some w.2.2 else none

/-- The values of the state variables in a state of the machine. -/
def envOf (st : MS Nat Unit Unit) : Env := fun i => st.d.sval (i + 1)

/-- The number of steps of an expression. -/
def Exp.steps : Exp → Nat
  | .num _ => 0
  | .var _ => 1
  | .add a b => a.steps + b.steps

/-- A bound of the number of steps of a statement. -/
def Stm.steps : Stm → Nat
  | .skip => 0
  | .seq a b => a.steps + b.steps
  | .log e => e.steps + 1
  | .set _ e => e.steps + 1
  | .cond c a b => c.steps + a.steps + b.steps
  | .labeled _ s => s.steps
  | .brk _ => 0

/-! ### The compiled script computes the evaluation -/

/-- What the statements of the instance script keep: no effect is created, no run starts, and
  nothing is scheduled when no effect has a dependency. -/
structure Kept (st st' : MS Nat Unit Unit) : Prop where
  effs : st'.effs = st.effs
  next : st'.next = st.next
  frames : st'.frames = st.frames
  stk : st'.stk = st.stk
  held : st'.held = st.held
  exc : st'.exc = st.exc
  count : st'.count = st.count
  evs : st'.ev = st.ev
  lw : st'.d.lw = st.d.lw
  sched : (∀ e r, st.effs e = some r → r.deps = []) → st'.sched = st.sched

theorem Kept.refl (st : MS Nat Unit Unit) : Kept st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Kept.trans {a b c : MS Nat Unit Unit} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  ⟨h2.effs.trans h1.effs, h2.next.trans h1.next, h2.frames.trans h1.frames, h2.stk.trans h1.stk,
    h2.held.trans h1.held, h2.exc.trans h1.exc, h2.count.trans h1.count, h2.evs.trans h1.evs,
    h2.lw.trans h1.lw, fun h => (h2.sched (by rw [h1.effs]; exact h)).trans (h1.sched h)⟩

/-- The run in progress is that of an effect whose reads are not tracked (a root effect), and no
  write of an abort listener waits. -/
def Untracked (S : Script) (st : MS Nat Unit Unit) : Prop :=
  tracksTop (component S) st = false ∧ st.d.lw = []

theorem Untracked.keep {S : Script} {st st' : MS Nat Unit Unit} (h : Untracked S st) (k : Kept st st') :
    Untracked S st' := by
  refine ⟨?_, k.lw.trans h.2⟩
  have := h.1
  unfold tracksTop at this ⊢
  rw [k.stk, k.effs]; exact this

/-- No effect has a dependency: a change of a source schedules nothing (MarkReactions,
  sec-markreactions). -/
theorem affected_nil {st : MS Nat Unit Unit} (h : ∀ e r, st.effs e = some r → r.deps = []) (x : Sig) :
    affected st x = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨r, hr, hd⟩ := affected_some he
  exact hd (h e r hr)

theorem markAll_nil {st : MS Nat Unit Unit} (h : ∀ e r, st.effs e = some r → r.deps = []) (x : Sig) :
    markAll st x = st := by
  unfold markAll; rw [affected_nil h]; rfl

theorem tracksTop_cons {g : MG Nat Unit Unit} {st : MS Nat Unit Unit} {f : Fr Nat Unit} {fs : List (Fr Nat Unit)}
    {r : ER Nat Unit} (h1 : st.stk = f :: fs) (h2 : st.effs f.e = some r) :
    tracksTop g st = (g.kind r.t != .root) := by
  unfold tracksTop; rw [h1]; simp only [h2]

/-- Get of a state variable in the instance script (sec-get). -/
theorem readE_cell {S : Script} {st : MS Nat Unit Unit} (h : st.d.lw = []) (i : Nat) :
    readE (component S) false (cell i) st = (st, .ok (envOf st i)) := by
  unfold readE cell XM.get drainD
  simp only [Bool.false_eq_true, ↓reduceIte, h, wrList, List.foldl_nil]
  refine Prod.ext ?_ rfl
  obtain ⟨d, _⟩ := st
  obtain ⟨_⟩ := d
  simp only at h
  subst h; rfl

/-- Set of a source with ActiveReaction null (sec-internalset): the value, the record of the write,
  and what is kept. -/
theorem wr_plain (S : Script) (st : MS Nat Unit Unit) (i v : Nat) :
    Kept st (wr (component S) false st i v) ∧
    (wr (component S) false st i v).d.sval = fset st.d.sval i v ∧
    console (wr (component S) false st i v) = console st ++ (if i = 0 then [v] else []) := by
  by_cases he : (component S).x.srcEquals i v (st.d.sval i) = true
  · have hw : wr (component S) false st i v = st := by unfold wr; rw [ite_eq_left he]
    have he' : i ≠ 0 ∧ v = st.d.sval i := by
      simpa [XGraph.srcEquals, component] using he
    rw [hw]
    refine ⟨Kept.refl _, ?_, by simp [he'.1]⟩
    funext j
    unfold fset
    split
    · rename_i hj; rw [hj]; exact he'.2.symm
    · rfl
  · have hw : wr (component S) false st i v =
        markAll ({ ensureBatch st with d := setS (component S).x i v (ensureBatch st).d, bws := (ensureBatch st).bws ++ [((ensureBatch st).bid, i, v)] } : MS Nat Unit Unit) (.src i) := by
      unfold wr; rw [ite_eq_right he]; rfl
    obtain ⟨b, hb, _⟩ := ensureBatch_eq st
    rw [hb] at hw
    obtain ⟨l, hm, _⟩ := markAll_eq ({ st with bopen := true, bid := b, d := setS (component S).x i v st.d, bws := st.bws ++ [(b, i, v)] } : MS Nat Unit Unit) (.src i)
    have hs : setS (component S).x i v st.d = { st.d with sval := fset st.d.sval i v, sver := fset st.d.sver i (st.d.wv + 1), wv := st.d.wv + 1 } := by
      unfold setS; rw [ite_eq_right he]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hd => ?_⟩
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm]
      · rw [hw, hm, hs]
      · rw [hw]; have hx := congrArg MS.sched (markAll_nil (st := { st with bopen := true, bid := b, d := setS (component S).x i v st.d, bws := st.bws ++ [(b, i, v)] }) hd (.src i)); exact hx
    · rw [hw, hm, hs]
    · rw [hw, hm]
      unfold console
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      split <;> simp_all

theorem fset_env {st st' : MS Nat Unit Unit} {i v : Nat} (h : st'.d.sval = fset st.d.sval (i + 1) v) :
    envOf st' = fset (envOf st) i v := by
  funext j
  unfold envOf
  rw [h]
  simp [fset]

variable {S : Script}

/-- The machine evaluates an expression to its value and changes nothing. -/
theorem go_readX (e : Exp) : ∀ (k : Nat → EP Nat Unit) (st : MS Nat Unit Unit) (n : Nat), Untracked S st →
    go (component S) (n + e.steps) (.exec (readX e k)) st = go (component S) n (.exec (k (e.val (envOf st)))) st := by
  induction e with
  | num m => intro k st n _; rfl
  | var i =>
    intro k st n h
    show go (component S) (n + 1) _ st = _
    rw [readX, go]
    simp only [h.1, readE_cell h.2]
    rfl
  | add a b iha ihb =>
    intro k st n h
    show go (component S) (n + (a.steps + b.steps)) _ st = _
    rw [show n + (a.steps + b.steps) = n + b.steps + a.steps by omega, readX, iha _ _ _ h, ihb _ _ _ h]
    rfl

/-- **The compiled script computes the evaluation of ECMA-262** (req mode.runes.other-labels): from
  any state of the machine whose run in progress is not tracked, the statement reaches its
  continuation with the completion, the state variables and the output that `ev` gives, for every
  statement and every continuation, and creates no effect. -/
theorem go_comp (s : Stm) : ∀ (k : Option String → EP Nat Unit) (st : MS Nat Unit Unit), Untracked S st →
    ∃ m st', m ≤ s.steps ∧ Kept st st' ∧ envOf st' = (ev s (envOf st)).env ∧
      console st' = console st ++ (ev s (envOf st)).out ∧
      ∀ n, go (component S) (n + m) (.exec (comp s k)) st =
        go (component S) n (.exec (k (ev s (envOf st)).c)) st' := by
  induction s with
  | skip => intro k st _; exact ⟨0, st, Nat.le_refl _, Kept.refl _, rfl, by simp [ev], fun _ => rfl⟩
  | brk l => intro k st _; exact ⟨0, st, Nat.le_refl _, Kept.refl _, rfl, by simp [ev], fun _ => rfl⟩
  | seq a b iha ihb =>
    intro k st h
    obtain ⟨m, st1, hm, k1, e1, c1, g1⟩ := iha (fun c => match c with
      | none => comp b k
      | some l => k (some l)) st h
    cases hc : (ev a (envOf st)).c with
    | some l =>
      have hev : ev (.seq a b) (envOf st) = ev a (envOf st) := by simp only [ev, hc]
      refine ⟨m, st1, Nat.le_trans hm (Nat.le_add_right _ _), k1, by rw [hev]; exact e1, by rw [hev]; exact c1,
        fun n => ?_⟩
      rw [comp, g1 n, hev, hc]
    | none =>
      obtain ⟨m2, st2, hm2, k2, e2, c2, g2⟩ := ihb k st1 (h.keep k1)
      have hev : ev (.seq a b) (envOf st) = ⟨(ev b (envOf st1)).c, (ev b (envOf st1)).env,
          (ev a (envOf st)).out ++ (ev b (envOf st1)).out⟩ := by simp only [ev, hc, e1]
      refine ⟨m2 + m, st2, by show _ ≤ a.steps + b.steps; omega, k1.trans k2, by rw [hev]; exact e2, ?_, fun n => ?_⟩
      · rw [hev, c2, c1, List.append_assoc]
      · rw [comp, ← Nat.add_assoc, g1 (n + m2), hc, hev]
        exact g2 n
  | log e =>
    intro k st h
    obtain ⟨w1, w2, w3⟩ := wr_plain S st 0 (e.val (envOf st))
    refine ⟨1 + e.steps, _, by show _ ≤ e.steps + 1; omega, w1, ?_, w3, fun n => ?_⟩
    · funext i; show (wr _ _ _ _ _).d.sval (i + 1) = st.d.sval (i + 1); rw [w2]; simp [fset]
    · rw [comp, ← Nat.add_assoc, go_readX e _ _ _ h, go, h.1]; rfl
  | set i e =>
    intro k st h
    obtain ⟨w1, w2, w3⟩ := wr_plain S st (i + 1) (e.val (envOf st))
    refine ⟨1 + e.steps, _, by show _ ≤ e.steps + 1; omega, w1, fset_env w2, w3, fun n => ?_⟩
    rw [comp, ← Nat.add_assoc, go_readX e _ _ _ h, go, h.1]; rfl
  | cond c a b iha ihb =>
    intro k st h
    by_cases hv : c.val (envOf st) = 0
    · obtain ⟨m, st1, hm, k1, e1, c1, g1⟩ := ihb k st h
      refine ⟨m + c.steps, st1, by show _ ≤ c.steps + a.steps + b.steps; omega, k1, ?_, ?_, fun n => ?_⟩
      · rw [ev, ite_eq_left hv]; exact e1
      · rw [ev, ite_eq_left hv]; exact c1
      · rw [comp, ← Nat.add_assoc, go_readX c _ _ _ h, ite_eq_left hv, g1 n, ev, ite_eq_left hv]
    · obtain ⟨m, st1, hm, k1, e1, c1, g1⟩ := iha k st h
      refine ⟨m + c.steps, st1, by show _ ≤ c.steps + a.steps + b.steps; omega, k1, ?_, ?_, fun n => ?_⟩
      · rw [ev, ite_eq_right hv]; exact e1
      · rw [ev, ite_eq_right hv]; exact c1
      · rw [comp, ← Nat.add_assoc, go_readX c _ _ _ h, ite_eq_right hv, g1 n, ev, ite_eq_right hv]
  | labeled l s ih =>
    intro k st h
    obtain ⟨m, st1, hm, k1, e1, c1, g1⟩ := ih (fun c => if c = some l then k none else k c) st h
    refine ⟨m, st1, hm, k1, ?_, ?_, fun n => ?_⟩
    · rw [e1]; simp only [ev]; split <;> rfl
    · rw [c1]; simp only [ev]; split <;> rfl
    · rw [comp, g1 n]; simp only [ev]; split <;> rfl

/-! ### The mounted component -/

/-- The fuel that evaluates the instance script. -/
def Script.fuel (S : Script) : Nat := (block (S.own.map Item.stm)).steps + 2

/-- No statement of the script is a legacy reactive statement: the component is in runes mode
  (req mode.runes.other-labels), or no top-level label is `$`. -/
def Script.Ordinary (S : Script) : Prop := S.runes = true ∨ ∀ it ∈ S.items, it.label ≠ some "$"

theorem Script.Ordinary.own {S : Script} (h : S.Ordinary) : S.own = S.items := by
  unfold Script.own
  rw [List.filter_eq_self]
  intro it hi
  unfold reactive
  rcases h with h | h
  · simp [h]
  · have := h it hi
    simp [this]

theorem Script.Ordinary.react {S : Script} (h : S.Ordinary) : S.react = [] := by
  unfold Script.react
  rw [List.filter_eq_nil_iff]
  intro it hi
  unfold reactive
  rcases h with h | h
  · simp [h]
  · have := h it hi
    simp [this]

/-- The evaluation of the instance script by ECMA-262: its statements in order, each labelled
  statement as LabelledEvaluation specifies. -/
def Script.run (S : Script) (env : Env) : Res := ev (block (S.items.map Item.stm)) env

/-- A state in which no effect can run: no effect has a dependency, and nothing is scheduled. -/
structure Idle (st : MS Nat Unit Unit) : Prop where
  deps : ∀ e r, st.effs e = some r → r.deps = []
  sched : st.sched = []
  exc : st.exc = false
  lw : st.d.lw = []
  stk : st.stk = []

theorem idle_init (vals : Nat → Nat) : Idle (MS.init vals) :=
  ⟨fun _ _ h => (by cases h), rfl, rfl, rfl, rfl⟩

/-- **The instance script is evaluated when the component is mounted, as ECMA-262 specifies**
  (req mode.runes.other-labels). For every script in runes mode and every state in which no run is in
  progress, mounting the component writes to the console exactly what the evaluation of the
  statements writes, each labelled statement included, and leaves the state variables that it
  gives; it creates one effect, the root effect of the component, starts one run, that of this
  effect, and leaves nothing scheduled. -/
theorem mount_evaluates (hS : S.Ordinary) {st : MS Nat Unit Unit} (hi : Idle st) (n : Nat) :
    let st' := (TopOp.mount 0 (n + S.fuel)).run (component S) st
    console st' = console st ++ (S.run (envOf st)).out ∧ envOf st' = (S.run (envOf st)).env ∧
      st'.next = st.next + 1 ∧ (∃ r, st'.effs st.next = some r ∧ r.t = 0) ∧
      (∀ e, starts e st'.ev = starts e st.ev + if e = st.next then 1 else 0) ∧ Idle st' := by
  dsimp only
  let c0 : MS Nat Unit Unit := create 0 st
  let q : ER Nat Unit := ⟨0, none, [], [], false, false, false, none, 0, false⟩
  have htop : topEff st = none := by unfold topEff; rw [hi.stk]; rfl
  have hc : c0.effs st.next = some q := by
    show oset st.effs st.next _ st.next = _
    rw [htop]; exact ite_eq_left rfl
  have hab : abortE (component S) .rerun st.next c0 = c0 := by
    unfold abortE; rw [hc]; rfl
  let s1 : MS Nat Unit Unit := { c0 with effs := oset c0.effs st.next { q with forced := false, runs := q.runs + 1 }, stk := ⟨st.next, [], [], false⟩ :: c0.stk, ev := c0.ev ++ [MEv.start st.next q.runs] }
  have hst : startRun (component S) st.next c0 = s1 := by
    unfold startRun; simp only [hab, hc]; rfl
  have h1e : s1.effs st.next = some { q with forced := false, runs := q.runs + 1 } := ite_eq_left rfl
  have hu : Untracked S s1 := by
    refine ⟨?_, hi.lw⟩
    rw [tracksTop_cons (g := component S) (st := s1) rfl h1e]; rfl
  obtain ⟨m, s2, hm, k, he2, hc2, hg⟩ := go_comp (S := S) (block (S.own.map Item.stm))
    (fun _ => spawnAll S.react.length 1) s1 hu
  have hsp : ∀ x, (fun _ : Option String => spawnAll S.react.length 1) x = .done none := by
    intro x; simp only [hS.react]; rfl
  have hrun : ∀ j, go (component S) (j + 1 + m) (.exec S.fn) s1 = commitRun (component S) none s2 := by
    intro j
    unfold Script.fn
    rw [hg]
    show go (component S) (j + 1) (.exec ((fun _ : Option String => spawnAll S.react.length 1) none)) s2 = _
    rw [hsp none, go]
  have hstk2 : s2.stk = [⟨st.next, [], [], false⟩] := by
    rw [k.stk]; show _ :: st.stk = _; rw [hi.stk]
  have heff2 : s2.effs st.next = some { q with forced := false, runs := q.runs + 1 } := by rw [k.effs]; exact h1e
  let r3 : ER Nat Unit := { q with runs := 1, ran := true }
  let s3 : MS Nat Unit Unit := { s2 with stk := [], held := s2.held.filter (fun x => x ≠ st.next), effs := oset s2.effs st.next r3, ev := s2.ev ++ [MEv.stop st.next false false] }
  have h3e : s3.effs st.next = some r3 := ite_eq_left rfl
  have hcm : commitRun (component S) none s2 = s3 := by
    have hd : s3.dirtyB st.next = false := by unfold MS.dirtyB; rw [h3e]; rfl
    unfold commitRun
    simp only [hstk2, heff2]
    show (if s3.dirtyB st.next = true then schedule s3 st.next else s3) = s3
    rw [hd]; rfl
  have hx3 : s3.exc = false := by
    show s2.exc = false; rw [k.exc]; exact hi.exc
  have hgo : go (component S) (n + S.fuel) (.spawn 0) st = s3 := by
    have hf : n + S.fuel = ((n + ((block (S.own.map Item.stm)).steps - m)) + 1 + m) + 1 := by
      unfold Script.fuel; omega
    rw [hf, go]
    show (if (go (component S) _ (.exec S.fn) (startRun (component S) st.next c0)).exc then _ else
      attach (topEff st) st.next (go (component S) _ (.exec S.fn) (startRun (component S) st.next c0))) = _
    rw [hst, hrun, hcm, hx3, htop]
    rfl
  have hset : (TopOp.mount 0 (n + S.fuel)).run (component S) st = { s3 with count := 0 } := by
    show settle (go (component S) (n + S.fuel) (.spawn 0) st) = _
    rw [hgo]; unfold settle; rw [hx3]; rfl
  have hdeps1 : ∀ e r, s1.effs e = some r → r.deps = [] := by
    intro e r hr
    change oset (oset st.effs st.next _) st.next _ e = some r at hr
    simp only [oset] at hr
    split at hr
    · cases hr; rfl
    · rename_i hne
      exact hi.deps e r hr
  rw [hset]
  have henv : envOf s1 = envOf st := rfl
  rw [henv, hS.own] at he2 hc2
  refine ⟨hc2, he2, k.next, ⟨r3, h3e, rfl⟩, fun e => ?_, ?_⟩
  · show starts e (s2.ev ++ [MEv.stop st.next false false]) = _
    rw [k.evs]
    show starts e (((st.ev ++ [MEv.create st.next 0 (topEff st)]) ++ [MEv.start st.next 0]) ++ [MEv.stop st.next false false]) = _
    rw [starts_append, starts_append, starts_append]
    by_cases h : e = st.next
    · subst h; simp [starts]
    · simp [starts, h, Ne.symm h]
  · refine ⟨fun e r hr => ?_, ?_, hx3, ?_, rfl⟩
    · change oset s2.effs st.next r3 e = some r at hr
      simp only [oset] at hr
      split at hr
      · cases hr; rfl
      · rw [k.effs] at hr; exact hdeps1 e r hr
    · show s2.sched = []
      rw [k.sched hdeps1]; exact hi.sched
    · show s2.d.lw = []
      rw [k.lw]; exact hi.lw

/-! ### After the mount -/

/-- What can happen to the state of the component after it is mounted: a state variable is assigned
  (by an event handler, say), or `flushSync()` runs. -/
inductive Later where
  | set (i v : Nat)
  | flush (fuel : Nat)

/-- The operation of the machine. -/
def Later.op : Later → TopOp Nat
  | .set i v => .set (i + 1) v
  | .flush fuel => .flush (fuel + 1)

/-- The values of the state variables after an operation. -/
def Later.env (e : Env) : Later → Env
  | .set i v => fset e i v
  | .flush _ => e

/-- An operation after the mount changes the state variables as it says and writes nothing to the
  console, when no effect can run. -/
theorem later_step {st : MS Nat Unit Unit} (h : Idle st) (o : Later) :
    Idle (o.op.run (component S) st) ∧ console (o.op.run (component S) st) = console st ∧
      envOf (o.op.run (component S) st) = o.env (envOf st) ∧ (o.op.run (component S) st).ev = st.ev := by
  cases o with
  | set i v =>
    obtain ⟨w1, w2, w3⟩ := wr_plain S st (i + 1) v
    refine ⟨⟨fun e r hr => h.deps e r (by rw [← w1.effs]; exact hr), (w1.sched h.deps).trans h.sched,
      w1.exc.trans h.exc, w1.lw.trans h.lw, w1.stk.trans h.stk⟩, ?_, fset_env w2, w1.evs⟩
    exact w3.trans (by simp)
  | flush fuel =>
    have hg : go (component S) (fuel + 1) .flush st = { st with bopen := false } := by
      rw [go, ite_eq_right (by simp [component]), ite_eq_right (by simp [h.exc]), ite_eq_left h.sched]
    have hr : (Later.flush fuel).op.run (component S) st = { st with bopen := false, count := 0 } := by
      show settle (go (component S) (fuel + 1) .flush st) = _
      rw [hg]; unfold settle; simp only [h.exc]; rfl
    rw [hr]
    exact ⟨⟨h.deps, h.sched, h.exc, h.lw, h.stk⟩, rfl, rfl, rfl⟩

/-- **A labelled statement is evaluated once** (req mode.runes.other-labels). For every script in
  runes mode, whatever its top-level labels, for every initial state and for every sequence of
  assignments of state variables and flushes after the mount: the console holds exactly the output
  of one evaluation of the script by ECMA-262, so no statement was evaluated again when state that
  it reads changed, although the state variables did change. -/
theorem labels_once (hS : S.Ordinary) (vals : Nat → Nat) (n : Nat) (ops : List Later) :
    let st0 := (TopOp.mount 0 (n + S.fuel)).run (component S) (MS.init vals)
    let st := ops.foldl (fun s o => o.op.run (component S) s) st0
    console st = (S.run (fun i => vals (i + 1))).out ∧
      envOf st = ops.foldl Later.env (S.run (fun i => vals (i + 1))).env ∧ st.ev = st0.ev := by
  dsimp only
  obtain ⟨h1, h2, _, _, _, h3⟩ := mount_evaluates (S := S) hS (idle_init vals) n
  have key : ∀ (ops : List Later) (st : MS Nat Unit Unit), Idle st →
      console (ops.foldl (fun s o => o.op.run (component S) s) st) = console st ∧
      envOf (ops.foldl (fun s o => o.op.run (component S) s) st) = ops.foldl Later.env (envOf st) ∧
      (ops.foldl (fun s o => o.op.run (component S) s) st).ev = st.ev := by
    intro ops
    induction ops with
    | nil => intro st _; exact ⟨rfl, rfl, rfl⟩
    | cons o ops ih =>
      intro st h
      obtain ⟨a, b, c, d⟩ := later_step (S := S) h o
      obtain ⟨p, q, r⟩ := ih _ a
      exact ⟨p.trans b, by rw [List.foldl_cons, q, c]; rfl, r.trans d⟩
  obtain ⟨p, q, r⟩ := key ops _ h3
  exact ⟨p.trans h1, by rw [q, h2]; rfl, r⟩

/-! ### In any program -/

/-- **The instance script never runs again, in any program** (req mode.runes.other-labels). Whatever
  graph the component is part of (deriveds, effects that read and write the same state, nested
  flushes, exceptions, destructions) and whatever operations happened, the effect whose function is
  the instance script started at most one run; with `mount_evaluates`, its labelled statements were
  evaluated at most once. -/
theorem script_runs_once {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R) (hg : g.x.Acyclic)
    {st : MS V X R} (h : MReach g st) {e : Nat} {r : ER V X} (he : st.effs e = some r)
    (hk : g.kind r.t = .root) : starts e st.ev ≤ 1 ∧ e ∉ st.sched := by
  refine ⟨root_runs_once g hg h he hk, fun hs => ?_⟩
  obtain ⟨r', hr', hk'⟩ := root_never_scheduled g hg h hs
  rw [he] at hr'; cases hr'
  exact hk' hk

/-- A labelled statement whose body does not end with a break to its label is its body
  (req mode.runes.other-labels, req mode.runes.nested-dollar-label): the label has no other meaning,
  also when it is `$`. -/
theorem label_is_body (l : String) (s : Stm) (env : Env) (h : (ev s env).c ≠ some l) :
    ev (.labeled l s) env = ev s env := by
  simp only [ev, ite_eq_right h]

end SvelteReactivity.Pkg01SourceText02
