/-
  Annex D.6 (SvelteRender): build-time checks of the model of `Pkg09ControlFlow07.lean`, and examples that
  satisfy the hypotheses of the theorems of `Pkg09ControlFlow07Reqs.lean`.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow07Idle

namespace SvelteRender.Pkg09ControlFlow07.Examples

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero typeOf)

/-- The signal `s`. -/
def sig (s : Nat) : Ex := .read s .ret

/-- Signals with the values `vs` (sec-reactivity-signals). -/
def signals (vs : List JV) : Store := { val := fun s => vs[s]?.getD .undef, ver := fun _ => 0 }

/-- A component with an `$effect.pre`, a text and an `$effect` that read signal `s`. -/
def child (s : Nat) : Tpl := .comp "C" (sig s) fun _ => .seq (.eff true "pre" (sig s)) (.seq (.dom none (sig s)) (.eff false "eff" (sig s)))

/-- `{#if s0}{s1}<C/>{:else if s2}{s1}{/if}` (sec-if-block-client). -/
def ifT : Tpl := .ifb [⟨"a", sig 0⟩, ⟨"b", sig 2⟩]
  (fun i => if i = 0 then .seq (.dom none (sig 1)) (child 3) else .dom none (sig 1)) none

/-- `{#key s0}{s1}<C/>{/key}`, with an outro if `out` (sec-key-block-client). -/
def keyT (legacy out : Bool) : Tpl := .keyb legacy ⟨"k", sig 0⟩ (.elem "p" out (.seq (.dom none (sig 1)) (child 0)))

/-- The names of the events of a log, for the checks. -/
def show' (l : List Ev) : List String := l.map fun
  | .begin b => s!"begin {b}"
  | .eval b i _ => s!"eval {b}.{i}"
  | .write i _ => s!"write {i}"
  | .run i n _ => s!"run {i} {n}"
  | .tear i n => s!"off {i} {n}"
  | .init i n _ => s!"init {i} {n}"

/-- Every reached test is evaluated again. -/
def again : Nat → Nat → Bool := fun _ _ => false
/-- An evaluation is reused whenever that is allowed. -/
def reuse : Nat → Nat → Bool := fun _ _ => true

/-- The state after the mount of `t` with the values `vs` and the assignments `sets`. -/
def after (t : Tpl) (vs : List JV) (sets : List (Nat × JV)) (legacy : Bool := false) : World :=
  (sets.map fun p => Op.set legacy p.1 p.2).foldl World.step (boot t (signals vs))

theorem after_reach (t : Tpl) (vs : List JV) (sets : List (Nat × JV)) (legacy : Bool) : Reach t (signals vs) (after t vs sets legacy) :=
  ⟨_, rfl⟩

-- the same branch: the text of the changed signal is written, the component is left alone (if.update.same-branch)
#guard show' ((after ifT [.big 1, .big 1, .big 1, .big 1] [(0, .big 2), (1, .big 2)]).flushLog again) == ["begin 0", "eval 0.0", "write 2"]
-- the second test is evaluated when the first becomes falsy (if.test-order)
#guard show' ((after ifT [.big 1, .big 1, .big 1, .big 1] [(0, .big 0)]).flushLog again) ==
  ["begin 0", "eval 0.0", "eval 0.1", "write 8", "off 4 pre", "off 6 eff"]
-- the first test is evaluated again or not as the implementation likes when only the second has changed (if.test-reevaluation)
#guard show' ((after ifT [.big 0, .big 1, .big 1, .big 1] [(2, .big 0)]).flushLog again) == ["begin 0", "eval 0.0", "eval 0.1"]
#guard show' ((after ifT [.big 0, .big 1, .big 1, .big 1] [(2, .big 0)]).flushLog reuse) == ["begin 0", "eval 0.1"]
-- a new key: mount with the pre effect, teardowns of the old content, then the user effect (key.change)
#guard show' ((after (keyT false false) [.big 1, .big 1] [(0, .big 2)]).flushLog again) ==
  ["begin 0", "eval 0.0", "write 10", "init 11 C", "run 12 pre", "write 13", "off 5 pre", "off 7 eff", "run 14 eff"]
#guard show' ((after (keyT false true) [.big 1, .big 1] [(0, .big 2)]).flushLog again) ==
  ["begin 0", "eval 0.0", "write 10", "init 11 C", "run 12 pre", "write 13", "run 14 eff"]
-- the same object is assigned again: new content in legacy mode, no run in runes mode (key.legacy-object)
#guard ((after (keyT true false) [.plain 7 [] none, .big 1] [(0, .plain 7 [] none)] true).flushLog again).length == 9
#guard ((after (keyT false false) [.plain 7 [] none, .big 1] [(0, .plain 7 [] none)] false).flushLog again).length == 0
#guard show' ((after (keyT true false) [.fn 7 "f" 0, .big 1] [(0, .fn 7 "f" 0)] true).flushLog again) ==
  ["begin 0", "eval 0.0", "off 5 pre", "run 5 pre", "write 6", "off 7 eff", "run 7 eff"]
-- the server evaluates the tests up to the first truthy one, and no key (if.test-order)
#guard show' (server (signals [.big 0, .big 1, .big 1]) ifT 0).2 == ["begin 0", "eval 0.0", "eval 0.1", "write 0"]
#guard show' (server (signals [.big 1, .big 1]) (keyT false false) 0).2 == ["write 0", "init 0 C", "write 0"]

/-! ## The hypotheses can be satisfied -/

/-- The first state: branch 0 is rendered, and its test has changed from 1 to 2. -/
def W1 : World := after ifT [.big 1, .big 1, .big 1, .big 1] [(0, .big 2), (1, .big 2)]

/-- `if_same_branch` applies to `W1`: the block runs and selects the rendered branch again. -/
example : ∃ (R : Rec) (x : Br) (ts : List Test), R ∈ blks true W1.i ∧ R.s = .ifs ts ∧ .begin R.id ∈ W1.flushLog reuse ∧
    x ∈ R.slot.list ∧ x.k = branchKey (selected W1.σ ts) :=
  ⟨_, _, _, List.mem_cons_self, rfl, List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- The state in which the first test has become falsy: the second one was never evaluated. -/
def W2 : World := after ifT [.big 1, .big 1, .big 1, .big 1] [(0, .big 0)]

/-- `run_log`, `if_test_order` and `if_test_reevaluation` apply to `W2`: test 1 is reached and has no earlier evaluation. -/
example : ∃ (R : Rec) (ts : List Test), R ∈ blks true (W2.step (.flush reuse)).i ∧ R.s = .ifs ts ∧ .begin R.id ∈ W2.flushLog reuse ∧
    1 < ts.length ∧ (∀ j < 1, Falsy W2.σ ts j) ∧ lastEval W2.hist R.id 1 = none :=
  ⟨_, _, List.mem_cons_self, rfl, List.mem_cons_self, by decide, fun j hj => by
    have : j = 0 := by omega
    subst this; exact ⟨_, rfl, rfl⟩, rfl⟩

/-- `if_test_reevaluation` applies to `W1` with its other hypothesis: test 0 read signal 0, which has changed. -/
example : ∃ (R : Rec) (m : Memo), R ∈ blks true (W1.step (.flush reuse)).i ∧ .begin R.id ∈ W1.flushLog reuse ∧
    lastEval W1.hist R.id 0 = some m ∧ ∃ p ∈ m.reads, W1.σ.ver p.1 ≠ p.2 :=
  ⟨_, _, List.mem_cons_self, List.mem_cons_self, rfl, _, List.mem_cons_self, by decide⟩

/-- `key_same` applies in runes mode: the expression `!s0` gives the same key after a change of the signal. -/
example : ∃ (W : World) (σ : Store) (t : Tpl) (R : Rec) (e : Test) (m : Memo), Reach t σ W ∧ R ∈ blks true W.i ∧ R.s = .key false e ∧
    R.has 0 = true ∧ .begin R.id ∈ W.flushLog reuse ∧ lastEval W.hist R.id 0 = some m ∧ sameValueZero m.val (e.e.run W.σ).val = true :=
  ⟨after (.keyb false ⟨"k", .read 0 fun v => .ret (.bool !(toBool v))⟩ (child 1)) [.big 1, .big 1] [(0, .big 2)], _, _, _, _, _,
    after_reach _ _ _ _, List.mem_cons_self, rfl, rfl, List.mem_cons_self, rfl, rfl⟩

/-- `key_change` applies, without and with an outro of the old content. -/
example (out : Bool) : ∃ (W : World) (σ : Store) (t : Tpl) (R : Rec) (e : Test) (m : Memo), Reach t σ W ∧ R ∈ blks true W.i ∧
    R.s = .key false e ∧ R.has 0 = true ∧ .begin R.id ∈ W.flushLog reuse ∧ lastEval W.hist R.id 0 = some m ∧
    sameValueZero m.val (e.e.run W.σ).val = false ∧
    ∀ y ∈ R.slot.list, y.out = true → sameKey y.k (.val (e.e.run W.σ).val) = false :=
  ⟨after (keyT false out) [.big 1, .big 1] [(0, .big 2)], _, _, _, _, _,
    after_reach _ _ _ _, List.mem_cons_self, rfl, rfl, List.mem_cons_self, rfl, rfl, fun y hy ho => by
      cases hy with
      | head => cases ho
      | tail _ h => cases h⟩

/-- `key_change_finish` applies: after a change of the key the old content, which has an outro, is outroing. -/
example : ∃ (W : World) (σ : Store) (t : Tpl) (R : Rec) (x : Br), Reach t σ W ∧ R ∈ blks true W.i ∧ x ∈ R.slot.list ∧ x.out = true :=
  ⟨(after (keyT false true) [.big 1, .big 1] [(0, .big 2)]).step (.flush reuse), _, _, _, _,
    ⟨[.set false 0 (.big 2), .flush reuse], rfl⟩, List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- `key_legacy_object` applies when the same object is assigned again. -/
example : ∃ (W : World) (σ : Store) (t : Tpl) (R : Rec) (e : Test), Reach t σ W ∧ R ∈ blks true W.i ∧ R.s = .key true e ∧
    R.has 0 = true ∧ .begin R.id ∈ W.flushLog reuse ∧ plainObject (e.e.run W.σ).val = true :=
  ⟨after (keyT true false) [.plain 7 [] none, .big 1] [(0, .plain 7 [] none)] true, _, _, _, _,
    after_reach _ _ _ _, List.mem_cons_self, rfl, rfl, List.mem_cons_self, rfl⟩

/-- `key_legacy_other` applies when the same function is assigned again. -/
example : ∃ (W : World) (σ : Store) (t : Tpl) (R : Rec) (e : Test) (m : Memo), Reach t σ W ∧ R ∈ blks true W.i ∧ R.s = .key true e ∧
    R.has 0 = true ∧ .begin R.id ∈ W.flushLog reuse ∧ lastEval W.hist R.id 0 = some m ∧ sameValueZero m.val (e.e.run W.σ).val = true ∧
    callable m.val = true ∧ callable (e.e.run W.σ).val = true :=
  ⟨after (keyT true false) [.fn 7 "f" 0, .big 1] [(0, .fn 7 "f" 0)] true, _, _, _, _, _,
    after_reach _ _ _ _, List.mem_cons_self, rfl, rfl, List.mem_cons_self, rfl, rfl, rfl, rfl⟩

/-- The hypothesis of `block_runs_iff` holds for a block that is not inside another one. -/
example : ∃ R ∈ blks true W1.i, ∃ R1 ∈ blks false (W1.trav reuse).i, R1.id = R.id :=
  ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl⟩

/-- `{#if s0}{s1}{#key s2}<C/>{/key}{/if}` (sec-if-block-client). -/
def nestT : Tpl := .ifb [⟨"a", sig 0⟩] (fun _ => .seq (.dom none (sig 1)) (.keyb false ⟨"k", sig 2⟩ (child 3))) none

/-- `kept_nested` and `block_idle` apply: the outer block runs and keeps its branch, the key block in it does not run, and
    a signal that its content reads has changed. -/
example : ∃ (W : World) (σ : Store) (P Q : Rec) (x : Br), Reach nestT σ W ∧ P ∈ blks true W.i ∧ Q ∈ blks true W.i ∧
    x ∈ P.slot.list ∧ x.out = false ∧ .begin P.id ∈ W.flushLog reuse ∧ Node.blk Q.id Q.s ∈ parts x.c ∧
    .begin Q.id ∉ W.flushLog reuse ∧ ∃ y ∈ Q.slot.list, y.out = false :=
  ⟨after nestT [.big 1, .big 1, .big 1, .big 1] [(0, .big 2), (3, .big 2)], _, _, _, _, after_reach _ _ _ _,
    List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl, List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self, fun h => by
      have : ((after nestT [.big 1, .big 1, .big 1, .big 1] [(0, .big 2), (3, .big 2)]).flushLog reuse).any (isB 3) = true :=
        List.any_eq_true.2 ⟨_, h, rfl⟩
      exact absurd this (by decide), _, List.mem_cons_self, rfl⟩
#guard show' ((after nestT [.big 1, .big 1, .big 1, .big 1] [(0, .big 2), (3, .big 2)]).flushLog reuse) ==
  ["begin 0", "eval 0.0", "off 6 pre", "run 6 pre", "write 7", "off 8 eff", "run 8 eff"]

end SvelteRender.Pkg09ControlFlow07.Examples
