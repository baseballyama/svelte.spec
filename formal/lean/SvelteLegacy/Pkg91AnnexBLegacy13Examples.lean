/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): concrete programs that satisfy the hypotheses of
  the theorems of `Pkg91AnnexBLegacy13Reqs`, `Pkg91AnnexBLegacy13Immutable` and
  `Pkg91AnnexBLegacy13DynProofs`. Each example applies the theorem, so none of them is vacuous.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Immutable
import SvelteLegacy.Pkg91AnnexBLegacy13DynProofs

namespace SvelteLegacy.Pkg91AnnexBLegacy13.Examples

open Pkg91AnnexBLegacy07 (Val)

/-- `<script>let x = 1; let plain = 1; let o = objects[0]; beforeUpdate(..); afterUpdate(..);
    </script>{x}{$s}<Child p={o} /><ImmutableChild p={o} />`, with the functions `x = x + 1`,
    `plain = 2`, `o.k = 5` and `o = objects[1]`. -/
def parent : Comp :=
  { immutable := false, props := [],
    script := [.letD "x" (.expr (.lit (.num 1))), .letD "plain" (.expr (.lit (.num 1))),
      .letD "o" (.expr (.lit (.obj 0))), .before ⟨["x", "plain"], []⟩, .after ⟨["x"], []⟩],
    stmts := [], texts := [.expr (.var "x"), .sub "s"],
    handlers := [[.set "x" (.add (.var "x") (.lit (.num 1)))], [.set "plain" (.lit (.num 2))],
      [.mut "o" "k" (.lit (.num 5))], [.set "o" (.lit (.obj 1))]] }

/-- `<script>export let p; beforeUpdate(..); afterUpdate(..);</script>{p.k}`. -/
def child (immutable : Bool) : Comp :=
  { immutable, props := ["p"], script := [.before ⟨["p"], []⟩, .after ⟨[], []⟩], stmts := [],
    texts := [.expr (.mem "p" "k")], handlers := [] }

def prog : Prog :=
  { insts := [⟨parent, []⟩, ⟨child false, [("p", .var "o")]⟩, ⟨child true, [("p", .var "o")]⟩],
    tree := .node 0 (.node 1 .nil (.node 2 .nil .nil)) .nil,
    objs := [⟨false, [("k", .num 1)]⟩, ⟨false, [("k", .num 2)]⟩], stores := [("s", .num 1)] }

/-- The state after `mount` and its flush. -/
def st1 : St := prog.flush 5 prog.mounted

theorem st1_reach : prog.Reach st1 := flush_reach mounted_reach 5
theorem st1_settled : Settled prog st1 := by decide +kernel
theorem prog_distinct : prog.Distinct := by unfold Prog.Distinct; decide
theorem prog_wf : prog.Wf :=
  ⟨prog_distinct, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem prog_silent : Silent prog fun _ _ => False := by
  intro i
  match i with
  | 0 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> decide +kernel
  | 1 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> decide +kernel
  | 2 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> decide +kernel
  | n + 3 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> intro cb h <;> cases h

/-- legacy.lifecycle.triggers: legacy state of the component. -/
example : Calls prog 0 .before st1 (prog.flush 5 (prog.event (.call 0 0) st1)) :=
  triggers_state st1_reach (by decide) (by decide) (x := "x") (Or.inl (by decide +kernel)) (by decide +kernel) 4

example : Calls prog 0 .after st1 (prog.flush 5 (prog.event (.call 0 0) st1)) :=
  triggers_state_value st1_reach (by decide) (by decide) (x := "x") (Or.inl (by decide +kernel)) (by decide +kernel) 4

/-- legacy.lifecycle.triggers: a variable that is not legacy state. -/
example : logOf (prog.event (.call 0 1) st1).env = logOf st1.env :=
  (triggers_not st1_reach st1_settled (ev := .call 0 1) (by
    intro s hs
    simp only [evStmts, prog, Prog.comp, parent, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
      Option.getD_some, List.mem_singleton] at hs
    subst hs
    exact ⟨"plain", _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩) 5).2.1

/-- legacy.lifecycle.triggers, legacy.lifecycle.immutable-props: another value of a prop. -/
example : Calls prog 1 .before st1 (prog.flush 5 (prog.event (.call 0 3) st1)) :=
  triggers_prop_value prog_wf st1_reach (q := 0) (by decide) rfl (by decide) (a := ("p", .var "o")) (by decide) rfl
    (by decide +kernel) 4

/-- legacy.lifecycle.immutable-props: a mutation and a child that is not immutable. -/
example : Calls prog 1 .after st1 (prog.flush 5 (prog.event (.call 0 2) st1)) :=
  mutation_runs st1_reach (q := 0) (by decide) rfl rfl (by decide) (a := ("p", .var "o")) (by decide) rfl (o := "o")
    (by decide) (Or.inl (by decide +kernel)) (A := []) (B := []) rfl (r := 0) (by decide +kernel) 4

/-- legacy.lifecycle.immutable-props: a mutation and an immutable child. -/
example (k : Which) : NoCalls 2 k st1 (prog.flush 5 (prog.event (.call 0 2) st1)) :=
  immutable_mutation prog_wf prog_silent (fun _ _ h => h) st1_reach st1_settled (q := 0) (by decide) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (ss := [.mut "o" "k" (.lit (.num 5))]) rfl
    (by intro s hs; exact ⟨_, _, _, List.mem_singleton.mp hs⟩) k 5

/-- legacy.lifecycle.immutable-props: a different object and an immutable child. -/
example : Calls prog 2 .before st1 (prog.flush 5 (prog.event (.call 0 3) st1)) :=
  immutable_new prog_wf st1_reach st1_settled (by decide +kernel) (q := 0) (by decide) rfl (by decide +kernel)
    (by decide) (a := ("p", .var "o")) (by decide) (by decide +kernel)

/-- `s.set(2)`. -/
def setS : Ev := .ext [.setStore "s" (.lit (.num 2))]

/-- legacy.lifecycle.store: `afterUpdate`. -/
example : Calls prog 0 .after st1 (prog.flush 5 (prog.event setS st1)) :=
  store_after st1_reach (by decide) (by decide) (t := "s") (by decide) (by decide +kernel) 4

theorem before_at : At prog 1 0 Which.before.role := ⟨_, rfl, rfl, rfl⟩

/-- Whether the subscription `$s` existed at the last run of the `beforeUpdate` callbacks. -/
def existed (st : St) : Option Bool := (st.last 1).map fun env => (env (.sub 0 "s")).isSome

theorem existed_some {st : St} {b : Bool} (h : existed st = some b) :
    ∃ env, st.last 1 = some env ∧ (env (.sub 0 "s")).isSome = b := by
  unfold existed at h
  cases hl : st.last 1 with
  | none => rw [hl] at h; cases h
  | some env => rw [hl] at h; exact ⟨env, rfl, by simpa using h⟩

/-- legacy.lifecycle.store: `beforeUpdate`, for a subscription that only the template makes. -/
example : NoCalls 0 .before st1 (prog.flush 5 (prog.event setS st1)) := by
  obtain ⟨env, h1, h2⟩ := existed_some (st := st1) (b := false) (by decide +kernel)
  exact store_before_not prog_silent (fun _ _ h => h) prog_distinct st1_reach st1_settled before_at (t := "s") rfl
    h1 h2 5

/-- The state after `x = x + 1` and its flush. -/
def st2 : St := prog.flush 5 (prog.event (.call 0 0) st1)

/-- legacy.lifecycle.store: and after the callbacks have run again. -/
example : Calls prog 0 .before st2 (prog.flush 5 (prog.event setS st2)) := by
  obtain ⟨env, h1, h2⟩ := existed_some (st := st2) (b := true) (by decide +kernel)
  exact store_before_runs (flush_reach (event_reach st1_reach _) 5) (by decide +kernel) before_at (t := "s")
    (by decide) (q := 3) rfl (by decide +kernel) h1 h2 4

/-! ## Writes made by callbacks -/

/-- `<script>let n = 1; beforeUpdate(() => { b }); afterUpdate(() => { a });</script>{n}`, with the function
    `n = 0`. -/
def writerComp (b a : List Stmt) : Comp :=
  { immutable := false, props := [],
    script := [.letD "n" (.expr (.lit (.num 1))), .before ⟨["n"], b⟩, .after ⟨["n"], a⟩],
    stmts := [], texts := [.expr (.var "n")], handlers := [[.set "n" (.lit (.num 0))]] }

/-- The program with this component only. -/
def writer (b a : List Stmt) : Prog :=
  { insts := [⟨writerComp b a, []⟩], tree := .node 0 .nil .nil, objs := [], stores := [] }

/-- `n = n + 1`, which never settles by itself. -/
def inc : Stmt := .set "n" (.add (.var "n") (.lit (.num 1)))

theorem writer_silent (b a : List Stmt) (k : Which) (h : (k = .before ∧ a = []) ∨ (k = .after ∧ b = [])) :
    Silent (writer b a) fun j k' => j = 0 ∧ k' = k.kind := by
  intro i
  match i with
  | 0 =>
    refine ⟨rfl, fun h1 => ?_, fun _ => (by intro cb h; cases h), fun h1 => ?_⟩ <;> intro cb hc <;>
      simp only [writer, writerComp, Prog.comp, List.getElem?_cons_zero, Option.map_some, Option.getD_some, regs, List.foldl_cons,
        List.foldl_nil, register, List.nil_append, List.mem_singleton] at hc <;> subst hc
    · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact absurd ⟨rfl, rfl⟩ h1
      · rfl
    · rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd ⟨rfl, rfl⟩ h1
  | n + 1 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> intro cb h <;> cases h

/-- legacy.lifecycle.self-write: `beforeUpdate(() => { n = n + 1 })` runs at most once per flush. -/
example : ∃ T, tagsOf ((writer [inc] []).flush 5 (writer [inc] []).mounted).env =
    tagsOf (writer [inc] []).mounted.env ++ T ∧ ∀ n, T.count (0, .before, n) ≤ 1 :=
  self_write_once (k := .before) (writer_silent _ _ _ (Or.inl ⟨rfl, rfl⟩)) (by unfold Prog.Distinct; decide)
    mounted_reach (i := 0) (by decide) 5

/-- legacy.lifecycle.self-write: `afterUpdate(() => { n = n + 1 })` makes `beforeUpdate` and the template run
    once more in the flush after `mount`. -/
example : ∃ x s y, Path (sysOf (writer [] [inc])) (writer [] [inc]).mounted (x ++ (s, 3) :: y)
      ((writer [] [inc]).flush 5 (writer [] [inc]).mounted) ∧ 1 ∈ y.map Prod.snd ∧ 2 ∈ y.map Prod.snd := by
  obtain ⟨l, hp⟩ := flush_path (M := sysOf (writer [] [inc])) 5 (writer [] [inc]).mounted
  obtain ⟨x, s, j, y, rfl, hj, ho, hc⟩ := hp.changer (s := .var 0 "n") (by decide +kernel)
  have hj3 : j = 3 := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨l0, hl0⟩ := sys_label hj
    obtain ⟨w, hw, hw2⟩ := changed_mem hc
    rw [sys_body hl0] at hw
    have ha3 : At (writer [] [inc]) 3 0 .after := ⟨_, rfl, rfl, rfl⟩
    have hsc : l0.role ≠ .script := by intro hr; rw [sys_once hl0, hr] at ho; cases ho
    have hder := path_effect mounted_reach hp (s := s) (j := j) (by simp) hl0
    have := silent_target (writer_silent [] [inc] .after (Or.inr ⟨rfl, rfl⟩)) hsc hder.1 (fun k hk ⟨h1, h2⟩ => by
      subst h2
      refine hne (At.unique (by unfold Prog.Distinct; decide) ⟨l0, hl0, h1, ?_⟩ ha3)
      cases hr : l0.role <;> rw [hr] at hk <;> simp_all [Role.kind?, Which.kind]) hw
    rw [hw2] at this; cases this
  subst hj3
  have h := self_write_after (p := writer [] [inc]) mounted_reach (f := 5) (by decide +kernel) hp (i := 0)
    ⟨_, rfl, rfl, rfl⟩ rfl (v := "n") (Or.inl (by decide +kernel)) hc
  exact ⟨x, s, y, hp, h.1 1 ⟨_, rfl, rfl, rfl⟩, h.2 2 (.expr (.var "n")) ⟨_, rfl, rfl, rfl⟩ (by decide) (by decide)⟩

/-- legacy.lifecycle.self-write: the template shows the written value. -/
example : ∃ vs, domOf ((writer [] [inc]).flush 5 (writer [] [inc]).mounted).env 0 = some vs ∧
    vs[0]? = some (evalT (writer [] [inc]) 0 ((writer [] [inc]).flush 5 (writer [] [inc]).mounted).env
      (.expr (.var "n"))) :=
  template_current ⟨by unfold Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (flush_reach mounted_reach 5) (by decide +kernel) (by decide) rfl rfl

/-- Its value is the one that the callback wrote. -/
example : domOf ((writer [] [inc]).flush 5 (writer [] [inc]).mounted).env 0 = some [.num 2] := by decide +kernel

/-! ### A callback that writes state on which the props of its own component depend -/

/-- `<script>export let p; beforeUpdate(() => p); afterUpdate(() => { p; put(0, 'k', p + 1) });</script>{p}`. -/
def selfComp (immutable : Bool) : Comp :=
  { immutable, props := ["p"],
    script := [.before ⟨["p"], []⟩, .after ⟨["p"], [.setField 0 "k" (.add (.var "p") (.lit (.num 1)))]⟩],
    stmts := [], texts := [.expr (.var "p")], handlers := [] }

/-- `<script>import { o0 as a } from './data.svelte.js';</script><Child p={a.k} />`, with a state proxy `o0`. -/
def selfProg (immutable : Bool) : Prog :=
  { insts := [⟨{ immutable := false, props := [], script := [.imp "a" 0], stmts := [], texts := [], handlers := [] }, []⟩,
      ⟨selfComp immutable, [("p", .mem "a" "k")]⟩],
    tree := .node 0 (.node 1 .nil .nil) .nil, objs := [⟨true, [("k", .num 1)]⟩], stores := [] }

theorem selfProg_silent (b : Bool) : Silent (selfProg b) fun j k' => j = 1 ∧ k' = Which.after.kind := by
  intro i
  match i with
  | 0 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> intro cb h <;> cases h
  | 1 =>
    refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun h => absurd ⟨rfl, rfl⟩ h⟩
    · intro cb hc
      simp only [selfProg, selfComp, Prog.comp, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
        Option.getD_some, regs, List.foldl_cons, List.foldl_nil, register, List.nil_append, List.mem_singleton] at hc
      subst hc; rfl
    · intro cb h; cases h
  | n + 2 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> intro cb h <;> cases h

/-- legacy.lifecycle.self-write: the write of the callback changes the prop that the callback reads, and the
    list does not run again, in an immutable component and in another one. -/
example (b : Bool) : ∃ T, tagsOf ((selfProg b).flush 5 (selfProg b).mounted).env =
    tagsOf (selfProg b).mounted.env ++ T ∧ ∀ n, T.count (1, .after, n) ≤ 1 :=
  self_write_once (k := .after) (selfProg_silent b) (by unfold Prog.Distinct; cases b <;> decide) mounted_reach (i := 1)
    (by cases b <;> decide) 5

/-- The flush ends with the prop that the callback caused, and the `beforeUpdate` callback ran once more. -/
example (b : Bool) : domOf ((selfProg b).flush 5 (selfProg b).mounted).env 1 = some [.num 2] ∧
    tagsOf ((selfProg b).flush 5 (selfProg b).mounted).env =
      [(0, .script, 0), (1, .script, 0), (1, .before, 0), (1, .after, 0), (1, .before, 0)] := by
  cases b <;> decide +kernel

/-- legacy.lifecycle.self-write: at most once more. -/
example : ∃ T, tagsOf ((selfProg true).flush 5 (selfProg true).mounted).env =
    tagsOf (selfProg true).mounted.env ++ T ∧ ∀ n, T.count (1, .before, n) ≤ 2 :=
  self_write_before_twice (selfProg_silent true) (by unfold Prog.Distinct; decide) mounted_reach
    (at_which (p := selfProg true) (i := 1) (k := .before) (by decide) (by decide)).choose_spec 5

/-! ### An object that the parent itself got as a prop -/

/-- `<Mid m={o} />` with `<script>export let m; function h() { m.k = 7 }</script><Child p={m} />` and an immutable
    child. -/
def chain : Prog :=
  { insts := [⟨{ parent with handlers := [[.set "o" (.lit (.obj 1))]] }, []⟩,
      ⟨{ immutable := false, props := ["m"], script := [], stmts := [], texts := [],
         handlers := [[.mut "m" "k" (.lit (.num 7))]] }, [("m", .var "o")]⟩,
      ⟨child true, [("p", .var "m")]⟩],
    tree := .node 0 (.node 1 (.node 2 .nil .nil) .nil) .nil,
    objs := prog.objs, stores := prog.stores }

theorem chain_silent : Silent chain fun _ _ => False := by
  intro i
  match i with
  | 0 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> decide +kernel
  | 1 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> decide +kernel
  | 2 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> decide +kernel
  | n + 3 => refine ⟨rfl, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> intro cb h <;> cases h

theorem chain_wf : chain.Wf :=
  ⟨by unfold Prog.Distinct; decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- legacy.lifecycle.immutable-props: the parent mutates an object that it got as a prop. -/
example (k : Which) : NoCalls 2 k (chain.flush 5 chain.mounted)
    (chain.flush 5 (chain.event (.call 1 0) (chain.flush 5 chain.mounted))) :=
  immutable_same chain_wf chain_silent (fun _ _ h => h) (flush_reach mounted_reach 5) (by decide +kernel) (q := 1)
    (by decide) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun t h => by
      have : ∀ s ∈ changed (chain.flush 5 chain.mounted).env (evW chain (.call 1 0) (chain.flush 5 chain.mounted).env),
          (match s with | .sub _ _ => false | _ => true) = true := by decide +kernel
      have := this _ h; cases this)
    (by decide +kernel) k 5

/-- legacy.lifecycle.triggers: the prop of the grandchild has the value of its attribute. -/
example : ∃ n, (chain.flush 5 chain.mounted).env (.prop 2 "p") =
    some (.val (evalE chain 1 (chain.flush 5 chain.mounted).env (.var "m")) n) :=
  prop_current chain_wf (flush_reach mounted_reach 5) (q := 1) (by decide) (by decide +kernel) (k := 0) rfl
    (by decide +kernel) (by decide +kernel)

/-! ## Dynamic components -/

namespace Dyn

open Pkg91AnnexBLegacy13.Dyn

/-- `<script>let c = A; let d = A;</script><c p={1} /><svelte:component this={d} p={1} />{#if false}<svelte:self />{/if}`,
    with `A` `{p}`. -/
def mods : Mods :=
  [{ runes := false, vars := [("c", .lit (.comp 1)), ("d", .lit (.comp 1))],
     tpl := .comp (.name "c") [.named "p" (.lit (.num 1))] (.comp (.dyn (.var "d")) [.named "p" (.lit (.num 1))]
       (.ifb (.lit (.bool false)) (.comp .self [] .nil) .nil)) },
   { runes := false, vars := [], tpl := .text (.var "p") .nil },
   { runes := false, vars := [], tpl := .text (.lit (.num 9)) .nil }]

/-- The program mounts, and it runs on after `c = B` and `d = null`: `static_first` applies. -/
example : ∃ r r', mount mods 5 = some r ∧ steps mods 5 r [⟨0, "c", .comp 2⟩, ⟨0, "d", .null⟩] = some r' ∧
    ∃ k n p vs b w p' vs' b' w', lookOf r.1.vars r.1.props "c" = .comp k ∧
      r.1.body = .inst (.comp k) n k p vs b w ∧ r'.1.body = .inst (.comp k) n k p' vs' b' w' := by
  have h : ((mount mods 5).bind fun r => steps mods 5 r [⟨0, "c", .comp 2⟩, ⟨0, "d", .null⟩]).isSome = true := by
    decide +kernel
  obtain ⟨r', h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨r, r', h1, h2, static_first rfl rfl h1 h2⟩

end Dyn

end SvelteLegacy.Pkg91AnnexBLegacy13.Examples
