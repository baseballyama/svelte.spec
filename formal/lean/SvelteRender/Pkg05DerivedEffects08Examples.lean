/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: programs that satisfy the hypotheses of the theorems,
  executed by the kernel, and what the results are in each case.
-/
import SvelteRender.Pkg05DerivedEffects08Rounds
import SvelteRender.Pkg05DerivedEffects08Context
import SvelteRender.Pkg05DerivedEffects08Binding

namespace SvelteRender.Pkg05DerivedEffects08.Ex

/-- The first sources: every value and condition is 0. -/
def S0 : Store := ⟨fun _ => 0, fun _ => 0⟩
def v (i : Nat) : Exp := .get (.val i)
def flag (i : Nat) : Exp := .get (.flag i)

/-! ## A component with a child, a root and a `pre` effect -/

/-- `$effect` 0 in a function; `$effect.pre` 1, which creates the `$effect` 2 and reads value 0;
    `$effect.root` with the `$effect` 3. -/
def script : List Stmt :=
  [.call [.eff false 0 [.say 10 (v 0)]], .eff true 1 [.say 11 (v 0), .eff false 2 []], .root [.eff false 3 []]]
/-- A text, a child with a `$effect` and a text, and a block with a child in its first branch. -/
def body : List Tm :=
  [.text (v 0), .comp [.eff false 0 [.say 12 (v 0)]] [.text (v 1)], .ifb 0 [.comp [.eff false 0 []] [.text (v 1)]] []]

def st0 : St := (start false S0 script body).2
def st1 : St := ((Op.flush 10).run st0).2.2
/-- The tree of a state. -/
def treeOf (st : St) : Node := st.tree.getD (.root [])

theorem st0_reach : Reach S0 script body st0 := .start false
theorem st1_reach : Reach S0 script body st1 := .op (.flush 10) st0_reach

/-- `mount` runs the `pre` function in the script and no `$effect` (effect.pre.init, effect.timing.mount). -/
example : (start false S0 script body).1 =
    [.pre ⟨[], .early⟩ 1, .say ⟨[], .early⟩ 11 0, .text [] 0, .text [1] 0] := by decide +kernel
/-- The first flush: the effects of the root and of the `pre` function, the child, the top-level effect
    (effect.order.component); each sees the document. -/
example : ((Op.flush 10).run st0).1.map (·.user.filter Ev.isUser) =
    [[.user ⟨[], .early⟩ 2 [0, 0], .user ⟨[], .early⟩ 3 [0, 0], .user ⟨[1], .late⟩ 0 [0, 0],
      .user ⟨[], .late⟩ 0 [0, 0]]] := by decide +kernel

/-- `pre_init` applies: `Code` holds for the script itself. -/
example : Code ([.call [.eff false 0 [.say 10 (v 0)]]] ++ .eff true 1 [.say 11 (v 0), .eff false 2 []] ::
    [.root [.eff false 3 []]]) script := .self
/-- It also applies to a `$effect.pre` in the function of a `$effect.root` in the function of a `$effect.pre`. -/
example (a b c fn : List Stmt) : Code (a ++ .eff true 2 fn :: b)
    [.eff true 1 [.root (a ++ .eff true 2 fn :: b), .call c]] :=
  .pre (List.mem_cons_self ..) (.root (List.mem_cons_self ..) .self)
/-- `mount_runs` applies to the child and to an effect that a function creates; `mount_nested` to the effects of
    the root and of the `pre` function. -/
example : ShownN S0 [1] [.eff false 0 [.say 12 (v 0)]] [] (.comp script body) := by
  simp [ShownN, ShownL, body]
example : Runs (.eff false 0 [.say 10 (v 0)]) script := .call (List.mem_cons_self ..) (.here (List.mem_cons_self ..))
example : AtOnce [.eff false 3 []] script := .inl (.here (by simp [script]))
example : AtOnce [.say 11 (v 0), .eff false 2 []] script := .inr ⟨1, .here (by simp [script])⟩

/-- `pre_timing` applies after the first flush: value 0 becomes 5, and the traversal meets the `pre` effect 1,
    which has read value 0. -/
example : st1.tree = some (treeOf st1) ∧ st1.S.val (.val 0) ≠ 5 ∧
    ∃ fn ran mark deps kids, .eff ⟨[], .early⟩ true 1 fn ran mark deps kids ∈
      metN (writes [(.val 0, 5)] st1).S (treeOf st1) ∧ .val 0 ∈ deps.map (·.1) :=
  ⟨rfl, by decide +kernel, _, _, _, _, _, .head _, by decide +kernel⟩
/-- `update_runs` applies as well, to the `$effect` 0 of the child. -/
example : ∃ fn ran mark deps kids, .eff ⟨[1], .late⟩ false 0 fn ran mark deps kids ∈
      stayN (writes [(.val 0, 5)] st1).S (treeOf st1) ∧ .val 0 ∈ deps.map (·.1) :=
  ⟨_, _, _, _, _, .tail _ (.head _), by decide +kernel⟩
/-- The flush after the write: `pre` before the text, both before the `$effect`s, which see the new text. The
    `$effect` 2 is created again by the `pre` function. -/
example : ((Op.flush 10).run (writes [(.val 0, 5)] st1)).1.map Round.log =
    [[.stop ⟨[], .early⟩ 2, .stop ⟨[], .early⟩ 1, .pre ⟨[], .early⟩ 1,
      .say ⟨[], .early⟩ 11 5, .text [] 5, .user ⟨[], .early⟩ 2 [5, 0], .stop ⟨[1], .late⟩ 0,
      .user ⟨[1], .late⟩ 0 [5, 0], .say ⟨[1], .late⟩ 12 5, .stop ⟨[], .late⟩ 0, .user ⟨[], .late⟩ 0 [5, 0],
      .say ⟨[], .late⟩ 10 5]] := by decide +kernel

/-! ## A new branch, and its destruction -/

def st2 : St := ((Op.flush 10).run (writes [(.flag 0, 1)] st1)).2.2

/-- `created_runs` applies: the child of the branch was not in the tree and is rendered now. -/
example : [2, 0, 0] ∉ instsN (treeOf st1) ∧ [2, 0, 0] ∈ instsN (treeOf st2) := by decide +kernel
example : ShownN (writes [(.flag 0, 1)] st1).S [2, 0, 0] [.eff false 0 []] [] (.comp script body) := by
  have : sel (writes [(.flag 0, 1)] st1).S 0 = true := by decide +kernel
  simp [ShownN, ShownL, body, this, arm]
/-- Its effect runs in the flush that creates it and sees its text, the third one (effect.timing.mount). -/
example : ((Op.flush 10).run (writes [(.flag 0, 1)] st1)).1.map Round.log =
    [[.text [2, 0, 0] 0, .user ⟨[2, 0, 0], .late⟩ 0 [0, 0, 0]]] := by decide +kernel
/-- `class_destroyed` applies: the condition is 0 again, the component is not rendered, and its effect, which
    has run, is destroyed. -/
example : sel (writes [(.flag 0, 0)] st2).S 0 = false ∧
    ((Op.flush 10).run (writes [(.flag 0, 0)] st2)).1.map Round.log = [[.stop ⟨[2, 0, 0], .late⟩ 0]] := by
  decide +kernel
example : ∃ fn mark deps kids, .eff ⟨[2, 0, 0], .late⟩ false 0 fn true mark deps kids ∈ ownN (treeOf st2) :=
  ⟨_, _, _, _, .tail _ (.tail _ (.tail _ (.head _)))⟩
example : CompN [2, 0, 0] [.eff false 0 []] [] (.comp script body) := by simp [CompN, CompL, body, arm]

/-! ## A change that a `$effect` makes, and new content with a nested `$effect` -/

/-- A `$effect` writes `v1 = v0`; a `$effect.pre` and the text read value 1; a `$effect` 2 reads it, before
    the writer in the order of the round. A block has a component whose `$effect.pre` 3 creates the `$effect` 4. -/
def relay : List Stmt := [.eff true 1 [.say 9 (v 1)], .eff false 2 [.say 8 (v 1)], .eff false 0 [.say 7 (v 0), .write 1 (v 0)]]
def relayBody : List Tm := [.text (v 1), .ifb 0 [.comp [.eff true 3 [.eff false 4 []]] []] []]
def st3 : St := ((Op.flush 10).run (start false S0 relay relayBody).2).2.2

/-- `next_round`: the write of the first round reaches the `$effect.pre`, the text and the `$effect` 2 in the
    second one, in this order, and 2 sees the new text. -/
example : ((Op.flush 10).run (writes [(.val 0, 5)] st3)).1.map
      (fun r => r.log.filter fun e => !(match e with | .stop .. | .say .. => true | _ => false)) =
    [[.user ⟨[], .late⟩ 0 [0]], [.pre ⟨[], .early⟩ 1, .text [] 5, .user ⟨[], .late⟩ 2 [5]]] := by decide +kernel
/-- The hypotheses of `next_round` hold for the first round: after it the `$effect.pre` 1 and the `$effect` 2
    have a changed dependency, and no effect or block destroys them first. -/
example : let r := roundN (writes [(.val 0, 5)] st3).S (treeOf st3)
    (∃ fn ran mark deps kids, .eff ⟨[], .early⟩ true 1 fn ran mark deps kids ∈ metN r.2.1 r.2.2 ∧
      stale r.2.1 deps = true) ∧
    ∃ fn ran mark deps kids, .eff ⟨[], .late⟩ false 2 fn ran mark deps kids ∈ stayN r.2.1 r.2.2 ∧
      stale r.2.1 deps = true :=
  ⟨⟨_, _, _, _, _, .head _, by decide +kernel⟩, ⟨_, _, _, _, _, .head _, by decide +kernel⟩⟩
/-- `created_nested`: the `$effect` 4 of the new component runs in the flush that creates it. -/
example : ((Op.flush 10).run (writes [(.flag 0, 1)] st3)).1.map Round.log =
    [[.pre ⟨[1, 0, 0], .early⟩ 3, .user ⟨[1, 0, 0], .early⟩ 4 [0]]] := by decide +kernel

/-! ## What `effect.timing.update` cannot ask for -/

/-- The `$effect`s 0 (reads values 0 and 3, `v1 = v0 + v3`), 1 (reads value 2, `v3 = v2`) and 2 (reads value 1 and value 2), and a text with value 1. -/
def loop : List Stmt :=
  [.eff false 0 [.say 1 (.add (v 0) (v 3)), .write 1 (.add (v 0) (v 3))], .eff false 1 [.say 2 (v 2), .write 3 (v 2)],
     .eff false 2 [.say 3 (v 1), .say 4 (v 2)]]

/-- **A change by a user effect of the same round is not in the document** (effect.order.rounds,
    effect.order.rounds.observed-write). Value 0 and value 2 become 1. In the first round, 2 runs after 0 has
    written value 1; in the second round 0 writes it again, and 2 runs with the value 2 while the document shows
    1; 2 does not run in the third round, in which the text is written. So the changes of which
    effect.timing.update speaks are those made before the round, as in `update_dom`. -/
example : let st := ((Op.flush 10).run (start false S0 loop [.text (v 1)]).2).2.2
    ((Op.flush 10).run (writes [(.val 0, 1), (.val 2, 1)] st)).1.map
      (fun r => (r.doc, r.log.filter fun e => !(match e with | .stop .. => true | _ => false))) =
    [([0], [.user ⟨[], .late⟩ 0 [0], .say ⟨[], .late⟩ 1 1, .user ⟨[], .late⟩ 1 [0], .say ⟨[], .late⟩ 2 1,
        .user ⟨[], .late⟩ 2 [0], .say ⟨[], .late⟩ 3 1, .say ⟨[], .late⟩ 4 1]),
      ([1], [.text [] 1, .user ⟨[], .late⟩ 0 [1], .say ⟨[], .late⟩ 1 2, .user ⟨[], .late⟩ 2 [1], .say ⟨[], .late⟩ 3 2,
        .say ⟨[], .late⟩ 4 1]),
      ([2], [.text [] 2])] := by decide +kernel

/-! ## The binding -/

section
open SvelteRender.Pkg05DerivedEffects08.Bind (BSt BOp graph graph_acyclic graph_strict)
/-- `let d = $derived(v0 + 100)`, bound to an input. -/
def g : SvelteReactivity.XM.XGraph Nat Unit Unit := graph [.add (.get (.src 0)) (.lit 100)]
def b1 : BSt Nat Unit Unit := (BOp.input 7).run g 0 (Bind.mount g 0 (fun _ => 1) 0)

/-- The hypotheses about the graph hold (`graph_acyclic`, `graph_strict`), here and for every program of the
    command. -/
example : g.Acyclic ∧ ∀ a b, g.strictEq a b = true → a = b := ⟨graph_acyclic _, graph_strict _⟩
/-- `input_overrides` applies to a write of source 1, `input_reset_source` to a write of source 0. -/
example : ∀ x ∈ [((1 : Nat), (5 : Nat))], ¬ SvelteReactivity.XM.dependsOn b1.ds x.1 (.der 0) := by
  have h : b1.ds.deps 0 = [⟨.src 0, 0, .ok 1⟩] := by
    show (SvelteReactivity.XM.assignStep g (SvelteReactivity.XM.upd g 0 (SvelteReactivity.XM.upd g 0
      (SvelteReactivity.XM.DS.init fun _ => 1))) 0 7).deps 0 = _
    rw [SvelteReactivity.XM.upd_eq g 0 (SvelteReactivity.XM.DS.init fun _ => 1), SvelteReactivity.XM.upd_eq g 0]
    rfl
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  rw [SvelteReactivity.XM.dependsOn_der, h]
  simp
end

/-! ## The context of a derived -/

open Pkg15Components07 in
section
/-- A component sets "a" to 1 and has a derived that reads it; a handler reads the derived, for the first time,
    and calls `getContext` itself. -/
def app : List Pkg15Components07.Stmt := [.mount none true
  [.set 0 (.str [97]) (.num (.fin 1)), .derived 0 [.read 1 (.get (.str [97]))], .handler [.use 0, .read 2 (.get (.str [97]))]] []]

/-- The derived does not run before the event, and then it reads the context of its component; the handler
    itself has none. -/
example : (play {} 100 [.run app]).log.map (·.1) = [0] ∧
    (play {} 100 [.run app, .click 0]).log =
      [(0, .val (Pkg15Components06.Lit.num (.fin 1)).val), (1, .val (Pkg15Components06.Lit.num (.fin 1)).val),
        (2, .err "lifecycle_outside_component")] := by decide +kernel

/-- `n` steps. -/
def go (n : Nat) (s : Pkg15Components07.St) : Pkg15Components07.St := (List.range n).foldl (fun s _ => step {} s) s
theorem go_later {s t : Pkg15Components07.St} (h : Later {} s t) : ∀ (n : Nat), Later {} s (go n t)
  | 0 => h
  | n + 1 => by simp only [go, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact .step (go_later h n)

/-- The state before the statement `$derived` of the script. -/
def c0 : Pkg15Components07.St := go 5 (dispatch {} (.run app))
/-- The hypothesis of the theorems about deriveds holds: `Creates`. -/
example : (match c0.code with | .stmt (.derived 0 _) _ :: _ => true | _ => false) = true ∧
    act c0.code = some (.init 1) := by decide +kernel
theorem c0_creates : ∃ fn e, Creates {} c0 1 0 fn e :=
  ⟨_, _, .of_init ((go_later .refl 5).reach (.event _ .init rfl)) ⟨_, rfl⟩ (by decide +kernel)⟩
/-- The state in which the handler runs `use 0`: the hypotheses of `derived_first_read` hold, and no component
    context is current. -/
def c1 : Pkg15Components07.St := dispatch (go 30 (step {} c0)) (.click 0)
theorem c1_later : Later {} (step {} c0) c1 :=
  .event _ (go_later .refl 30) (List.isEmpty_iff.mp (by decide +kernel))
example : c1.x.cur = none ∧ c1.vars.lookup 0 = some c0.rs.length ∧ victims c1 c0.rs.length = [] ∧
    (c1.rs[c0.rs.length]?.map fun R => (R.alive, R.ran, R.teardowns.length)) = some (true, false, 0) ∧
    (match c1.code with | .stmt (.use 0) _ :: _ => true | _ => false) = true := by decide +kernel
end

end SvelteRender.Pkg05DerivedEffects08.Ex
