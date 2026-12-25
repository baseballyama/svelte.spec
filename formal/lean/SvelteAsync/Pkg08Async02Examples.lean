/-
  Annex D.9 (SvelteAsync), work package 08-async-02: examples. The programs satisfy the hypotheses of
  the theorems (`App.WF`, `PReach`, `Script`, `Same`, a created async derived, a changed dependency),
  and `#guard` checks run the machine on them.
-/
import SvelteAsync.Pkg08Async02Exe
import SvelteAsync.Pkg08Async02Equal

namespace SvelteAsync.Full.Pkg08Async02.Examples

open SvelteReactivity (Graph)
open SvelteAsync (Rid)

/-- No synchronous derived. -/
def g0 : Graph Int := { fn := fun _ => .pure 0, eff := fun _ => .done, nEff := 0 }

/-- `let a0 = $derived(await q(0, s0)); let a1 = $derived(await q(1, s0));` in the script, and
  `<p>{a1} {await q(2, a0)}</p>` in the template, inside no boundary (async.script.sequential,
  async.derived.independent, async.derived.equal, async.effect-pending.root). -/
def prog : App Int :=
  { g := g0, init := fun _ => 0, nA := 3,
    req := fun j => match j with
      | 0 | 1 => .read (.sig (.src 0)) .pure
      | _ => .read (.asy 0) .pure,
    gate := fun j => match j with
      | 1 => [0]
      | 2 => [0, 1]
      | _ => [],
    nB := 1, snip := fun _ => false, pb := fun _ => 0, nb := fun _ => 0, rpar := fun _ => 0,
    tmpl := [.openE "p", .tag (.read (.asy 1) .pure), .aexp 2, .closeE] }

/-- Every operand is a promise. -/
def promises : Nat → Int → Operand Int := fun _ _ => .thenable

/-- The hypothesis `App.WF` of the theorems is satisfiable. -/
theorem prog_wf : prog.WF where
  rpar_lt := fun B hB => Nat.pos_of_ne_zero hB
  rpar_unit := fun _ => rfl
  root := Nat.one_pos
  pb_unit := fun _ _ => ⟨Nat.one_pos, rfl⟩
  reads := by
    intro j
    match j with
    | 0 => exact ⟨(fun _ h => by cases h), fun _ => trivial⟩
    | 1 => exact ⟨(fun _ h => by cases h), fun _ => trivial⟩
    | j + 2 => exact ⟨fun k h => by cases h; exact ⟨by omega, .refl _⟩, fun _ => trivial⟩
  gate := by
    intro j g hg
    match j with
    | 0 => cases hg
    | 1 =>
      simp only [prog, List.mem_singleton] at hg
      exact ⟨by omega, .refl _⟩
    | 2 =>
      simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hg
      exact ⟨by omega, .refl _⟩
    | j + 3 => cases hg
  tmpl := ⟨⟨fun k h => by cases h; exact ⟨by decide, .refl _⟩, fun _ => trivial⟩, by decide, rfl, rfl, trivial⟩

/-- The steps of the script are ordered by the gates (the hypothesis of `script_sequential`). -/
theorem prog_script : Script prog [0, 1] := by
  intro pre j post h g hg
  match pre, h with
  | [], _ => cases hg
  | [_], h => cases h; simpa [prog] using hg
  | _ :: _ :: _, h => simp at h

/-- The inputs: the three first evaluations settle, in the order of their creation. -/
def mounted : List (OEvent Int) :=
  [.input (.resolve ⟨0, 0, 0⟩ 10), .input (.resolve ⟨0, 1, 3⟩ 20), .input (.resolve ⟨0, 2, 4⟩ 30)]

/-- The state after `es`. -/
def run (es : List (OEvent Int)) : PSt Int := es.foldl (fun s e => pstep prog promises s e) (pinit prog)

theorem run_reach (es : List (OEvent Int)) : PReach prog promises es (run es) := by
  suffices h : ∀ (es es0 : List (OEvent Int)) (s : PSt Int), PReach prog promises es0 s →
      PReach prog promises (es0 ++ es) (es.foldl (fun s e => pstep prog promises s e) s) from h es [] _ .init
  intro es
  induction es with
  | nil => intro es0 s h; simpa using h
  | cons e es ih =>
    intro es0 s h
    have := ih (es0 ++ [e]) _ (.step e h)
    simpa using this

/-- An update of the source that both async deriveds read. -/
def changed : List (OEvent Int) := mounted ++ [.input (.update 1 [(0, 5)])]

/-- The pending evaluations as (expression, request). -/
def pend (s : PSt Int) : List (Nat × Int) := (pendAll s).map (fun e => (e.1.expr, e.2.1))

-- each step starts once the earlier ones have settled (async.script.sequential)
#guard pend (run []) = [(0, 0)]
#guard pend (run (mounted.take 1)) = [(1, 0)]
#guard pend (run (mounted.take 2)) = [(2, 10)]
#guard dom prog (run (mounted.take 2)).st = none
-- the values are the fulfillment values (async.expr.value, async.derived.value)
#guard dom prog (run mounted).st = some [.openE "p", .val (some 20), .val (some 30), .closeE]
-- a change that affects both async deriveds evaluates both at once (async.derived.independent)
#guard pend (run changed) = [(0, 5), (1, 5)]
#guard effectPending prog (run changed) 0 = 2
-- the first one settles with the value that it had: its reader, expression 2, is not evaluated
-- again (async.derived.equal); with another value, it is
#guard pend (run (changed ++ [.input (.resolve ⟨1, 0, 0⟩ 10)])) = [(1, 5)]
#guard pend (run (changed ++ [.input (.resolve ⟨1, 0, 0⟩ 11)])) = [(1, 5), (2, 11)]

/-- `s0 = 5` while the first evaluations are pending: once a step has been created, a change
  evaluates it again without waiting for the steps before it (async.derived.independent; the root
  content does not show yet). -/
def early : List (OEvent Int) := mounted.take 2 ++ [.input (.update 1 [(0, 5)])]

#guard ((pend (run early)).filter (fun e => e.1 ≤ 1)) = [(0, 5), (1, 5)]

-- an operand that is not a thenable is the value, whatever the input says (async.expr.value)
#guard dom prog (((mounted.foldl (fun s e => pstep prog (fun j _ => if j = 1 then .value 7 else .thenable) s e)
  (pinit prog)))).st = some [.openE "p", .val (some 7), .val (some 30), .closeE]

/-- The hypothesis `Same` of `derived_equal` is satisfiable, in a reachable state in which a run of
  the async derived is pending. -/
theorem same_example : ∃ c, Same prog (run changed).st 0 2 10 c ∧ pendingRid (run changed).st ⟨1, 0, 0⟩ = true ∧
    outcome promises (run changed).st ⟨1, 0, 0⟩ 10 = 10 := by
  refine ⟨⟨⟨0, 2, 4⟩, 10, 30, [(.asy 0, 10)]⟩, ⟨by decide, by decide, rfl, by simp, by simp, ⟨⟨⟨0, 0, 0⟩, 0, 10, [(.sig (.src 0), 0)]⟩, rfl, rfl⟩, ?_, ?_⟩,
    by decide, by decide⟩
  · decide
  · decide

/-- `let a0 = $derived(await q(0, s0));` with `<p>{await q(1, a0)} {await q(2, s0)}</p>`. -/
def progB : App Int :=
  { prog with
    req := fun j => match j with
      | 1 => .read (.asy 0) .pure
      | _ => .read (.sig (.src 0)) .pure,
    gate := fun j => match j with
      | 1 | 2 => [0]
      | _ => [],
    tmpl := [.openE "p", .aexp 1, .aexp 2, .closeE] }

/-- The state of `progB` after the inputs `es`. -/
def runB (es : List (OEvent Int)) : PSt Int := es.foldl (fun s e => pstep progB promises s e) (pinit progB)

/-- The mount settles (`a0 = 7`); `s0 = 1`, and `a0` settles with `11` in that batch, which starts
  `q(1, 11)` and still waits for `q(2, 1)`; then `s0 = 2`. -/
def inBatch : List (OEvent Int) :=
  [.input (.resolve ⟨0, 0, 0⟩ 7), .input (.resolve ⟨0, 1, 3⟩ 1), .input (.resolve ⟨0, 2, 4⟩ 1),
   .input (.update 1 [(0, 1)]), .input (.resolve ⟨1, 0, 0⟩ 11), .input (.update 2 [(0, 2)])]

/-- The number of the evaluations of expression `j` with request `q` in the ledger. -/
def startsOf (s : PSt Int) (j : Nat) (q : Int) : Nat :=
  (s.led.filter (fun e => match e with
    | .start r q' _ => decide (r.expr = j ∧ q' = q)
    | _ => false)).length

/-- **The machine does not satisfy async.derived.equal in general.** In the view of the second batch,
  which includes the first one, the current value of `a0` is `11`. Its run in the second batch resolves to
  `11`, and the machine starts `q(1, 11)` a second time, although expression 1 depends only on `a0`.
  svelte 5.59.2 starts it once. -/
theorem equal_in_batch_restarts : startsOf (runB inBatch) 1 11 = 1 ∧
    pendingRid (runB inBatch).st ⟨2, 0, 0⟩ = true ∧
    startsOf (runB (inBatch ++ [.input (.resolve ⟨2, 0, 0⟩ 11)])) 1 11 = 2 := by decide

/-- `independent_update` applies: after `s0 = 5`, both async deriveds have started runs. -/
example : ∀ j < 2, ∃ b ∈ (run changed).st.bs, 1 ∈ b.ids ∧ ∃ r, ownRun b.runs j = some r ∧ r.blk = false := by
  intro j hj
  have key := independent_update prog_wf (run_reach mounted) (t := 1) (by decide) (ws := [(0, 5)]) (i := 0) (v := 5)
    (by simp [SvelteAsync.dedup])
  match j, hj with
  | 0, _ =>
    obtain ⟨b, hb, h1, r, h2, h3, _⟩ := key 0 (by decide) ⟨⟨_, rfl⟩, fun _ => trivial⟩ (by decide)
      ⟨⟨0, 0, 0⟩, 0, 10, [(.sig (.src 0), 0)]⟩ 0 rfl (by simp) (by decide)
    exact ⟨b, hb, h1, r, h2, h3⟩
  | 1, _ =>
    obtain ⟨b, hb, h1, r, h2, h3, _⟩ := key 1 (by decide) ⟨⟨_, rfl⟩, fun _ => trivial⟩ (by decide)
      ⟨⟨0, 1, 3⟩, 0, 20, [(.sig (.src 0), 0)]⟩ 0 rfl (by simp) (by decide)
    exact ⟨b, hb, h1, r, h2, h3⟩

/-- `derived_equal` applies: the settlement starts no evaluation of the reader. -/
example : Quiet 2 (run changed).led (pstep prog promises (run changed) (.input (.resolve ⟨1, 0, 0⟩ 10))).led := by
  obtain ⟨c, h1, _, h3⟩ := same_example
  exact (derived_equal prog_wf (run_reach changed) h1 (fun _ => h3)).1

/-- The hypothesis of `derived_independent`: both async deriveds have been created. -/
example : ∀ j < 2, ∃ r q, LEv.start r q false ∈ (run changed).led ∧ r.expr = j := by
  intro j hj
  match j, hj with
  | 0, _ => exact ⟨⟨0, 0, 0⟩, 0, by decide, rfl⟩
  | 1, _ => exact ⟨⟨0, 1, 3⟩, 0, by decide, rfl⟩

/-- The hypotheses of `expr_update_source`: the shown value of expression 0 read another value of
  the source that the update writes. -/
example : ∃ (c : Shown Int) (x : Int), (pstep prog promises (run mounted) (.input (.update 1 [(0, 5)]))).st.shown 0 = some c ∧
    (Key.sig (.src 0), x) ∈ c.deps ∧ x ≠ 5 ∧ (run mounted).st.clock ≤ 1 :=
  ⟨⟨⟨0, 0, 0⟩, 0, 10, [(.sig (.src 0), 0)]⟩, 0, rfl, by simp, by decide, by decide⟩

/-! ## The nearest boundary -/

-- a boundary is the nearest one with or without a `pending` snippet (async.effect-pending.count), and
-- outside every boundary it is the root boundary (async.effect-pending.root)
#guard nearest (openAt [] ([.openE "p", .closeE, .openB 1, .openE "div", .openB 2, .closeB] : List (Tok Int))) = 1
#guard nearest (openAt [] ([.openE "p", .closeE, .openB 1, .openE "div", .openB 2, .openE "b"] : List (Tok Int))) = 2
#guard nearest (openAt [] ([.openB 1, .closeB, .openE "p"] : List (Tok Int))) = 0
#guard outside ([.openB 1, .closeB, .openE "p"] : List (Tok Int))
#guard !outside ([.openB 1, .openE "p"] : List (Tok Int))

/-- `$effect.pending()` before the paragraph, outside every boundary, counts the pending evaluations
  of the root content (`effect_pending_root`). -/
example : readPending prog (run changed) [.openE "p"] = 2 := by decide

end SvelteAsync.Full.Pkg08Async02.Examples
