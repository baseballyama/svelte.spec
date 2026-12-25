/-
  Annex D.6 (SvelteRender), area bindings and events: when the `update` function of an action runs in
  a flush (use.update.after-blocks, lib.attachments.from-action.update-after-blocks). The re-run of an
  action update effect (sec-applyaction, sec-fromaction) is step 8 of ProcessBatch
  (sec-processbatch): after the DOM changes that the blocks made in the traversal, the commit actions
  of the batch and the DOM changes that blocks deferred, and before the user effects.

  The state `σ`, the DOM `D`, the DOM changes of the blocks and the values of the parameter expressions
  are parameters. A flush is a sequence of batches: the writes of the user effects of one batch start
  the next one. `travRun` runs the updates in the traversal instead, as Svelte 5.59.2 does
  (sec-annex-f-action-update-order).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-bindings-events.
-/

namespace SvelteRender
namespace ActionOrder

variable {σ D V : Type}

/-- An effect of a component, in tree order: a block, whose run changes the DOM for the state
    either in the traversal (`now`) or in step 8 (`later`: commit actions, moved items,
    sec-control-flow); an action update effect with the value of its parameter expression and
    whether the state makes it dirty; a user effect, which may write the state (and sees the DOM). -/
inductive Node (σ D V : Type) where
  | block (now later : σ → D → D)
  | action (param : σ → V) (dirty : σ → Bool)
  | user (run : σ → D → σ)

/-- What an `update` call observes: the value it is called with and the DOM
    (use.update.after-blocks). -/
structure Call (D V : Type) where
  value : V
  dom : D

/-- The DOM after all changes of the blocks for the state `s`: those of the traversal in tree order,
    then those of step 8 (sec-processbatch). -/
def blocksDom (s : σ) (ns : List (Node σ D V)) (d : D) : D :=
  let d1 := ns.foldl (fun d n => match n with | .block f _ => f s d | _ => d) d
  ns.foldl (fun d n => match n with | .block _ g => g s d | _ => d) d1

/-- The `update` calls of one batch, in tree order, for the DOM `d` (sec-processbatch step 8). -/
def updates (s : σ) (ns : List (Node σ D V)) (d : D) : List (Call D V) :=
  ns.filterMap (fun n => match n with
    | .action p dirty => if dirty s then some ⟨p s, d⟩ else none
    | _ => none)

/-- The state after the user effects of one batch (sec-processbatch step 9). -/
def userWrites (s : σ) (ns : List (Node σ D V)) (d : D) : σ :=
  ns.foldl (fun s' n => match n with | .user r => r s' d | _ => s') s

/-- A flush of `n` batches (sec-flushbatch, sec-processbatch steps 5, 8 and 9): the calls of
    `update`, each with the state of its batch. -/
def run (ns : List (Node σ D V)) : Nat → σ → D → List (σ × Call D V)
  | 0, _, _ => []
  | n + 1, s, d =>
    let d' := blocksDom s ns d
    (updates s ns d').map (fun c => (s, c)) ++ run ns n (userWrites s ns d') d'

/-- The order of Svelte 5.59.2: an action update effect runs in the traversal, after the DOM changes
    `now` of the blocks before it and before the other DOM changes
    (sec-annex-f-action-update-order). -/
def travUpdates (s : σ) : List (Node σ D V) → D → List (Call D V)
  | [], _ => []
  | .block f _ :: ns, d => travUpdates s ns (f s d)
  | .action p dirty :: ns, d => (if dirty s then [⟨p s, d⟩] else []) ++ travUpdates s ns d
  | .user _ :: ns, d => travUpdates s ns d

/-- `run` with the order of Svelte 5.59.2 (sec-annex-f-action-update-order). -/
def travRun (ns : List (Node σ D V)) : Nat → σ → D → List (σ × Call D V)
  | 0, _, _ => []
  | n + 1, s, d =>
    let d' := blocksDom s ns d
    (travUpdates s ns d).map (fun c => (s, c)) ++ travRun ns n (userWrites s ns d') d'

/-- The blocks render the DOM `view s` for the state `s`, whatever they rendered before
    (sec-control-flow). -/
def Renders (ns : List (Node σ D V)) (view : σ → D) : Prop := ∀ s d, blocksDom s ns d = view s

/-- **`update` sees the DOM of the value it is called with** (use.update.after-blocks,
    lib.attachments.from-action.update-after-blocks): in every batch of a flush, also in those that
    the writes of user effects start, every call of `update` is made for one state `s`, with the
    value of the parameter expression for `s` and with the DOM that the blocks render for `s`. -/
theorem update_sees_blocks (ns : List (Node σ D V)) (view : σ → D) (hv : Renders ns view) :
    ∀ (n : Nat) (s : σ) (d : D), ∀ x ∈ run ns n s d,
      x.2.dom = view x.1 ∧ ∃ p dirty, Node.action p dirty ∈ ns ∧ x.2.value = p x.1 := by
  intro n
  induction n with
  | zero => intro s d x hx; cases hx
  | succ n ih =>
    intro s d x hx
    simp only [run] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨m, hm, hmc⟩ := List.mem_filterMap.1 hc
      cases m with
      | block _ _ => cases hmc
      | user _ => cases hmc
      | action p dirty =>
        simp only at hmc
        split at hmc
        · cases hmc; exact ⟨hv s d, p, dirty, hm, rfl⟩
        · cases hmc
    · exact ih _ _ x hx

/-- **A dirty action is updated in its batch** (use.update.deep, use.update.after-blocks): the calls
    of one batch are those of the action update effects that the state makes dirty, in tree order. -/
theorem batch_updates (ns : List (Node σ D V)) (n : Nat) (s : σ) (d : D) :
    ∃ rest, run ns (n + 1) s d = (updates s ns (blocksDom s ns d)).map (fun c => (s, c)) ++ rest :=
  ⟨_, rfl⟩

/-- An element with an action whose parameter is the collection of the each block in it: the block
    moves the rows in step 8; an effect sorts the collection (sec-annex-f-action-update-order). -/
def sorted : List (Node (List Nat) (List Nat) (List Nat)) :=
  [.block (fun _ d => d) (fun s _ => s), .action id (fun s => s = [1, 2, 3]),
    .user (fun s _ => if s = [3, 1, 2] then [1, 2, 3] else s)]

/-- **The two orders differ** (use.update.after-blocks, sec-annex-f-action-update-order): when an
    effect reorders the collection of an each block, `update` is called once, with the new
    collection and the rows in the new order; in the traversal it would see the rows in the old
    order. -/
theorem order_matters :
    (run sorted 2 [3, 1, 2] [3, 1, 2]).map (fun x => (x.2.value, x.2.dom)) =
        [([1, 2, 3], [1, 2, 3])] ∧
      ((travRun sorted 2 [3, 1, 2] [3, 1, 2]).map (fun x => (x.2.value, x.2.dom))) =
        [([1, 2, 3], [3, 1, 2])] := by
  decide

end ActionOrder
end SvelteRender
