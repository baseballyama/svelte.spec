/-
  Annex D.6 (SvelteRender), work package 13-transitions-04: the hypotheses of the theorems of
  `Pkg13Transitions04Reqs.lean` and `Pkg13Transitions04Blocks.lean` hold for runs of

      <svelte:boundary onerror={…}>
        {#if v0}<p bind:this={b0} transition:f={v1} onintrostart={h1} {@attach …}></p>{/if}
      </svelte:boundary>
      {v1}

  where `f` reads `b0`, calls `$effect.tracking()`, and throws while `v2` is truthy, and the attachment
  adds a listener for `outroend`. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions04Blocks

namespace SvelteRender.Pkg13Transitions04

namespace Ex

/-- The element of the example. -/
def p : El where
  id := 1
  bind := some 0
  dirs := [{ isIn := true, isOut := true, params := some { code := [.read (.src 1)] },
             fn := { code := [.bread 0, .track], thr := .ifv 2 } }]
  attrs := [("onintrostart", { id := 1, code := [.read (.src 1), .track] })]
  natives := [("outroend", false, { id := 2 })]

/-- The block and the text of the example. -/
def frag (rest : Tmpl) : Tmpl := .blk .iff 0 (.el p .nil .nil) rest

def withBoundary : Ctx := { prog := .bnd true (frag .nil) (.txt [.read (.src 1)] .nil) }
def withoutBoundary : Ctx := { prog := frag .nil }

/-- The state after some flushes. -/
def after (C : Ctx) (ws : List (List (Nat × Val))) : St :=
  ws.foldl (fun S w => step C S (.flush w)) (mount C [])

theorem after_reach (C : Ctx) (ws : List (List (Nat × Val))) : Reach C (after C ws) := by
  have : ∀ (ws : List (List (Nat × Val))) S, Reach C S → Reach C (ws.foldl (fun S w => step C S (.flush w)) S) := by
    intro ws
    induction ws with
    | nil => exact fun _ h => h
    | cons w ws ih => exact fun _ h => ih _ (h.step _)
  exact this ws _ (.mount [])

/-- The place of an event in the history. -/
theorem split_of {S : St} {f : Ev → Bool} (h : S.hist.any f = true) :
    ∃ h1 e h2, S.hist = h1 ++ e :: h2 ∧ f e = true := by
  obtain ⟨e, he, k⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2, e'⟩ := List.append_of_mem he
  exact ⟨h1, e, h2, e', k⟩

def isCall : Ev → Bool | .call _ _ _ (some _) true => true | _ => false
def isRead : Ev → Bool | .code (.trans _ 0 2) _ _ _ (.bread 0 (some 0)) => true | _ => false
def isTrack : Ev → Bool | .code (.trans _ _ _) _ _ _ (.track _) => true | _ => false
def isIntroRaise : Ev → Bool | .raise (.target _) [(0, true)] => true | _ => false
def isOutroRaise : Ev → Bool | .raise (.block _) _ => true | _ => false
def isFail : Ev → Bool | .fail 0 => true | _ => false
def isUncaught : Ev → Bool | .uncaught => true | _ => false
def isDisp : Ev → Bool | .disp r _ _ _ _ [_] => r.type == "introstart" | _ => false
def isEnd : Ev → Bool | .disp r _ _ _ _ [_] => r.type == "outroend" | _ => false
def isHandler : Ev → Bool | .code (.handler 1 2) _ _ _ (.track _) => true | _ => false
def isAdded : Ev → Bool | .added 2 (.native "outroend" false _) => true | _ => false
def isRun (e : Nat) : Ev → Bool | .run k => k == e | _ => false

/-- The intro: `bind_this_first`, `bind_this_read` (with one element), `directive_untracked`,
    `transition_events`, `handlers_untracked` and `event_attributes` speak about it. -/
def shown : St := after withBoundary [[(0, [1])]]

example : Reach withBoundary shown := after_reach _ _
example : shown.hist.any isCall = true := by decide +kernel
example : shown.hist.any isRead = true := by decide +kernel
example : shown.hist.any isTrack = true := by decide +kernel
example : shown.hist.any isDisp = true := by decide +kernel
example : shown.hist.any isHandler = true := by decide +kernel
example : shown.halted = false := by decide +kernel
example : (shown.els[0]?.map (·.d.bind)) = some (some 0) := by decide +kernel
/-- Only the element 0 is assigned to the variable 0. -/
example : ∀ j, .bound 0 j ∈ shown.hist → j = 0 := by
  have h : shown.hist.all (fun | .bound 0 j => j == 0 | _ => true) = true := by decide +kernel
  intro j hj
  simpa using List.all_eq_true.mp h _ hj
example : shown.deps ≠ [] := by decide +kernel
example : ∃ x : Run, shown.runs[0]? = some x := by
  have h : shown.runs[0]?.isSome = true := by decide +kernel
  exact Option.isSome_iff_exists.mp h

/-- A write of `v1`: the text runs again (`flush_runs`), and nothing else does, although the parameters
    expression has read `v1`. -/
example : ((step withBoundary shown (.flush [(1, [5])])).hist.drop shown.hist.length).filterMap
    (fun | .run e => some e | _ => none) = [1] := by decide +kernel

/-- An outro that throws goes to the boundary, in the update of the block. -/
example : let S := after withBoundary [[(0, [1])], [(2, [1]), (0, [])]]
    S.hist.any isOutroRaise = true ∧ S.hist.any isFail = true ∧ S.halted = false := by decide +kernel

/-- An intro that throws goes to the boundary around the target. -/
example : let S := after withBoundary [[(2, [1]), (0, [1])]]
    S.hist.any isIntroRaise = true ∧ S.hist.any isFail = true ∧ S.halted = false := by decide +kernel

/-- What a flush adds, without the code of directives and the other events. -/
def added (C : Ctx) (S : St) (ws : List (Nat × Val)) : List (Who × Nat × Bool) :=
  ((step C S (.flush ws)).hist.drop S.hist.length).filterMap (fun
    | .call w _ i _ intro => some (w, i, intro)
    | .raise w bs => some (w, bs.length, false)
    | _ => none)

/-- `error_outro_construct`: the block 0 requests the outro of the element 0, and the exception is its. -/
example : added withBoundary shown [(2, [1]), (0, [])] = [(.block 0, 0, false), (.block 0, 1, false)] := by
  decide +kernel

/-- The content has that block, and it removes the element when `v0` is falsy. -/
example : Requests [(0, [])] 0 0 false shown.tree :=
  show Requests _ _ _ _ (.bnd 0 true false (.blk 0 .iff 0 (.el p .nil .nil)
    (.unit [1] .on (.el 0 [0] .nil .nil) .nil) .nil) (.eff 1 [.read (.src 1)] .nil)) by
    simp [Requests, Changes, Kind.keys, envVal, Tree.els]

/-- `error_new_content`: a new element, whose intro throws. -/
example : (after withBoundary []).els.length = 0 ∧
    added withBoundary (after withBoundary []) [(2, [1]), (0, [1])] =
      [(.target 0, 0, true), (.target 0, 1, false)] := by decide +kernel

/-- `getConfig_throws`: a manager without a configuration. -/
example : (shown.mgrs[0]?.map (fun y => (y.i, y.cfg))) = some (0, false) := by decide +kernel

/-- Without a boundary the exception leaves the flush. -/
example : let S := after withoutBoundary [[(2, [1]), (0, [1])]]
    S.hist.any isUncaught = true ∧ S.halted = true := by decide +kernel

/-- An outro whose `outroend` calls the listener that the attachment has added (`event_listeners`). -/
example : let S := after withBoundary [[(0, [1])], [(0, [])]]
    S.hist.any isEnd = true ∧ S.hist.any isAdded = true := by decide +kernel

/-- An element whose intro has a duration. -/
def slow : El := { id := 1, dirs := [{ isIn := true, isOut := false, dur := 5 }] }

/-- An active run (`finishRun_event`): a run that waits for its animation. -/
example : let S := after { prog := .blk .iff 0 (.el slow .nil .nil) .nil } [[(0, [1])]]
    S.runs[0]?.map (·.active) = some true ∧ S.els.length = 1 := by decide +kernel

end Ex

end SvelteRender.Pkg13Transitions04
