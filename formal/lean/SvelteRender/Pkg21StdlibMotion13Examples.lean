/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: programs that satisfy the hypotheses of the
  theorems of `Pkg21StdlibMotion13Reqs.lean` and `Pkg21StdlibMotion13Exact.lean`, evaluated by the kernel.

  The page of the examples: the document 0, the Window 1, the mount target 2 with the element 3 and in it the
  element 4, and the event target 5, which is not a node. The type `x` is delegated.
-/
import SvelteRender.Pkg21StdlibMotion13Exact

namespace SvelteRender.Pkg21StdlibMotion13.Examples

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

/-- The functions: 1 to 3 only log, 4 stops propagation, 5 calls the first remove function, 6 reads the
    signal 7, 8 calls `preventDefault()`, 9 throws, 10 dispatches the event again. -/
def P : Prog where
  body f := if f = 5 then [.off 0] else if f = 6 then [.get 7] else
    if f = 10 then [.dispatch { type := "x", target := 4 }] else []
  fx f := { stop := f = 4, throws := f = 9 }
  prevents f := f = 8

/-- The page. -/
def page : List Step := [.create, .insert 2 0, .register "x", .mount 2, .create, .insert 3 2, .create,
  .insert 4 3, .target]

/-- The world after the page and the steps `os`. -/
def world (os : List Step) : W := wsteps P {} ((page ++ os).map fun o => (3, o))

theorem world_reach (os : List Step) : WReach P (world os) := ⟨_, rfl⟩

/-- A dispatch on the element 4 by code outside any reaction. -/
def fire : Step := .run [.dispatch { type := "x", target := 4 }]

/-- The functions called, with their this values. -/
def calls (w : W) : List (Nat × Nat) := w.trace.map fun o => (o.call.h.fn, o.this)

/-- `on_called`: the element 3 has the listener and is at the position 1 of the path, in the bubble phase. -/
example : let w := world [.run [.on 3 "x" 1 {}]]
    .managed "x" false ⟨1, 1, {}⟩ ∈ (w.doc.nd 3).listeners ∧
      (nodesOf (Pkg12Events01.eventPath w.doc true 4))[1]? = some 3 ∧
      1 ∈ bubbleEntries (Pkg12Events01.eventPath w.doc true 4) true := by decide

/-- `on_called_other`: an event target that is not a node, and an event that does not bubble. -/
example : let w := world [.run [.on 5 "x" 1 {}]]
    5 ∈ w.other ∧ .managed "x" false ⟨1, 1, {}⟩ ∈ (w.doc.nd 5).listeners ∧
      calls (disp P 1 { type := "x", target := 5, bubbles := false } w) = [(1, 5)] := by decide

/-- The functions of `P`, and 11, which adds a listener to the element 3 and dispatches another event. -/
def Q : Prog where
  body f := if f = 11 then [.on 3 "x" 2 {}, .dispatch { type := "x", target := 5 }] else P.body f
  fx := P.fx
  prevents := P.prevents

/-- The page and the steps `os`, with the functions `Q`. -/
def worldQ (os : List Step) : W := wsteps Q {} ((page ++ os).map fun o => (3, o))

/-- The page with a delegated handler `d` of the element 4, and a listener `f` of 4, which gets the identity
    2; the listener 1 is that of the element 3. -/
def around (d f : Nat) : W := worldQ [.delegate 4 "x" (some d), .run [.on 3 "x" 1 {}, .on 4 "x" f {}]]

/-- What `on_called_exact` says about the listener 1: whether the dispatch is blocked, its calls, and
    whether the element 3 still has a listener of its own afterwards. -/
def outcome (w : W) : Option (Bool × List Nat × Bool) :=
  let v := disp Q 2 { type := "x", target := 4 } w
  v.done.getLast?.map fun r => (r.own.any fun o => stops Q o || delThrows Q o,
    (callsOf 1 r.own).map (·.call.h.fn), (v.doc.nd 3).listeners.any fun l => uidOf l == some 1)

/-- `on_called_exact`: a function that adds a listener and dispatches an event does not prevent the call; a
    delegated handler that throws does (`Blocked`); the listener is removed by the function 5. -/
example : outcome (around 1 11) = some (false, [1], true) ∧ outcome (around 9 1) = some (true, [], true) ∧
    outcome (around 1 5) = some (false, [], false) := by decide

/-- `on_order_called`: the delegated handler of 4 runs (`Runs`), and is called before the listener of 3. -/
example : ((around 1 2).doc.env (fxOf Q) "x" true 4).deleg 4 = some ⟨0, 1, {}⟩ ∧
    ((around 1 2).doc.nd 4).disabled = false ∧
      (disp Q 1 { type := "x", target := 4 } (around 1 2)).done.getLast?.map (fun r => (r.nodes[0]?, r.nodes[1]?,
        cstart r.path 1, r.own.map fun o => (o.this, o.call.kind))) =
        some (some 4, some 3, 0, [(4, .managed), (4, .delegated), (3, .managed)]) := by decide

/-- `on_remove`: a dispatch, the remove function, a dispatch, the remove function again. -/
example : calls (world [.run [.on 3 "x" 1 {}, .on 3 "x" 1 {}], fire, .run [.off 0], fire, .run [.off 0], fire]) =
    [(1, 3), (1, 3), (1, 3), (1, 3)] := by decide

/-- `removed_during`: the listener of an inner node removes that of an outer one. -/
example : calls (world [.run [.on 3 "x" 1 {}, .on 4 "x" 5 {}, .on 3 "x" 2 {}], fire]) = [(5, 4), (2, 3)] := by
  decide

/-- `on_order`: the delegated handlers of 4 and 3 with a listener of 3. The one of 3 is called after it. -/
example : (world [.delegate 4 "x" (some 1), .delegate 3 "x" (some 2), .run [.on 3 "x" 3 {}], fire]).done.map
    (fun r => (r.nodes, r.own.map fun o => (o.call.h.fn, o.this, o.call.kind))) =
    [([4, 3, 2, 0, 1], [(1, 4, .delegated), (3, 3, .managed), (2, 3, .delegated)])] := by decide

/-- `on_stop`: the delegated handler of 4 stops propagation first, and a listener of 4, added with `on`, is
    called: its position is not after that of the handler; that of 3 is not called. -/
example : (world [.delegate 4 "x" (some 4), .run [.on 4 "x" 1 {}, .on 3 "x" 2 {}], fire]).done.map
    (fun r => (r.own.map fun o => (o.call.h.fn, o.this), (r.own.find? (stops P)).map (·.call.kind))) =
    [([(1, 4), (4, 4)], some .delegated)] := by decide

/-- The world of the excepted case: a native listener of 3 stops propagation, and so does the delegated
    handler of 4. -/
def excepted : W := world [.delegate 4 "x" (some 4), .run [.listen 3 "x" 4 {}, .on 3 "x" 1 {}]]

/-- The event. -/
def e : Ev := { type := "x", target := 4 }

/-- `on_stop_only`: the delegated handler stops propagation, and the listener of 3 is called. -/
example : (disp P 1 e excepted).done.map (fun r => r.own.map fun o => (o.call.h.fn, o.this, o.call.kind)) =
    [[(4, 3, .native), (4, 4, .delegated), (1, 3, .managed)]] := by decide

/-- `on_stop_excepted`: its hypotheses hold after the native listener. -/
example : let X := envOf (disp P 0) P e excepted
    let g : Hd := ⟨2, 1, {}⟩
    let s := winvoke X 1 3 false ([0].foldl (wnode X false) (wcapture X excepted)) (.native "x" false ⟨1, 4, {}⟩)
    Turn X true excepted 1 3 [.native "x" false ⟨1, 4, {}⟩] (.managed "x" false g) [] [2, 3, 4] s ∧
      .managed "x" false g ∈ (s.w.doc.nd 3).listeners ∧ s.base.stop = true ∧
      ∀ d, s.own.find? (stops P) = some d → d.call.kind ≠ .delegated := by
  refine ⟨⟨by decide, ⟨[0], by decide, by decide, by decide, rfl⟩, by decide⟩, by decide, by decide, ?_⟩
  intro d hd
  have : ((winvoke (envOf (disp P 0) P e excepted) 1 3 false
    ([0].foldl (wnode (envOf (disp P 0) P e excepted) false) (wcapture (envOf (disp P 0) P e excepted) excepted))
    (.native "x" false ⟨1, 4, {}⟩)).own.find? (stops P)).map (·.call.kind) = some .native := by decide
  rw [hd] at this
  have h2 : d.call.kind = .native := by simpa using this
  rw [h2]; simp

/-- `on_once`: the handler dispatches the event again, and is called once. -/
example : calls (world [.run [.on 3 "x" 10 { once := true }], fire, fire]) = [(10, 3)] := by decide

/-- `on_signal`, `on_signal_aborted`. -/
example : calls (world [.run [.on 3 "x" 1 { signal := some 0 }, .on 3 "x" 2 {}], fire, .run [.abort 0,
    .on 3 "x" 3 { signal := some 0 }], fire]) = [(1, 3), (2, 3), (2, 3)] := by decide

/-- `on_passive`: `preventDefault()` in a passive listener, and in one that is not. -/
example : (world [.run [.on 3 "x" 8 { passive := some true }], fire, .run [.on 3 "x" 8 {}], fire]).done.map
    (·.canceled) = [false, true] := by decide

/-- `on_untracked`: a handler and a native listener that are called while an effect runs. -/
example : (world [.run [.on 3 "x" 1 {}, .listen 3 "x" 2 {}], .effect [.dispatch e]]).trace.map
    (fun o => (o.call.h.fn, o.reaction, o.effect)) = [(1, false, false), (2, true, true)] := by decide

/-- `effect_reads`: the signal 7 that the handler reads is no dependency; with a native listener it is one, and
    the effect runs again. -/
example : let w := world [.run [.on 3 "x" 6 {}], .effect [.get 1, .dispatch e, .get 2], .set 7, .set 2]
    w.effs.map (·.deps) = [[1, 2]] ∧ w.runs = [0, 0] := by decide

example : let w := world [.run [.listen 3 "x" 6 {}], .effect [.get 1, .dispatch e, .get 2], .set 7]
    w.effs.map (·.deps) = [[1, 7, 2]] ∧ w.runs = [0, 0] := by decide

/-- The effect of a handler that throws ends as well (`on_context`). -/
example : let w := world [.run [.on 3 "x" 9 {}], .effect [.dispatch e, .get 2]]
    w.effs.map (·.deps) = [[2]] := by decide

end SvelteRender.Pkg21StdlibMotion13.Examples
