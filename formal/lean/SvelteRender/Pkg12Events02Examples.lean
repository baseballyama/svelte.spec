/-
  Annex D.6 (SvelteRender), work package 12-events-02: the hypotheses of the theorems of
  `SvelteRender/Pkg12Events02Reqs.lean` and `Pkg12Events02Values.lean` are satisfiable, on one page and its variants, and the
  exceptions that the theorems name occur.

  The page: `main` (4) is the mount target of a component with a `section` (5) and a `button` (6) in it.
  `native_stop` (event.delegate.managed-boundary) and `on_not_passive` (event.attach.passive) are cases in
  which the reference and the model agree and the text of the requirement needs an exception.
-/
import SvelteRender.Pkg12Events02Values

namespace SvelteRender.Pkg12Events02.Examples

open SvelteRender.Pkg12Events01 (Slots Eff isBoundary Called Runs)
open SvelteRender.Pkg12Events02
open SvelteRender.BindEvents (Lis Call CallKind)

/-- The functions of the examples, by name: `stop…` stops propagation, `prevent…` calls
    `preventDefault()`. -/
def F : Fns String where
  read _ := .nullish
  fx u := { stop := "stop".toList.isPrefixOf u.toList }
  prevents u := "prevent".toList.isPrefixOf u.toList

/-- The document element (2), the body (3), the mount target (4), a `section` (5) and a `button` (6). -/
def tree : List (POp String) :=
  [.create, .insert 2 0, .create, .insert 3 2, .create, .insert 4 3, .mount 4, .create, .insert 5 4,
    .create, .insert 6 5]

/-- A page made by `tree` and then `os`. -/
def pageOf (os : List (POp String)) : Page String := (tree ++ os).foldl pstep Page.init

theorem page_reach (os : List (POp String)) : PReach (pageOf os) := ⟨_, rfl⟩

/-- The names of the functions called and their this values, and `event.defaultPrevented`. -/
def trace (os : List (POp String)) (ty : String) : List (String × JV) × Bool :=
  let r := (pageOf os).run F [2, 3] ty true true true 6 {}
  (r.calls.map fun o => (o.fn, o.this), r.canceled)

/-- The element that has the handler is the this value, for a delegated handler, an event attribute that
    is not delegated, a spread event handler and a handler of `svelte:window`; the handler with the
    `capture` suffix runs first (event.handler.this-and-arguments, event.delegate.this,
    event.spread.this-and-arguments). -/
theorem this_values : trace [.attr 5 "onclick" (.func "delegated"), .attr 5 "onclickcapture" (.func "capture"),
      .spread 6 "onclick" (.fn "spread"), .special 1 "onclick" (.func "window")] "click" =
    ([("capture", .node 5), ("spread", .node 6), ("delegated", .node 5), ("window", .node 1)], false) := rfl

/-- A managed listener runs the delegated handlers below it first, and only if they do not stop
    propagation its own handler (event.delegate.managed-boundary, event.delegate.stop-managed). -/
theorem managed_order :
    trace [.on 5 "click" false none "managed", .attr 6 "onclick" (.func "button")] "click" =
      ([("button", .node 6), ("managed", .node 5)], false) ∧
    trace [.on 5 "click" false none "managed", .attr 6 "onclick" (.func "stop button")] "click" =
      ([("stop button", .node 6)], false) := ⟨rfl, rfl⟩

/-- After a native listener of the node that stops propagation, the first managed listener runs one
    delegated handler, and the second none, although the handler of the `button` was not called and its
    own handler runs (event.delegate.managed-boundary). -/
theorem native_stop :
    trace [.create, .insert 7 6, .attr 7 "onclick" (.func "inner"), .attr 6 "onclick" (.func "outer"),
      .listen 5 "click" false none "stop native", .on 5 "click" false none "managed 1",
      .on 5 "click" false none "managed 2"] "click" =
      ([("stop native", .node 5), ("outer", .node 6), ("managed 1", .node 5), ("managed 2", .node 5)], false) :=
  rfl

/-- A managed handler that stops propagation: the later listeners of its node run, and nothing else
    (event.delegate.stop-managed). -/
theorem managed_stop :
    trace [.on 5 "click" false none "stop managed", .on 5 "click" false none "managed 2",
      .listen 5 "click" false none "native", .attr 5 "onclick" (.func "section"),
      .attr 6 "onclick" (.func "button")] "click" =
      ([("button", .node 6), ("stop managed", .node 5), ("managed 2", .node 5), ("native", .node 5)], false) :=
  rfl

/-- `preventDefault()` in handlers of `touchstart` and of `wheel` (event.attach.passive,
    event.spread.passive): no effect in an event attribute, delegated or with the `capture` suffix, in a
    delegated spread event handler, and in any handler on `svelte:window`; an effect in a spread event
    handler with the `capture` suffix on an element, and in an attribute for `wheel` on an element. -/
theorem passive_types :
    (trace [.attr 6 "ontouchstart" (.func "prevent")] "touchstart").2 = false ∧
    (trace [.attr 6 "ontouchstartcapture" (.func "prevent")] "touchstart").2 = false ∧
    (trace [.special 1 "ontouchstart" (.func "prevent")] "touchstart").2 = false ∧
    (trace [.spread 6 "ontouchstart" (.fn "prevent")] "touchstart").2 = false ∧
    (trace [.spread 6 "ontouchstartcapture" (.fn "prevent")] "touchstart").2 = true ∧
    (trace [.attr 6 "onwheel" (.func "prevent")] "wheel").2 = true ∧
    (trace [.special 1 "onwheel" (.func "prevent")] "wheel").2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A delegated handler that a managed listener added with `on` runs first is not run by a passive
    listener (the exception `RanByOn` of `attach_passive`). -/
theorem on_not_passive :
    trace [.on 5 "touchstart" false none "managed", .attr 6 "ontouchstart" (.func "prevent")] "touchstart" =
      ([("prevent", .node 6), ("managed", .node 5)], true) := rfl

/-- `attach_passive` applies to the call of the first example of `passive_types`, whose handler is
    delegated and is run by the delegation root. -/
example : ∃ o ∈ ((pageOf [.attr 6 "ontouchstart" (.func "prevent")]).run F [2, 3] "touchstart" true true
    true 6 {}).calls, OfAttribute o 6 "ontouchstart" ∧ o.kind = .delegated ∧ o.passive = some true :=
  ⟨_, List.mem_cons_self .., .inl rfl, rfl, rfl⟩

/-- The page of `native_stop` without its native listener. -/
def managedPage : Page String := pageOf [.attr 5 "onclick" (.func "section"), .attr 6 "onclick" (.func "button"),
  .on 5 "click" false none "managed"]

/-- The hypotheses of `page_managed_first` hold for the listener of `managedPage`. -/
example : ∃ g, Invoked (managedPage.doc.env (effOf managedPage.merged F) "click" true 6) true {} 1 5 []
    (.managed "click" false g) [] := ⟨_, ⟨rfl, by decide, rfl, rfl, rfl⟩⟩

/-- `page_stop_managed_none` applies: the first call that stops is that of a delegated handler, and the
    managed listener of the `section` belongs to the node that ran it. -/
example : ∃ d, ((pageOf [.on 5 "click" false none "managed", .attr 6 "onclick" (.func "stop button")]).run F
      [2, 3] "click" true true true 6 {}).base.log.find? (stopsB (effOf (fun _ _ => .nullish) F)) = some d ∧
    d.kind = .delegated ∧ d.at_ = 5 := ⟨_, rfl, rfl, rfl⟩

/-- The hypotheses of `page_managed_later` hold for a second managed listener. -/
example : ∃ g l, Invoked ((pageOf [.attr 6 "onclick" (.func "button"), .on 5 "click" false none "managed 1",
      .on 5 "click" false none "managed 2"]).doc.env (effOf (fun _ _ => .nullish) F) "click" true 6) true {} 1 5
      [l] (.managed "click" false g) [] ∧ isBoundary "click" l :=
  ⟨_, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- `page_stop_managed_others` and `page_after_native` apply to the page of `managed_stop`: its second call
    is that of a managed listener that stops propagation, and its first is that of a delegated handler. -/
example : ∃ d c q, ((pageOf [.on 5 "click" false none "stop managed", .on 5 "click" false none "managed 2",
      .listen 5 "click" false none "native", .attr 6 "onclick" (.func "button")]).run F [2, 3] "click" true true
      true 6 {}).base.log = [d] ++ c :: q ∧ d.kind = .delegated ∧ c.kind = .managed ∧
      stopsB (effOf (fun _ _ => .nullish) F) c = true ∧ q.length = 2 :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- `root_listens` applies to the mount target. -/
example : 4 ∈ managedPage.doc.roots ∧ "click" ∈ managedPage.doc.registered :=
  ⟨List.mem_cons_self .., List.mem_cons_self ..⟩

/-- The hypotheses of `page_managed_later_done` hold for the second managed listener of a page, and the
    handler of the `button` is one that runs. -/
example : ∃ g l, let E := (pageOf [.attr 6 "onclick" (.func "button"), .on 5 "click" false none "managed 1",
      .on 5 "click" false none "managed 2"]).doc.env (effOf (fun _ _ => .nullish) F) "click" true 6
    Invoked E true {} 1 5 [l] (.managed "click" false g) [] ∧ isBoundary "click" l ∧
      (reached E true {} 1 5 [l]).stop = false ∧ Runs E 6 :=
  ⟨_, _, ⟨rfl, by decide, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, .inl rfl⟩

/-- The function called is the value at the dispatch (`attribute_value`, `spread_value`): that of the
    handler expression, evaluated at the call, and that of the last update of a key, for a type that is
    delegated and for one that is not. -/
theorem values_at_dispatch :
    ((pageOf [.attr 5 "onclick" (.expr 0), .spread 6 "onclick" (.fn "old"), .spread 6 "onclick" (.fn "new")]).run
      { F with read := fun _ => .fn "read" } [2, 3] "click" true true true 6 {}).calls.map (fun o => (o.fn, o.this)) =
        [("new", .node 6), ("read", .node 5)] ∧
    trace [.spread 6 "onwheel" (.fn "old"), .spread 6 "onwheel" (.fn "new")] "wheel" =
      ([("new", .node 6)], false) := ⟨rfl, rfl⟩

end SvelteRender.Pkg12Events02.Examples
