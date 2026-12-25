/-
  Annex D.6 (SvelteRender), work package 12-events-01: the hypotheses of the theorems of
  `SvelteRender/Pkg12Events01Reqs.lean` are satisfiable, and what happens without them.

  `closed_nested` and `page_in_target` satisfy those of `nested_roots`, `shadow_root` and
  `once_below_root` on one page: a component whose element hosts a closed shadow root into which
  another component is mounted. The other theorems of this file show that some restrictions of the
  requirements are needed: `slot_twice` (event.delegate.path-order), `document_target`
  (event.delegate.nested-roots), `redispatch_unreached` and `redispatch_moved`
  (event.delegate.redispatch, event.delegate.outside-root), `inner_boundary_first` and `closed_moved`
  (event.delegate.root-listener-order, event.delegate.outside-root). The same calls were observed in the
  reference.
-/
import SvelteRender.Pkg12Events01Stop

namespace SvelteRender.Pkg12Events01.Examples

open SvelteRender.Pkg12Events01
open SvelteRender.BindEvents (Lis Call CallKind)

/-- The names of the handlers called, in order. -/
def names (log : List (Call String)) : List String := log.map (·.h)

/-- No handler of the examples stops. -/
def noFx : String → Eff := fun _ => {}

theorem noStop_noFx (d : Doc String) (ty : String) (c : Bool) (t : Nat) : NoStop (d.env noFx ty c t) :=
  fun _ _ => ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The page of `12-events/delegate-closed-shadow-root-nested`: 2 is `body`, 3 the mount target, 4 a
    `section` and 5 a `div` in it, both with a delegated handler; 6 is a closed shadow root of the
    `div`, into which a second component with the button 7 is mounted. -/
def pageOps : List (Op String) :=
  [.create, .insert 2 0, .create, .insert 3 2, .create, .insert 4 3, .delegate 4 "click" (some "outer"),
    .create, .insert 5 4, .delegate 5 "click" (some "host"), .mount 3, .attachShadow 5 true, .create,
    .insert 7 6, .delegate 7 "click" (some "inner"), .mount 6]

/-- The document of `pageOps`. -/
def page : Doc String := steps Doc.init pageOps

theorem page_reach : Reach page := ⟨pageOps, rfl⟩

/-- Each handler runs once for a composed click on the button (event.delegate.nested-roots); the
    reference calls `host` twice (sec-annex-f-delegate-path). -/
theorem closed_nested : names (page.log noFx "click" true true 7 {}) = ["inner", "host", "outer"] ∧
    names (page.log noFx "click" false true 7 {}) = ["inner"] := ⟨rfl, rfl⟩

theorem below7 : Below page 7 [7] 6 := .up rfl rfl (.here 6)
theorem below5 : Below page 5 [5, 4] 3 := .up rfl rfl (.up rfl rfl (.here 3))
theorem below4 : Below page 4 [4] 3 := .up rfl rfl (.here 3)

/-- The hypothesis of `nested_roots` holds for the page. -/
theorem page_in_target : ∀ x ∈ nodesOf (eventPath page true 7),
    ((page.nd x).dels.lookup "click").isSome = true →
      Runs (page.env noFx "click" true 7) x ∧ ∃ r, r ≠ 0 ∧ InTarget page x r := by
  intro x hx hs
  have hp : nodesOf (eventPath page true 7) = [7, 6, 5, 4, 3, 2, 0, 1] := rfl
  rw [hp] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have hr : page.roots = [6, 3] := rfl
  rcases hx with e | e | e | e | e | e | e | e <;> subst e
  · exact ⟨⟨rfl, .inl rfl⟩, 6, by decide, by rw [hr]; decide, _, by simp, below7⟩
  · cases hs
  · exact ⟨⟨rfl, .inl rfl⟩, 3, by decide, by rw [hr]; decide, _, by simp, below5⟩
  · exact ⟨⟨rfl, .inl rfl⟩, 3, by decide, by rw [hr]; decide, _, by simp, below4⟩
  · cases hs
  · cases hs
  · cases hs
  · cases hs

/-- `nested_roots` applies to the page. -/
example : dn (page.log noFx "click" true true 7 {}) = [7, 5, 4] :=
  (nested_roots page_reach noFx "click" true (by decide) {} (fun _ e => by cases e) page_in_target
    (noStop_noFx _ _ _ _)).1

/-- `shadow_root` applies to the page, for an event that is not composed. -/
example : ran (page.log noFx "click" false true 7 {}) 7 = ["inner"] :=
  shadow_root page_reach noFx "click" false (r := 6) (l := [7]) (by show 6 ∈ [6, 3]; decide) rfl below7
    (by simp) rfl ⟨rfl, .inl rfl⟩ (noStop_noFx _ _ _ _)

/-- `outside_root_moved` applies: the `div` is moved to `body`. -/
example : ran ((step page (.insert 5 2)).log noFx "click" true true 5 {}) 5 = ["host"] :=
  outside_root_moved page_reach noFx "click" true (by show [6, 3] ≠ []; decide)
    (.up rfl rfl (.here 0)) rfl rfl (noStop_noFx _ _ _ _)

/-- `late_registration` applies: `dblclick` is not registered before. -/
example : "dblclick" ∉ page.registered ∧
    ran ((step page (.delegate 4 "dblclick" (some "late"))).log noFx "dblclick" true true 5 {}) 4 = ["late"] :=
  ⟨by show "dblclick" ∉ ["click"]; decide,
    late_registration page_reach noFx "dblclick" true (r := 3) (by show 3 ∈ [6, 3]; decide) (by decide) below5
      (by simp) rfl "late" (noStop_noFx _ _ _ _)⟩

/-- `redispatch` applies: the same click on the button again. -/
example : ran (page.log noFx "click" true true 7 (dispatch (page.env noFx "click" true 7) true {}).slots) 5 =
    ["host"] :=
  redispatch page_reach page_reach noFx "click" true true {}
    (by show 0 ∈ [7, 6, 5, 4, 3, 2, 0, 1]; decide) (by show [6, 3] ≠ []; decide)
    (by show "click" ∈ ["click"]; decide) rfl (.inl (by decide)) (by decide) rfl ⟨rfl, .inl rfl⟩
    ⟨by show 3 ∈ [6, 3]; decide, _, by simp, below5⟩ (by decide)
    (by show 5 ∈ [7, 6, 5, 4, 3, 2, 0, 1]; decide) (noStop_noFx _ _ _ _)

/-- User listeners at the mount target 3 (event.delegate.root-listener-order): the `click` listener runs
    after the delegated handlers of its component; the `dblclick` listener, added before the type is
    registered, runs before them. The hypotheses of `root_listener_after` and `root_listener_before` hold
    with the operations below. -/
theorem user_order :
    names ((steps (step page (.native 3 "click" false "user")) [.create]).log noFx "click" true true 7 {}) =
      ["inner", "host", "outer", "user"] ∧
    names ((steps (step page (.native 3 "dblclick" false "user"))
      [.delegate 4 "dblclick" (some "late")]).log noFx "dblclick" true true 5 {}) = ["user", "late"] := ⟨rfl, rfl⟩

example : Stays 3 (step page (.native 3 "click" false "user")) [.create] ∧
    Stays 3 (step page (.native 3 "dblclick" false "user")) [.delegate 4 "dblclick" (some "late")] :=
  ⟨⟨by show 3 ∈ [6, 3]; decide, by show 3 ∈ [6, 3]; decide⟩,
    ⟨by show 3 ∈ [6, 3]; decide, by show 3 ∈ [6, 3]; decide⟩⟩

example : ∃ pre post, (steps (step page (.native 3 "click" false "user")) [.create]).log noFx "click" true
    true 7 {} = pre ++ ⟨"user", 3, 3, .native, false⟩ :: post ∧ Called pre 5 := by
  obtain ⟨pre, post, h1, _, h3⟩ := root_listener_after page_reach noFx (ty := "click") true (r := 3)
    (by show 3 ∈ [6, 3]; decide) (by show "click" ∈ ["click"]; decide) "user" [.create]
    ⟨by show 3 ∈ [6, 3]; decide, by show 3 ∈ [6, 3]; decide⟩ (t := 7) (j := 4) {} _ rfl (by decide) rfl
    (noStop_noFx _ _ _ _)
  exact ⟨pre, post, h1, h3 (by decide) (fun _ e => by cases e) 5
    (by show 5 ∈ [7, 6, 5, 4, 3, 2, 0, 1]; decide) [5, 4] (by simp)
    (.up rfl rfl (.up rfl rfl (.here 3))) ⟨rfl, .inl rfl⟩⟩

example : ∃ pre post, (steps (step page (.native 3 "dblclick" false "user"))
      [.delegate 4 "dblclick" (some "late")]).log noFx "dblclick" true true 5 {} =
      pre ++ ⟨"user", 3, 3, .native, false⟩ :: post ∧ dn pre = [] ∧ Called post 4 := by
  obtain ⟨pre, post, h1, _, h3⟩ := root_listener_before page_reach noFx (ty := "dblclick") true (r := 3)
    (by show 3 ∈ [6, 3]; decide) (by show "dblclick" ∉ ["click"]; decide)
    (by
      intro l hl g e
      have : (page.nd 3).listeners = [.root "click"] := rfl
      rw [this] at hl; simp only [List.mem_singleton] at hl; subst hl; cases e)
    "user" [.delegate 4 "dblclick" (some "late")]
    ⟨by show 3 ∈ [6, 3]; decide, by show 3 ∈ [6, 3]; decide⟩ (t := 5) (j := 2) {} _ rfl (by decide) rfl
    (noStop_noFx _ _ _ _)
  obtain ⟨h4, h5⟩ := h3 (by
    intro i hi y hy l hl
    match i, hi with
    | 0, _ => cases hy; cases hl
    | 1, _ => cases hy; cases hl)
  exact ⟨pre, post, h1, h4, h5 (by decide) (fun _ e => by cases e) 4
    (by show 4 ∈ [5, 4, 3, 2, 0, 1]; decide) [4] (by simp) (.up rfl rfl (.here 3)) ⟨rfl, .inl rfl⟩⟩

/-! ## Handlers that stop propagation -/

/-- The handlers `host` and `early` stop propagation. -/
def stopFx : String → Eff := fun h => { stop := h == "host" || h == "early" }

/-- `user_after`: the delegated handler of the `div` stops propagation; the handler of the `section` does
    not run, and the listener of user code at the mount target runs after the delegated handlers. -/
theorem user_after_stop : names ((step page (.native 3 "click" false "user")).log stopFx "click" true true 7 {}) =
    ["inner", "host", "user"] := rfl

example : From (eventPath (step page (.native 3 "click" false "user")) true 7) 4 ([] : List (Call String)) :=
  user_after page_reach stopFx (ty := "click") true (r := 3) (by show 3 ∈ [6, 3]; decide)
    (by show "click" ∈ ["click"]; decide) "user"
    (by
      have : (page.nd 3).listeners = [.root "click"] := rfl
      rw [this]; simp)
    [] (show 3 ∈ [6, 3] by decide) (t := 7) (j := 4) {} _ rfl rfl
    (pre := [⟨"inner", 7, 6, .delegated, false⟩, ⟨"host", 5, 3, .delegated, false⟩]) rfl

/-- `user_before`: a listener of user code that was added before the type was registered runs first, also
    when it stops propagation; the walk at the mount target then ends after the first node. -/
theorem user_before_stop : names ((steps (step page (.native 3 "dblclick" false "early"))
    [.delegate 5 "dblclick" (some "one"), .delegate 4 "dblclick" (some "two")]).log stopFx "dblclick" true true 5 {}) =
    ["early", "one"] := rfl

/-- `outside_root_any`: the handler of a moved element runs when it stops propagation itself. -/
example : ran ((step page (.insert 5 2)).log stopFx "click" true true 5 {}) 5 = ["host"] := rfl

/-- `once_or_stopped`: the handler of the `section` does not run, because that of the `div` stopped. -/
example : StoppedBefore stopFx (eventPath page true 7) (page.log stopFx "click" true true 7 {}) 4 := by
  have h := once_or_stopped page_reach stopFx "click" true (t := 7) (x := 4) (r := 3) (by decide) {}
    (fun _ e => by cases e) (g := "outer") rfl ⟨rfl, .inl rfl⟩
    ⟨by show 3 ∈ [6, 3]; decide, _, by simp, below4⟩ (by decide)
    (by show 4 ∈ [7, 6, 5, 4, 3, 2, 0, 1]; decide)
  refine h.resolve_left (fun e => ?_)
  have : ran (page.log stopFx "click" true true 7 {}) 4 = [] := rfl
  rw [this] at e; cases e

/-- A component mounted into the document: 2 is `body`, 3 an element and 4 an element in it with
    handlers for a type that is registered after the mount (event.delegate.late-registration). -/
def lateDoc : Doc String := steps Doc.init
  [.create, .insert 2 0, .mount 0, .create, .insert 3 2, .delegate 3 "keyup" (some "a"), .create,
    .insert 4 3, .delegate 4 "keyup" (some "b")]

/-- `once_in_document` applies. -/
example : ran (lateDoc.log noFx "keyup" false true 4 {}) 3 = ["a"] := by
  have h := once_in_document (d := lateDoc) ⟨_, rfl⟩ noFx "keyup" false (by show [0] ≠ []; decide)
    (t := 4) (x := 3) (l := [4, 3, 2]) (.up rfl rfl (.up rfl rfl (.up rfl rfl (.here 0)))) (by simp)
    (g := "a") rfl ⟨rfl, .inl rfl⟩ (by
      intro y hy a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> cases ha)
  exact h.resolve_right (fun ⟨_, c, _, h, _⟩ => by rcases h with h | h <;> cases h)

/-! ## Restrictions that the requirements need -/

/-- **A listener that user code adds before the type is registered does not run before every delegated
    handler** (event.delegate.root-listener-order, second sentence): a managed listener that was added to
    the mount target before it, or an inner delegation root, runs delegated handlers first
    (event.delegate.managed-boundary). The reference does the same. -/
theorem inner_boundary_first :
    names ((steps page [.managed 3 "dblclick" false "managed", .native 3 "dblclick" false "user",
      .delegate 4 "dblclick" (some "late")]).log noFx "dblclick" true true 5 {}) = ["late", "managed", "user"] ∧
    names ((steps page [.native 3 "dblclick" false "user", .delegate 7 "dblclick" (some "late")]).log
      noFx "dblclick" true true 7 {}) = ["late", "user"] := ⟨rfl, rfl⟩

/-- **The handler of an element that user code moves into a shadow tree may not run**
    (event.delegate.outside-root), although a component is mounted: 4 is moved into a shadow root of
    `body` that is not a mount target. For a closed one, `composedPath()` at the document omits the
    element, and `event.target` is the host; an event that is not composed does not reach the document.
    With an open one and a composed event the handler runs. The reference does the same. -/
theorem closed_moved :
    names ((steps page [.attachShadow 2 true, .insert 4 8]).log noFx "click" true true 4 {}) = [] ∧
    names ((steps page [.attachShadow 2 false, .insert 4 8]).log noFx "click" false true 4 {}) = [] ∧
    names ((steps page [.attachShadow 2 false, .insert 4 8]).log noFx "click" true true 4 {}) = ["outer"] :=
  ⟨rfl, rfl, rfl⟩

/-- A path through a slot of a closed shadow tree (`PathOK.noSlot` fails): the `b` 10 is a child of the
    host 13 and is assigned to the slot 11 of its closed shadow root 12, which is a delegation root;
    14 is the mount target of the component that has rendered 10 and 13. -/
def slotEnv : Env String where
  nd := fun x =>
    if x = 10 then { dels := [("click", "b")] } else
    if x = 13 then { dels := [("click", "host")] } else
    if x = 12 ∨ x = 14 ∨ x = 0 then { listeners := [.root "click"] } else {}
  path := [{ node := 10, isTarget := true }, { node := 11, closedSlot := true },
    { node := 12, closedRoot := true }, { node := 13 }, { node := 14 }, { node := 0 }, { node := 1 }]
  type := "click"
  fx := noFx

/-- **DispatchDelegated runs a handler twice in one dispatch** when an element on the path is assigned
    to a slot of a closed shadow tree that contains a delegation root (event.delegate.path-order,
    event.delegate.nested-roots): `composedPath()` at the outer root omits the inner root but contains
    the slotted element. The algorithm has no information that the element was handled. The reference
    calls `b` three times. -/
theorem slot_twice : names (dispatch slotEnv true {}).log = ["b", "b", "host"] := rfl

/-- A component hydrated with the document as its target: 2 is `html`, 3 `body`, 4 a `section` with a
    handler, 5 the mount target of a nested application with the button 6. -/
def docPage : Doc String := steps Doc.init
  [.create, .insert 2 0, .create, .insert 3 2, .create, .insert 4 3, .delegate 4 "click" (some "outer"),
    .mount 0, .create, .insert 5 4, .create, .insert 6 5, .delegate 6 "click" (some "inner"), .mount 5]

/-- **When the outer mount target is the global document, the handlers of the outer application do not
    run** for an event that an inner application handled (event.delegate.nested-roots): step 7.b of
    DispatchDelegated returns. The reference does the same. -/
theorem document_target : names (docPage.log noFx "click" true true 6 {}) = ["inner"] := rfl

/-- **A second dispatch after one that did not reach the document runs no delegated handler**, although
    nothing stopped the first one (event.delegate.redispatch): a click that is not composed, twice, on
    the button in the shadow root. The reference does the same. -/
theorem redispatch_unreached : names (page.log noFx "click" false true 7 {}) = ["inner"] ∧
    (dispatch (page.env noFx "click" false 7) true {}).stop = false ∧
    names (page.log noFx "click" false true 7 (dispatch (page.env noFx "click" false 7) true {}).slots) = [] :=
  ⟨rfl, rfl, rfl⟩

/-- **A second dispatch on an element outside every mount target runs no delegated handler**, although
    the first one reached the document (event.delegate.redispatch): only the document handles such an
    event, and step 7.b takes it for one that was already handled. The reference does the same. -/
theorem redispatch_moved :
    names ((step page (.insert 4 2)).log noFx "click" true true 4 {}) = ["outer"] ∧
    names ((step page (.insert 4 2)).log noFx "click" true true 4
      (dispatch ((step page (.insert 4 2)).env noFx "click" true 4) true {}).slots) = [] := ⟨rfl, rfl⟩

end SvelteRender.Pkg12Events01.Examples
