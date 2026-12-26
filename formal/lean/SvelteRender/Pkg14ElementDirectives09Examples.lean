/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: pages that satisfy the hypotheses of the
  theorems, and a change for which the calls are not in document order.
-/
import SvelteRender.Pkg14ElementDirectives09Nested

namespace SvelteRender.Pkg14ElementDirectives09.Examples

/-- An element without attributes. -/
def noData : EData Nat := ⟨[], none, none, []⟩

/-- An action with the label `l`. -/
def use (l : String) : Dir Nat := ⟨false, fun _ => some l⟩

/-- An attachment with the label `l`. -/
def att (l : String) : Dir Nat := ⟨true, fun _ => some l⟩

/-- `<p {@attach q}></p>` in a component with `$effect.pre` `pr` and `$effect` `ef`. -/
def child : T Nat Nat := .comp id ["pr"] ["ef"] (.el false .html "p" (fun _ => noData) [att "q"] .nil)

/-- `<svelte:element this={tag} use:x {@attach y}>` with the component as content: the tag is `b` in the scope 0,
    `i` in the scope 1, and nullish in the others. -/
def dynTag (s : Nat) : Option String := if s = 0 then some "b" else if s = 1 then some "i" else none

/-- The `<svelte:element>` of the example. -/
def dyn : T Nat Nat := .dyn dynTag (fun _ => .html) id (fun _ => noData) [use "x", att "y"] child

/-- `<svelte:window use:w /><div use:a><svelte:element ... /><child /></div><u use:z></u>` in a component with the
    `$effect` `top`. -/
def page : T Nat Nat := .comp id ["p0"] ["top"] (.seq (.special .window [use "w"])
  (.seq (.el false .html "div" (fun _ => noData) [use "a"] (.seq dyn child)) (.el false .html "u" (fun _ => noData) [use "z"] .nil)))

/-- What a line is: the label and whether it is a call or a teardown. -/
def line (e : Entry Nat) : String := match e.ev with
  | .pre _ l => "pre " ++ l
  | .call u => u.label
  | .tear u => "~" ++ u.label

/-- The mount: the `$effect.pre`s, then the special element, the `<svelte:element>` before its content, the
    content of the `div` before the `div`, the `u`, and the `$effect` of the component that contains all. -/
example : (mountPage page 0).st.log.map line =
    ["pre p0", "pre pr", "pre pr", "w", "x", "y", "q", "ef", "q", "ef", "a", "z", "top"] := by decide

/-- The tag changes, becomes nullish, and the page is unmounted. -/
example : ((run page 0 [1]).st.log.drop 13).map line = ["pre pr", "~x", "~y", "~q", "~ef", "x", "y", "q", "ef"] := by decide
example : ((run page 0 [1, 2]).st.log.drop 22).map line = ["~x", "~y", "~q", "~ef"] := by decide
example : ((unmountPage (run page 0 [2])).st.log.drop 17).map line = ["~w", "~q", "~ef", "~a", "~z", "~top"] := by decide

/-- The hypotheses `Reach` and `Built` hold for the pages of `run`. -/
theorem reach : Reach page 1 (run page 0 [1]) := run_reach page 0 [1]
theorem built : Built page 1 (mountPage page 0) (changedPage page 1 (mountPage page 0)) := .set (.mount 0) 1

/-- `Occ` holds for the elements, special elements and components of a template (new_element, new_special,
    use_order_pre). -/
theorem occ_special : Occ page 0 (.special .window [use "w"]) 0 := .comp (.left (.here _ _))
theorem occ_dyn : Occ page 0 dyn 0 := .comp (.right (.left (.el (.left (.here _ _)))))
theorem occ_comp : Occ page 0 child 0 := .comp (.right (.left (.el (.right (.here _ _)))))

/-- `Stays` holds for the `<svelte:element>` when its tag changes (dyn_old, dyn_new, dyn_same). -/
theorem stays_dyn (s s' : Nat) : Stays page s s' dyn s s' := .comp (.right (.left (.el (.left (.here _ _ _)))))

/-- The change of the tag, with the theorems: the old element is `x`, the new one `y`. -/
example : ∃ x, Old page (mountPage page 0) (fun _ => .html) id (fun _ => noData) [use "x", att "y"] child 0 "b" x ∧
    x ∉ (setPage page 1 (mountPage page 0)).n.ids := by
  obtain ⟨x, h1, h2, _⟩ := dyn_old (.mount 0) (stays_dyn 0 1) (a := "b") rfl (by decide)
  exact ⟨x, h1, h2⟩

/-- The mounted page, before the flush. -/
def q : Page Nat Nat := builtPage page 0

/-- The calls of the mount with the identities of their hosts, `a` being the `div` 2 and `x` the `b` 3 in it. -/
example : (dueOf q).map (fun u => (u.label, u.id)) =
    [("w", 1), ("x", 3), ("y", 3), ("q", 5), ("ef", 4), ("q", 7), ("ef", 6), ("a", 2), ("z", 8), ("top", 0)] := by decide

/-- The hypotheses of use_order_nested, use_order_mount, use_order_effects and use_order_svelte_element hold for them. -/
example : 7 ∈ q.n.within 2 ∧ 6 ∈ q.n.within 2 ∧ 2 ∉ q.n.dyns := by decide
example : 5 ∈ q.n.within 3 ∧ 4 ∈ q.n.within 3 ∧ 3 ∈ q.n.dyns := by decide
example : 2 ∈ q.n.within 0 ∧ 8 ∉ q.n.within 2 ∧ 2 ∉ q.n.within 8 := by decide
example : Bef q.n.ids 2 8 := ⟨[0, 1, 2, 3, 4, 5, 6, 7], [8], by decide, by decide, by decide⟩

/-- The change to the tag `i` removes the host 3 (removed_host). -/
example : 3 ∈ (mountPage page 0).n.ids ∧ 3 ∉ (changedPage page 1 (mountPage page 0)).n.ids := by decide

/-- `{#each xs as x (x)}<i {@attach f}></i>{/each}`, with `xs = [1]` and `f` = `f1` in the scope 0, and
    `xs = [1, 2]` and `f` = `f2` in the others. -/
def each : T Nat Nat := .block (fun s => if s = 0 then [(.item 1, s)] else [(.item 1, s), (.item 2, s)])
  (fun _ => .el false .html "i" (fun _ => noData) [⟨true, fun s => some (if s = 0 then "f1" else "f2")⟩] .nil)

/-- **In a change, elements that are not nested can be out of document order**: the change creates the element 1 of
    the new item before it evaluates the attachment of the element 0 again, so that the flush calls `f2` for the
    second element first (sec-createeffect step 4.a, reactivity.effect.order-update). The document order is `0, 1`.
    So the second half of use.order.tree holds for the mount (`use_order_mount`) and not for every change. -/
theorem not_document_order : (dueOf (changedPage each 1 (mountPage each 0))).map (·.id) = [1, 0] ∧
    (changedPage each 1 (mountPage each 0)).n.ids = [0, 1] ∧
    ∀ x ∈ [0, 1], (changedPage each 1 (mountPage each 0)).n.within x = [] := by decide

/-- The hypotheses of order_inside and order_component hold: the component `child` is in the content of the `<svelte:element>`
    of `page`, and `page` is itself a component that contains the special element. -/
example (s : Nat) (h : s = 0) : ∃ first ns tag data dirs c r r', Occ page s (.el first ns tag data dirs c) r ∧ Occ c r child r' ∧
    first = true := by
  subst h
  exact ⟨_, _, _, _, _, _, 0, 0, .comp (.right (.left (.el (.left (.block (k := .tag "b") (r := 0) (by simp [dynTag]) (.here _ _)))))),
    .here _ _, rfl⟩

/-- `{#each xs as x (x)}<div use:a>{#if c}<i use:b></i>{/if}</div>{/each}`, with `xs = [1, 2, 3]` and `c` true in the scope 0,
    `xs = [1]` and `c` false in the scope 1, and `xs = []` in the others. -/
def rows : T Nat Nat := .block (fun s => if s = 0 then [(.item 1, s), (.item 2, s), (.item 3, s)] else if s = 1 then [(.item 1, s)] else [])
  (fun _ => .el false .html "div" (fun _ => noData) [use "a"]
    (.block (fun s => if s = 0 then [(.branch 0, s)] else []) (fun _ => .el false .html "i" (fun _ => noData) [use "b"] .nil)))

/-- What a change tears down: the labels and hosts. -/
def torn (e : Entry Nat) : Option (String × Nat) := match e.ev with
  | .tear u => some (u.label, u.id)
  | _ => none

/-- **Branches of several blocks can be torn down out of document order**: the change to the scope 1 removes the items 2 and 3
    (the elements 2 to 5) before the `<i>` of the first item (the element 1), which the inner block removes and which precedes
    them in the document. So use.order.destroy holds for what one block removes (`use_order_destroy`) and not for all that
    a flush removes. -/
theorem destroy_not_document_order : ((setPage rows 1 (mountPage rows 0)).st.log.filterMap torn) =
      [("b", 3), ("a", 2), ("b", 5), ("a", 4), ("b", 1)] ∧ (mountPage rows 0).n.ids = [0, 1, 2, 3, 4, 5] := by decide

/-- One block removes all three items: the document order. -/
example : ((setPage rows 2 (mountPage rows 0)).st.log.filterMap torn) =
    [("b", 1), ("a", 0), ("b", 3), ("a", 2), ("b", 5), ("a", 4)] := by decide

end SvelteRender.Pkg14ElementDirectives09.Examples
