/-
  Annex D.6 (SvelteRender), work package 16-special-elements-06: the hypotheses of the theorems of `Pkg16SpecialElements06Reqs.lean`
  are satisfiable. Each example is a run of the machine.
-/
import SvelteRender.Pkg16SpecialElements06Shown

namespace SvelteRender.Pkg16SpecialElements06.Ex

open Pkg16SpecialElements06

/-- `<svelte:head><title>b</title><meta name="inner" /></svelte:head>`, a component. -/
def inner : Node := .comp [.head [.title [.txt "b"], .el "inner" []]]

/-- `<svelte:head><title>a{v0}</title><meta name="outer" /></svelte:head>{#if v1 === true}<Inner />{/if}<p></p>`. -/
def page : List Node :=
  [.head [.title [.txt "a", .tag false (.read 0 .ret)], .el "outer" []],
    .block (.read 1 fun v => .ret (if v = .bool true then [0] else [])) fun _ => [inner], .el "p" []]

/-- The state before anything is mounted. -/
def W0 : World := World.init fun n => if n = 1 then .bool true else .undef

/-- The state after a mount. -/
def W1 : World := step W0 (.mount false page)

/-- The state after the mount and the flush that follows. -/
def W2 : World := W1.flush

theorem r0 : Reach W0 := .init _
theorem r1 : Reach W1 := .step r0 _
theorem r2 : Reach W2 := .step r1 .flush

/-- `v1 = false`: the next flush destroys the inner component. -/
def W3 : World := step W2 (.set 1 (.bool false))
theorem r3 : Reach W3 := .step r2 _

/-- The title text of the title element of `page`. -/
def outerT : List Part := [.txt "a", .tag false (.read 0 .ret)]

/-- The title elements of the page: 7 of the outer component, and 13 of the inner one. -/
def t7 (E : Env) : Nat × List Part × Option Rec := (7, outerT, some (record E outerT))
def t13 (E : Env) : Nat × List Part × Option Rec := (13, [.txt "b"], some (record E [.txt "b"]))

theorem titles2 : titlesL W2.roots = [t7 W1.env, t13 W1.env] := rfl

/-- `document.head` has the content of both components, with their anchors, and the `title` element that the assignment made; the target
    has none of it. -/
example : W2.doc.dom.labels (W2.doc.dom.kids 0) = ["outer", "inner", "title"] ∧ W2.doc.dom.labels (W2.doc.dom.kids 1) = ["p"] ∧
    W2.doc.title = "b" ∧ W2.doc.log = [(7, "a"), (13, "b")] := by decide +kernel

/-- `head_only` and `head_before`: two `svelte:head` elements in the page. -/
example : (Slot.seg 4, [5, 4]) ∈ boxesL W2.roots ∧ (Slot.seg 10, [11, 10]) ∈ boxesL W2.roots ∧ 5 ∈ [5, 4] ∧ 4 < 10 := by decide +kernel

/-- `mount_head` and `title_mount`: the content of the head and the title of the server output are not empty. -/
example : (outN W0.env (.comp page)).head = ["outer", "inner"] ∧ (outN W0.env (.comp page)).titles = ["a", "b"] ∧
    serverTitle W0.env (.comp page) = some "b" := by decide +kernel

/-- `flush_destroy`: the flush after `v1 = false` destroys the component instance 9, whose nodes 10 and 11 were in `document.head`;
    `document.title` stays. -/
example : (9, 11) ∈ ownedL W3.roots ∧ 11 ∈ W3.doc.dom.kids 0 ∧ 9 ∉ idsL W3.flush.roots ∧ 11 ∉ W3.flush.doc.dom.kids 0 ∧
    W3.flush.doc.title = "b" := by decide +kernel

/-- `flush_title_kept`: the flush that destroys the title element 13 leaves one that does not have to run. -/
example : ∀ x ∈ titlesL W3.flush.roots, x ∈ titlesL W3.roots ∧ needsRun W3.env x.2.1 x.2.2 = false := by
  have h1 : titlesL W3.flush.roots = [t7 W1.env] := rfl
  have h2 : titlesL W3.roots = [t7 W1.env, t13 W1.env] := rfl
  intro x hx
  rw [h1, List.mem_singleton] at hx
  subst hx
  exact ⟨by rw [h2]; exact .head _, rfl⟩

/-- `destroyed_silent`: the number 13 was taken, and its title element is gone. -/
example : 13 < W3.flush.doc.dom.next ∧ ∀ x ∈ titlesL W3.flush.roots, x.1 ≠ 13 := by
  have h1 : titlesL W3.flush.roots = [t7 W1.env] := rfl
  refine ⟨by decide +kernel, fun x hx => ?_⟩
  rw [h1, List.mem_singleton] at hx; subst hx; decide

/-- `title_updated` and `title_alone`: `v0 = 5` after the inner component is destroyed. -/
def W4 : World := step W3.flush (.set 0 (.num 5))
theorem r4 : Reach W4 := .step (.step r3 .flush) _

example : ∃ x ∈ titlesL W4.flush.roots, (∀ y ∈ titlesL W4.flush.roots, y.1 = x.1) ∧
    lastRun W4.doc.log x.1 ≠ some (titleText W4.env.vals x.2.1) ∧ W4.flush.doc.title = "a5" := by
  have h1 : titlesL W4.flush.roots = [t7 W4.env] := rfl
  refine ⟨t7 W4.env, by rw [h1]; exact .head _, fun y hy => ?_, by decide +kernel, by decide +kernel⟩
  rw [h1, List.mem_singleton] at hy; subst hy; rfl

/-- `title_nullish`: the expression tag of the title element 7 is undefined, between the text and nothing. -/
example : t7 W1.env ∈ titlesL W1.flush.roots ∧ (t7 W1.env).2.1 = [.txt "a"] ++ .tag false (.read 0 .ret) :: [] ∧
    ((Rd.read 0 .ret : Rd Val).eval W1.env.vals).nullish = true :=
  ⟨by show _ ∈ titlesL W2.roots; rw [titles2]; exact .head _, rfl, rfl⟩

/-- `titleText_value`: a value that is not nullish. -/
example : ((Rd.read 0 .ret : Rd Val).eval W4.env.vals).nullish = false := by decide +kernel

/-- `title_unchanged`: operations that change other state, destroy and mount, and set `v0` to the value that it has. -/
example : Quiet (titleReads W1.env.vals (t7 W1.env).2.1) W1.flush
    [.set 1 (.bool false), .flush, .set 0 .undef, .mount false page, .flush, .unmount 2, .flush] := by
  have h : ∀ y, y ∈ titleReads W1.env.vals (t7 W1.env).2.1 → y = 0 := by
    intro y hy
    have : titleReads W1.env.vals (t7 W1.env).2.1 = [0] := rfl
    rw [this, List.mem_singleton] at hy; exact hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro y v e hy <;> cases e
  · cases h _ hy
  · rfl

/-- `first_runs`: all title elements of the state have run, and `v1 = true` makes a new one in the next flush, which runs with the first one. -/
def W5 : World := step (step W4.flush (.set 1 (.bool true))) (.set 0 (.num 6))
example : (∀ x ∈ titlesL W5.roots, x.2.2 ≠ none) ∧ W5.runs.map (·.2) = ["a6", "b"] ∧
    (W5.runs.filter fun l => (lastRun W5.doc.log l.1).isNone).length = 1 := by
  have h1 : titlesL W5.roots = [t7 W4.env] := rfl
  refine ⟨fun x hx => ?_, by decide +kernel, by decide +kernel⟩
  rw [h1, List.mem_singleton] at hx; subst hx; exact fun h => nomatch h

/-- `flush_shows`: the operations between the mount and the last flush destroy the inner component, make a new instance of it, mount and unmount another page. The template gives
    different head content before and after. -/
example : .unmount W0.doc.dom.next ∉ [Op.set 1 (.bool false), .flush, .mount false page, .set 1 (.bool true), .unmount 9] ∧
    (outN (steps W1 [.set 1 (.bool false), .flush]).env (.comp page)).head = ["outer"] ∧
    (outN (steps W1 [.set 1 (.bool false), .flush, .mount false page, .set 1 (.bool true), .unmount 9]).env (.comp page)).head = ["outer", "inner"] := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro h
  simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or, Op.unmount.injEq] at h
  exact absurd h (by decide +kernel)

/-- `first_runs_pending`: two mounts before a flush, in which no block has to change; four title elements have not run. -/
example : staleL (step W1 (.mount false page)).env (step W1 (.mount false page)).roots = 0 ∧
    (pending (step W1 (.mount false page)).roots).length = 4 ∧
    ((step W1 (.mount false page)).roots.map Inst.anchor).Pairwise (· < ·) := by decide +kernel

/-- `title_mount_clean`: the mount of a page in which nothing has to run, with a server title; the flush traverses the tree of the first mount last. -/
example : (steps (step W2 (.mount false page)) [.last 2]).runs.map (·.2) = ["a", "b"] ∧
    (step W2 (.mount false page)).roots.map Inst.anchor = [2, 17] ∧
    (steps (step W2 (.mount false page)) [.last 2]).roots.map Inst.anchor = [17, 2] := by decide +kernel

/-- `<svelte:head>{#if v1 === true}<title>on</title>{/if}<title>last</title></svelte:head>`. -/
def late : List Node :=
  [.head [.block (.read 1 fun v => .ret (if v = .bool true then [0] else [])) fun _ => [.title [.txt "on"]], .title [.txt "last"]]]

/-- The state after a mount of `late` with `v1 = false`, and `v1 = true` before the first flush. -/
def W6 : World := steps (World.init fun _ => .undef) [.mount false late, .set 1 (.bool true)]

/-- **State that changes between a mount and its first flush can change the order**: the title element that the flush instantiates (the greater number) runs when the traversal is at its
    block, so before the one that the mount instantiated. So "the effects first run in the order of instantiation" (svelte-head.title.client-several) holds for the title elements of one
    mount if no block has to change (`first_runs_pending`), and for those that one flush instantiates (`first_runs_new`), and not for both together. The reference does the
    same (test `pending-blocks`). -/
theorem late_order : W6.runs = [(7, "on"), (6, "last")] ∧ pending W6.roots = [6] ∧ W6.flush.doc.title = "last" := by decide +kernel

/-- **Another effect tree that has something to run can be traversed after that of the mount**, which is implementation-defined (sec-resolveroots): then `document.title` is not the title of the server
    output of the component mounted last. So `title_mount` is for a flush that traverses the new tree last, and `title_mount_clean` for a mount in a page with nothing to run. -/
theorem other_tree_last :
    (steps W2 [.set 0 (.num 1), .mount false late, .last 2]).flush.doc.title = "a1" ∧
      serverTitle (steps W2 [.set 0 (.num 1)]).env (.comp late) = some "last" ∧
      (steps W2 [.set 0 (.num 1), .mount false late]).flush.doc.title = "last" := by decide +kernel

end SvelteRender.Pkg16SpecialElements06.Ex
