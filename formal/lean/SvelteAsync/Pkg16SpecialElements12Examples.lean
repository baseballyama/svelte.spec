/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-12: the hypotheses of the theorems can be fulfilled.
-/
import SvelteAsync.Pkg16SpecialElements12Fork
import SvelteAsync.Pkg16SpecialElements12Place

namespace SvelteAsync.Pkg16SpecialElements12.Examples

/-- An expression that shows the state and throws "x" for the state `n`. -/
def f (n : Nat) : Fn Nat Nat String := ⟨id, fun v => if v = n then .error "x" else .ok v⟩

/-- `transformError` adds "!"; it throws for "t" and returns a thenable for "w". -/
def cfg : Cfg Nat String :=
  ⟨fun x env => (env, if x = "t" then .throw "T" else if x = "w" then .wait else .val (x ++ "!")), "TypeError"⟩

/-- A boundary whose `onerror` does `g`, around an expression that throws for 1; with snippet 0, if `failed` is it. -/
def bnd (g : String → Nat → Nat × Bool × Option String) (failed : PV) (sn : T Nat Nat String) (k : T Nat Nat String) : T Nat Nat String :=
  .bnd ⟨fun _ => .fn "h" g, fun _ => failed⟩ (fun _ => sn) k .nil

def good : String → Nat → Nat × Bool × Option String := fun _ env => (env, false, none)
def bad : String → Nat → Nat × Bool × Option String := fun _ env => (env, false, some "y")
def gone : String → Nat → Nat × Bool × Option String := fun _ env => (env, true, none)

/-- The page after the exception, with the task in the queue. -/
def page (t : T Nat Nat String) : Page Nat Nat String := (mount 0 t).run cfg [.write fun _ => 1, .pass]

theorem page_safe (t : T Nat Nat String) : Safe cfg (page t) := .step .pass (.step (.write fun _ => 1) (.mount 0 t) trivial) trivial

def ok : T Nat Nat String := bnd good (.snip 0) (.err .nil) (.text (f 1) .nil)
def thr : T Nat Nat String := bnd good (.snip 0) (.elem "p" .nil .nil) (bnd bad (.snip 0) (.err .nil) (.text (f 1) .nil))

/-- `onerror_called`, `failed_rendered`, `content_gone`, `queued_handled`, `not_during_throw`: the boundary has a task, `onerror` is a
    function, and the snippet is created without an exception. -/
example : (page ok).st.queue = [⟨2, 0, "x", .snip 0⟩] := rfl
example : Mid cfg (page ok) ⟨2, 0, "x", .snip 0⟩ .task "x!" ((page ok).popped ⟨2, 0, "x", .snip 0⟩ [] 1) := .val rfl (by decide) rfl
example : ∃ d, look 0 (page ok).root [] = some d ∧ d.p.onerror 1 = .fn "h" good := ⟨_, rfl, rfl⟩
example : ((page ok).step cfg .task).root.dom = [.err 4 ("x!", 3)] := rfl
example : ((page ok).step cfg .task).st.log =
    [.took ⟨2, 0, "x", .snip 0⟩, .trans 2 "x", .onerror 2 0 "h" "x!" 3 [], .shown 2 0 ("x!", 3) 0] := rfl

/-- `flush_handles`: the flush comes to its end. -/
example : ((page ok).flush cfg true 5).2 = true := rfl

/-- `onerror_throws` with a boundary around the boundary: it takes the exception. -/
example : ((page thr).step cfg .task).st.log =
    [.took ⟨3, 1, "x", .snip 0⟩, .trans 3 "x", .onerror 3 1 "h" "x!" 4 [], .raised 3 "y", .took ⟨5, 0, "y", .snip 0⟩] := rfl

/-- `onerror_unmounts`. -/
example : ((page (bnd gone (.snip 0) (.err .nil) (.text (f 1) .nil))).step cfg .task).root = .nil := rfl

/-- `nothing_rendered`: `failed` is falsy. -/
example : ((page (bnd good .falsy .nil (.text (f 1) .nil))).step cfg .task).st.log =
    [.took ⟨2, 0, "x", .falsy⟩, .trans 2 "x", .onerror 2 0 "h" "x!" 3 [], .empty 2] := rfl

/-- `failed_throws`: creating the snippet throws. -/
example : ((page (bnd good (.snip 0) (.text (f 1) .nil) (.text (f 1) .nil))).step cfg .task).st.log =
    [.took ⟨2, 0, "x", .snip 0⟩, .trans 2 "x", .onerror 2 0 "h" "x!" 3 [], .raised 2 "x", .escaped "x"] := rfl

def g (x : String) : Fn Nat Nat String := ⟨id, fun v => if v = 1 then .error x else .ok v⟩

/-- `transform_throws`. -/
example : cfg.tf "t" 1 = (1, .throw "T") ∧ (page (bnd good .falsy .nil (.text (g "t") .nil))).st.queue = [⟨2, 0, "t", .falsy⟩] := ⟨rfl, rfl⟩

/-- `transform_rejects`, `destroyed`: a task that waits for its thenable; then the component is unmounted. -/
def waits : Page Nat Nat String := (page (bnd good .falsy .nil (.text (g "w") .nil))).step cfg .task

example : waits.waiting = [⟨2, 0, "w", .falsy⟩] ∧ waits.root.bids = [0] := ⟨rfl, rfl⟩
example : (waits.step cfg .unmount).root.bids = [] ∧ (waits.step cfg .unmount).st.log = [.took ⟨2, 0, "w", .falsy⟩, .trans 2 "w"] := ⟨rfl, rfl⟩

/-- `update_takes` for an exception in the failed snippet (`svelte-boundary.failed-effect-error`): the expression in it throws for the state 2; the boundary takes the exception
    again, and shows a new instance of the snippet, after a second call of `onerror`. -/
example : (((page (bnd good (.snip 0) (.ife (fun e => if e = 2 then .error "z" else .ok true) (.err .nil) .nil) (.text (f 1) .nil))).run cfg
      [.task, .write fun _ => 2, .pass]).st.log) =
    [.took ⟨2, 0, "x", .snip 0⟩, .trans 2 "x", .onerror 2 0 "h" "x!" 3 [], .shown 2 0 ("x!", 3) 0, .took ⟨5, 0, "z", .snip 0⟩] := rfl

/-- `content_removed`: the content has the nodes 1 and 2; after the step that takes the exception, and after the failed snippet is rendered, neither is in the document. -/
def nodes : Page Nat Nat String := (mount 0 (bnd good (.snip 0) (.err .nil) (.lit "a" (.text (f 1) .nil)))).step cfg (.write fun _ => 1)

example : DN.ids.go nodes.root.dom = [1, 2] ∧ nodes.st.log = [] := ⟨rfl, rfl⟩
example : (nodes.step cfg .pass).st.log = [.took ⟨3, 0, "x", .snip 0⟩] ∧ (nodes.step cfg .pass).root.dom = [] := ⟨rfl, rfl⟩
example : DN.ids.go ((nodes.step cfg .pass).run cfg [.task]).root.dom = [5] := rfl

/-- `onerror_called_any`, `failed_rendered_any`, `place_fresh`: a run that is not one of `Safe`. The failed snippet throws for the state 2, the thenable for "w" is pending,
    and the reset function 3 of the first exception is called: the document has the new node 6, newer than the task 5, when `onerror` is called, and the snippet comes after it. -/
def crossed : Page Nat Nat String := (page (bnd good (.snip 0) (.ife (fun e => if e = 2 then .error "w" else .ok true) (.lit "s" .nil) .nil) (.text (f 1) .nil))).run cfg
  [.task, .write fun _ => 2, .pass, .task, .write fun _ => 0, .reset 3]

example : crossed.waiting = [⟨5, 0, "w", .snip 0⟩] ∧ crossed.root.dom = [.val 6 0] := ⟨rfl, rfl⟩
example : ((crossed.step cfg (.settle 5 (.ok "W"))).st.log.drop crossed.st.log.length) =
    [.settled 5 (.ok "W"), .onerror 5 0 "h" "W" 7 [.val 6 0], .shown 5 0 ("W", 7) 0] := rfl
example : (crossed.step cfg (.settle 5 (.ok "W"))).root.dom = [.val 6 0, .lit 8 "s"] := rfl

/-- `failed_junk`. -/
example : ((page (bnd good .junk .nil (.text (f 1) .nil))).step cfg .task).st.log =
    [.took ⟨2, 0, "x", .junk⟩, .trans 2 "x", .onerror 2 0 "h" "x!" 3 [], .raised 2 "TypeError", .escaped "TypeError"] := rfl

/-- `onerror_unmounts_throws`: nothing escapes. -/
example : ((page (bnd (fun _ env => (env, true, some "y")) (.snip 0) (.err .nil) (.text (f 1) .nil))).step cfg .task).st.log =
    [.took ⟨2, 0, "x", .snip 0⟩, .trans 2 "x", .onerror 2 0 "h" "x!" 3 [], .raised 2 "y"] := rfl

/-- `commit_handles`: a fork that keeps an exception. -/
def forked : Page Nat Nat String := (mount 0 (bnd good .falsy .nil (.ife (fun e => if e = 1 then .error "x" else .ok true) (.lit "a" .nil) .nil))).step cfg (.fork fun _ => 1)

example : (forked.forks.map (Option.map (·.errs))) = [some [(0, "x")]] ∧ forked.st.log = [] := ⟨rfl, rfl⟩
example : (forked.step cfg (.commit 0)).st.log = [.took ⟨2, 0, "x", .falsy⟩] ∧ ((forked.step cfg (.discard 0)).step cfg (.commit 0)).st.log = [] := ⟨rfl, rfl⟩

/-- `scan_complete`, `fork_commit`: a boundary in an element, after another node; other steps come between the fork and the commit. -/
def inside : Page Nat Nat String := mount 0 (.lit "a" (.elem "p" (bnd good .falsy .nil (.ife (fun e => if e = 1 then .error "x" else .ok true) (.lit "b" .nil) .nil)) .nil))

example : Visits 1 2 inside.root := .inl (.inl rfl)
example : ∃ d, look 2 inside.root [] = some d ∧ d.p.able 1 = true ∧ (scan 1 d.k).2 = some "x" := ⟨_, rfl, rfl, rfl⟩
example : ((inside.run cfg [.fork fun _ => 1, .write fun _ => 5, .pass, .commit 0]).st.log) = [.took ⟨4, 2, "x", .falsy⟩] := rfl

example : Safe cfg (forked.step cfg (.commit 0)) := .step _ (.step _ (.mount _ _) trivial) (by
  intro f _ q _ hm
  exact absurd hm (by simp [Page.busy, forked, mount, bnd, mk, Page.step, St.next]))

end SvelteAsync.Pkg16SpecialElements12.Examples
