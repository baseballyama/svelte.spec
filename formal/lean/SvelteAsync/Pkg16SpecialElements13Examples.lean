/-
  Annex D.9 (SvelteAsync), work package 16-special-elements-13: the hypotheses of the theorems can be fulfilled, and what the calls do on small pages.
-/
import SvelteAsync.Pkg16SpecialElements13Reqs

namespace SvelteAsync.Pkg16SpecialElements13.Examples

open Pkg16SpecialElements12 hiding Task mount Reach

/-- An expression that shows the state and throws "x" for the state `n`. -/
def f (n : Nat) : Fn Nat Nat String := ⟨id, fun v => if v = n then .error "x" else .ok v⟩

/-- The functions: "h" returns; "bad" throws; "own" calls its reset function and does not catch the exception; "own2" catches it, and calls it again;
    "gone" unmounts the component and then calls it. The teardown function of a run with the value 7 calls reset function 3. -/
def cfg : Prg Nat Nat String where
  tf := noTransform
  te := "TypeError"
  re := "reset!"
  body := fun h _ r =>
    if h = "bad" then .throw () "y"
    else if h = "own" then .reset r fun e => match e with | some y => .throw () y | none => .set 9 .ret
    else if h = "own2" then .reset r fun _ => .reset r fun _ => .ret
    else if h = "gone" then .unmount () (.reset r fun _ => .ret)
    else .ret
  tear := fun v => if v = 7 then .reset 3 fun _ => .ret else .ret

/-- A boundary with `onerror` `h` and the snippet `sn` around an expression that throws for 1. -/
def bnd (h : String) (sn : T Nat Nat String) : T Nat Nat String := .bnd ⟨fun _ => .fn h fun _ e => (e, false, none), fun _ => .snip 0⟩ (fun _ => sn) (.text (f 1) .nil) .nil

/-- The component after the exception of an update, with the boundary task in the queue. -/
def page (h : String) (sn : T Nat Nat String) : Pg Nat Nat String := (mount 0 (bnd h sn)).run cfg [.base (.write fun _ => 1), .base .pass]

theorem page_reach (h : String) (sn : T Nat Nat String) : Reach cfg (page h sn) := ⟨0, bnd h sn, _, .inl rfl⟩

/-- A snippet that shows its arguments, with an effect whose teardown function calls reset function 3. -/
def shows : T Nat Nat String := .err (.eff true ⟨fun _ => 0, fun _ => .ok 7⟩ .nil)

/-- What the calls did. -/
def did (P : Pg Nat Nat String) : List (Nat × String) :=
  P.calls.map fun c => (c.r, match c.out with | .ignored => "ignored" | .warned => "warned" | .threw => "threw" | .created none => "created" | .created (some y) => y)

/-- The page with the failed snippet, and the state 2. -/
def failed : Pg Nat Nat String := (page "h" shows).run cfg [.task, .base (.write fun _ => 2)]

/-- `task_calls`, `onerror_calls`: a boundary task whose boundary exists, with a function as `onerror`. -/
example : (page "h" shows).pg.st.queue = [⟨2, 0, "x", .snip 0⟩] ∧ (look 0 (page "h" shows).pg.root []).isSome ∧ cfg.tf "x" 1 = (1, .val "x") := ⟨rfl, rfl, rfl⟩

/-- `split_parts`: the boundary shows the failed snippet and nothing else. -/
example : (look 0 failed.pg.root []).map (·.m) = some (.failed ("x", 3)) ∧ failed.keep = [(3, 0)] := ⟨rfl, rfl⟩

/-- `reset_creates`: the function 3 of boundary 0 has not been called; the content is created without an exception. The node 4 of the snippet is replaced by the new node 6;
    the teardown function that runs calls 3 again, which only warns. -/
example : (3, 0) ∈ failed.pg.resets ∧ failed.pg.used = [] ∧ failed.pg.root.dom = [.err 4 ("x", 3)] := ⟨List.mem_singleton_self _, rfl, rfl⟩
example : (failed.step cfg (.call 3)).pg.root.dom = [.val 6 2] ∧ did (failed.run cfg [.call 3, .tear]) = [(3, "created"), (3, "warned")] := ⟨rfl, rfl⟩

/-- `reset_again`: the content throws again; the new task calls `onerror` with a new function, 7. -/
example : (failed.run cfg [.base (.write fun _ => 1), .call 3]).pg.st.queue = [⟨6, 0, "x", .snip 0⟩] ∧
    ((failed.run cfg [.base (.write fun _ => 1), .call 3, .task]).pg.resets) = [(7, 0), (3, 0)] := ⟨rfl, rfl⟩

/-- `reset_unable`: `failed` is falsy and there is no `onerror` when the state is 3; the content throws for this state. -/
def unable : Pg Nat Nat String :=
  (mount 1 (.bnd ⟨fun e => if e = 3 then .nullish else .fn "h" fun _ e => (e, false, none), fun _ => .falsy⟩ (fun _ => .nil)
    (.ife (fun e => if e = 0 then .ok true else .error "z") .nil .nil) .nil)).run cfg [.task, .base (.write fun _ => 3)]

example : did (unable.step cfg (.call 2)) = [(2, "z")] ∧ (unable.pg.resets = [(2, 0)]) := ⟨rfl, rfl⟩

/-- `reset_noop`: two more calls. -/
example : did (failed.run cfg [.call 3, .tear, .call 3, .call 3]) = [(3, "created"), (3, "warned"), (3, "warned"), (3, "warned")] := rfl

/-- `onerror_reset`, `onerror_reset_uncaught`: the exception leaves the operation, and the state is not written; "own2" catches it, and the snippet is rendered. -/
example : did ((page "own" shows).step cfg .task) = [(3, "threw")] ∧ ((page "own" shows).step cfg .task).pg.root.dom = [] ∧
    ((page "own" shows).step cfg .task).pg.env = 1 := ⟨rfl, rfl, rfl⟩
example : (((page "own" shows).step cfg .task).pg.st.log.getLast?.bind esc) = some "reset!" := rfl
example : did ((page "own2" shows).step cfg .task) = [(3, "threw"), (3, "warned")] ∧ ((page "own2" shows).step cfg .task).pg.root.dom = [.err 4 ("x", 3)] := ⟨rfl, rfl⟩

/-- `after_onerror_threw`: the function that the call received creates the content later. -/
def popped (h : String) : Pg Nat Nat String := { page h shows with pg := (page h shows).pg.popped ⟨2, 0, "x", .snip 0⟩ [] 1 }
example : Fails cfg (page "bad" shows) ⟨2, 0, "x", .snip 0⟩ .task "x" (popped "bad") := .task rfl (List.mem_singleton_self _) rfl
example : ((popped "bad").calling ⟨2, 0, "x", .snip 0⟩ "x" "bad").during cfg 3 (cfg.body "bad" "x" 3) = ((popped "bad").calling ⟨2, 0, "x", .snip 0⟩ "x" "bad", some "y") := rfl
example : did ((page "bad" shows).run cfg [.task, .base (.write fun _ => 2), .call 3]) = [(3, "created")] ∧
    ((page "bad" shows).run cfg [.task, .base (.write fun _ => 2), .call 3]).pg.root.dom = [.val 4 2] := ⟨rfl, rfl⟩

/-- `step_destroys`, `teardown_reset`, `reset_destroyed`, `destroyed_calls`: `unmount` destroys the boundary; the teardown function of the snippet runs while it is being destroyed, and calls 3. -/
example : (failed.step cfg (.base .unmount)).life 0 = .dying ∧ (failed.step cfg (.base .unmount)).pending.isSome = true ∧
    (failed.run cfg [.base .unmount, .tear]).life 0 = .dead := ⟨rfl, rfl, rfl⟩
example : did (failed.run cfg [.base .unmount, .tear, .call 3]) = [(3, "ignored"), (3, "ignored")] := rfl
example : did ((page "gone" shows).step cfg .task) = [(3, "ignored")] := rfl

/-- `hydrate_failed_reset`: the server rendered the failed snippet of boundary 0 with "v"; the node 2 is that of the server. -/
def hydrated : Pg Nat Nat String := hydrate (fun b => if b = 0 then some "v" else none) 0 (bnd "h" shows)

example : hydrated.pg.root.dom = [.err 2 ("v", 1)] ∧ hydrated.pg.resets = [(1, 0)] ∧ hydrated.hyds = [(0, "v", 1)] := ⟨rfl, rfl, rfl⟩
example : (look 0 (hydrated.run cfg [.hyd]).pg.root []).map (·.m) = some (.failed ("v", 1)) ∧ (hydrated.run cfg [.hyd]).pg.used = [] := ⟨rfl, rfl⟩
example : did (hydrated.run cfg [.hyd, .call 1]) = [(1, "created")] ∧ (hydrated.run cfg [.hyd, .call 1]).pg.root.dom = [.val 4 0] := ⟨rfl, rfl⟩

/-- `hyd_calls`: in the microtask, "own" calls the reset function of the snippet, which throws; the exception leaves the microtask. After "bad" threw, the function creates the content. -/
def hydratedAs (h : String) : Pg Nat Nat String := hydrate (fun b => if b = 0 then some "v" else none) 0 (bnd h shows)
example : did ((hydratedAs "own").run cfg [.hyd]) = [(1, "threw")] ∧ (((hydratedAs "own").run cfg [.hyd]).pg.st.log.getLast?.bind esc) = some "reset!" ∧
    ((hydratedAs "own").run cfg [.hyd]).pg.root.dom = [.err 2 ("v", 1)] := ⟨rfl, rfl, rfl⟩
example : did ((hydratedAs "bad").run cfg [.hyd, .call 1]) = [(1, "created")] := rfl

/-- `transformError` returns a thenable for the exception "s" of the failed snippet `slow`, which throws for the state 5. -/
def later : Prg Nat Nat String := { cfg with tf := fun x e => (e, if x = "s" then .wait else .val x) }
def slow : T Nat Nat String := .text ⟨id, fun v => if v = 5 then .error "s" else .ok v⟩ .nil

/-- The snippet threw, and the task with number 6 waits; the first reset function, 3, created the content in the state 2. -/
def during : Pg Nat Nat String :=
  (mount 0 (bnd "h" slow)).run later [.base (.write fun _ => 1), .base .pass, .task, .base (.write fun _ => 5), .base .pass, .task, .base (.write fun _ => 2), .call 3]

/-- `Fails.settle`. -/
example : during.pg.waiting.find? (·.n == 5) = some ⟨5, 0, "s", .snip 0⟩ ∧ during.pg.root.dom = [.val 6 2] := ⟨rfl, rfl⟩

/-- `display_split`, `reset_creates` with a part that stays: the snippet, node 8, is rendered after the content, node 6; its reset function, 7, removes the snippet only, and creates the content after the one that is there. -/
example : (during.run later [.settle 5 (.ok "v")]).pg.root.dom = [.val 6 2, .val 8 2] ∧ (during.run later [.settle 5 (.ok "v")]).keep = [(3, 0), (7, 1)] ∧
    (during.run later [.settle 5 (.ok "v"), .call 7]).pg.root.dom = [.val 6 2, .val 9 2] := ⟨rfl, rfl, rfl⟩

end SvelteAsync.Pkg16SpecialElements13.Examples
