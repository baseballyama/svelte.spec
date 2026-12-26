/-
  Annex D.6 (SvelteRender), package 15-components-07: programs that satisfy the hypotheses of the theorems,
  executed by the kernel, and what the results are in each case.
-/
import SvelteRender.Pkg15Components07Places

namespace SvelteRender.Pkg15Components07

open SvelteRender.Pkg15Components06 (Lit Val Out lastSet chain)

/-- The keys "a" and "b", and the Number `n` as a value. -/
def ka : Lit := .str [97]
def kb : Lit := .str [98]
def num (n : Int) : Lit := .num (.fin n)

/-- The first state from `s` on that satisfies `p`, within `n` steps. -/
def next (cfg : Cfg) (p : St → Bool) : Nat → St → St
  | 0, s => s
  | n + 1, s => if p s then s else next cfg p n (step cfg s)

theorem next_later (cfg : Cfg) (p : St → Bool) : ∀ (n : Nat) {s t : St}, Later cfg s t → Later cfg s (next cfg p n t)
  | 0, _, _, h => h
  | n + 1, _, t, h => by
    simp only [next]
    split
    · exact h
    · exact next_later cfg p n (.step h)

theorem next_reach (cfg : Cfg) (p : St → Bool) (n : Nat) {s : St} (h : Reach cfg s) : Reach cfg (next cfg p n s) :=
  (next_later cfg p n .refl).reach h

/-- The next statement satisfies `p`. -/
def top (p : Stmt → Bool) (s : St) : Bool := match s.code with | .stmt a _ :: _ => p a | _ => false

/-- The next statement is the call with the label `l`. -/
def calls (l : Nat) : St → Bool := top fun
  | .read m _ | .set m _ _ | .hook m _ _ => m == l
  | _ => false

/-- The next statement is a `mount` call. -/
def mounts : St → Bool := top fun | .mount .. => true | _ => false

/-! ## Reactions -/

/-- A component that sets "a", with an effect that reads a state and "a", and a handler that changes the
    state (context.in-reaction). -/
def app : List Stmt := [.mount none true
  [.set 0 ka (num 1), .effect .user [.state 0, .read 1 (.get ka)], .handler [.inc 0, .read 2 (.get ka)]] []]

/-- The effect runs again after each event, and reads the context of its component every time; the handler
    has no current component context (context.in-reaction, context.outside). -/
example : (play {} 100 [.run app, .click 0, .click 0]).log =
    [(0, .val (num 1).val), (1, .val (num 1).val), (2, .err "lifecycle_outside_component"),
      (1, .val (num 1).val), (2, .err "lifecycle_outside_component"), (1, .val (num 1).val)] := by decide +kernel

/-- The state before the step that creates the effect. -/
def s1 : St := next {} (fun s => act s.code = some (.init 1) && s.rs.length < (step {} s).rs.length) 50 (dispatch {} (.run app))
/-- The state after the mount and its flush. -/
def s2 : St := next {} (·.code.isEmpty) 100 (step {} s1)
/-- The second run of the effect, after the event. -/
def s3 : St := next {} (calls 1) 50 (dispatch s2 (.click 0))

theorem s1_reach : Reach {} s1 := next_reach _ _ _ (.event _ .init rfl)
theorem s3_later : Later {} (step {} s1) s3 :=
  next_later _ _ _ (.event _ (next_later _ _ _ .refl) (List.isEmpty_iff.mp (by decide +kernel)))

/-- The hypotheses of `reaction_context` and `in_reaction` hold for the second run of the effect 1. -/
example : s1.x.cur = some 1 ∧ s1.rs.length ≤ 1 ∧ 1 < (step {} s1).rs.length ∧ act s3.code = some (.react 1) ∧
    calls 1 s3 = true ∧ plain s3.code = true ∧ s3.log.length = 3 := by decide +kernel
example : Settled s3.x s3.born 1 := by unfold Settled; decide +kernel

/-- **`Settled` is needed**: a parent mounts a tree whose root instance calls `getContext`, and then sets a new
    value. The effect of this instance, whose map exists already, reads the old value; whether it does is
    implementation-defined. -/
def late : List Stmt := [.mount none true
  [.set 0 ka (num 1), .mount none true [.read 1 (.get ka), .effect .user [.read 2 (.get ka)]] [], .set 3 ka (num 2)] []]

example : (play {} 100 [.run late]).log =
    [(0, .val (num 1).val), (1, .val (num 1).val), (3, .val (num 2).val), (2, .val (num 1).val)] := by decide +kernel
example : let s := play {} 100 [.run late]
    ¬ Settled s.x s.born 3 := by unfold Settled; decide +kernel

/-- **`Settled` excludes no more than that**: when no instance of the tree has called a context function before
    the parent sets the new value, their effects read it, in the root instance and below it. -/
def late2 : List Stmt := [.mount none true [.set 0 ka (num 1),
  .mount none true [.effect .user [.read 1 (.get ka)]] [.comp true [.effect .user [.read 2 (.get ka)]] [] []],
  .set 3 ka (num 2)] []]

example : (play {} 100 [.run late2]).log =
    [(0, .val (num 1).val), (3, .val (num 2).val), (2, .val (num 2).val), (1, .val (num 2).val)] := by decide +kernel
example : let s := play {} 100 [.run late2]
    chain s.x.recs 4 = [4, 3, 2, 1, 0] ∧ Settled s.x s.born 4 := by unfold Settled; decide +kernel

/-- The hypotheses of `effect_context` hold for the `$effect` of the script of the root instance of the tree,
    while the initialization of the outer component is on the control stack as well; those of `reaction_reads`
    hold for its run. -/
def e1 : St := next {} (top fun | .effect .user _ => true | _ => false) 100 (dispatch {} (.run late2))
example : top (fun | .effect .user _ => true | _ => false) e1 = true ∧ e1.x.cur = some 3 ∧ e1.run = none ∧
    (inits e1.code) = [3, 2, 1, 0] ∧ (next {} (·.code.isEmpty) 200 (step {} e1)).inited[3]? = some true := by
  decide +kernel
def e2 : St := next {} (calls 1) 200 e1
example : ∃ r, act e2.code = some (.react r) ∧ (e2.rs[r]?.map (·.ctx)) = some (some 3) ∧ calls 1 e2 = true :=
  ⟨3, by decide +kernel⟩

/-- A derived that another component reads first uses the context of its own component, also when it is
    evaluated again (context.in-reaction). -/
example : (play {} 200 [.run [.mount none true [.set 0 ka (num 1), .derived 0 [.state 0, .read 1 (.get ka)],
      .handler [.inc 0, .use 0]] [.comp true [.set 2 ka (num 2), .use 0, .read 3 (.get ka)] [] []]], .click 0]).log =
    [(0, .val (num 1).val), (2, .val (num 2).val), (1, .val (num 1).val), (3, .val (num 2).val),
      (1, .val (num 1).val)] := by decide +kernel

/-! ## Snippets -/

/-- The outer component sets "a" to 1 and passes an expression as the content of a component that sets "a"
    to 2 and renders it (context.snippet-content). -/
def snip : List Stmt := [.mount none true [.set 0 ka (num 1), .handler [.inc 0]]
  [.comp true [.set 1 ka (num 2)] [.render] [.effect .text [.state 0, .read 2 (.get ka)]]]]

/-- The expression reads 2, the value of the component that renders the content, not 1, at first and when it
    is evaluated again. -/
example : (play {} 200 [.run snip, .click 0]).log =
    [(0, .val (num 1).val), (1, .val (num 2).val), (2, .val (num 2).val), (2, .val (num 2).val)] := by decide +kernel

/-- The hypotheses of `render_snippet`, `snippet_content` and `snippet_expression`: the statement of the snippet
    has the context 2 of the component that renders it as its `host`. -/
def s4 : St := next {} (top fun | .effect .text _ => true | _ => false) 100 (dispatch {} (.run snip))
example : Reach {} s4 := next_reach _ _ _ (.event _ .init rfl)
example : (match s4.code with | .stmt (.effect .text _) e :: _ => e.host | _ => none) = some 2 ∧ s4.x.cur = some 2 ∧
    s4.rs.length = 1 ∧ act (next {} (calls 2) 50 (step {} s4)).code = some (.react 1) := by decide +kernel

/-- During server rendering the content reads the context of the component that renders it as well, and a derived
    that it reads that of the component that declares it (`snippet_read`, `derived_context`). -/
example : (play { server := true } 300 [.run [.comp true [.set 0 ka (num 1), .derived 0 [.read 3 (.get ka)]]
      [.comp true [.set 1 ka (num 2)] [.render] [.effect .text [.read 2 (.get ka), .use 0]]] []]]).log =
    [(0, .val (num 1).val), (1, .val (num 2).val), (2, .val (num 2).val), (3, .val (num 1).val)] := by decide +kernel

/-! ## Async mode -/

/-- `setContext` during the initialization, in an effect, in a derived, and after an `await`, in async mode
    (context.set.after-init). -/
def late' : List Stmt := [.mount none true [.set 0 ka (num 1), .call [.set 1 kb (num 1)], .effect .user [.set 2 ka (num 2)],
  .derived 0 [.set 3 ka (num 3)], .use 0, .await, .set 4 ka (num 4), .read 5 (.get ka)] []]

example : (play { async := true } 200 [.run late', .resume]).log =
    [(0, .val (num 1).val), (1, .val (num 1).val), (3, .err "set_context_after_init"),
      (2, .err "set_context_after_init"), (4, .err "set_context_after_init"), (5, .val (num 1).val)] := by decide +kernel

/-- Without async mode the call in an effect sets the entry (`set_sync`). -/
example : (play {} 200 [.run [.mount none true [.effect .user [.set 2 ka (num 2), .read 3 (.get ka)]] []]]).log =
    [(2, .val (num 2).val), (3, .val (num 2).val)] := by decide +kernel

/-- The hypotheses of `set_during_init` and of both cases of `set_after_init`. -/
def s5 : St := next ⟨false, true⟩ (calls 1) 50 (dispatch {} (.run late'))
def s6 : St := next ⟨false, true⟩ (calls 2) 100 s5
def s7 : St := next ⟨false, true⟩ (calls 4) 100 (dispatch (next ⟨false, true⟩ (·.code.isEmpty) 100 s6) .resume)
example : calls 1 s5 ∧ act s5.code = some (.init 1) := by decide +kernel
example : calls 2 s6 ∧ act s6.code = some (.react 2) ∧ plain s6.code ∧ s6.x.cur = some 1 := by decide +kernel
example : calls 4 s7 ∧ act s7.code = some (.resumed 1) := by decide +kernel

/-! ## Lifecycle functions -/

/-- Lifecycle functions in an event handler (lifecycle.outside), directly and through a function of another
    module; `onMount` during the initialization of a component that the handler mounts works. -/
def outer : List Stmt := [.mount none true [.handler [.hook 0 .onMount [.say 9], .call [.hook 1 .onDestroy [.say 9]],
  .mount none false [.hook 2 .onMount [.say 3], .hook 4 .afterUpdate [.say 5]] [], .hook 6 .beforeUpdate [.say 9],
  .hook 7 .afterUpdate [.say 9]]] []]

example : (play {} 200 [.run outer, .click 0]).log =
    [(0, .err "lifecycle_outside_component"), (1, .err "lifecycle_outside_component"), (2, .val .undef), (4, .val .undef),
      (6, .err "lifecycle_outside_component"), (7, .err "lifecycle_outside_component"), (3, .val .undef),
      (5, .val .undef)] := by decide +kernel

/-- The hypotheses of `lifecycle_outside`, after the handler has mounted a component. -/
def s8 : St := next {} (calls 6) 100 (dispatch (play {} 100 [.run outer]) (.click 0))
example : calls 6 s8 ∧ act s8.code = none := by decide +kernel

/-- `beforeUpdate` in a runes mode component, through a function of another module, and in a legacy child of
    it (lifecycle.legacy-only). On the server the calls do nothing. -/
def update : Stmt := .comp true [.call [.hook 0 .beforeUpdate [.say 1]], .hook 2 .afterUpdate [.say 3]]
  [.comp false [.hook 4 .beforeUpdate [.say 5], .hook 6 .afterUpdate [.say 7]] [] []] []

example : (play {} 200 [.run [.mount none true [] [update]]]).log =
    [(0, .err "lifecycle_legacy_only"), (2, .err "lifecycle_legacy_only"), (4, .val .undef), (6, .val .undef),
      (5, .val .undef), (7, .val .undef)] := by decide +kernel
example : (play { server := true } 200 [.run [update]]).log =
    [(0, .val .undef), (2, .val .undef), (4, .val .undef), (6, .val .undef)] := by decide +kernel

/-- The hypotheses of `legacy_only_init`: `s9` is before the instantiation, and `s10` a call in it. -/
def s9 : St := next {} (top fun | .comp true (_ :: _) _ _ => true | _ => false) 50
  (dispatch {} (.run [.mount none true [] [update]]))
def s10 : St := next {} (calls 0) 50 (step {} s9)
example : top (fun | .comp true (_ :: _) _ _ => true | _ => false) s9 ∧ calls 0 s10 ∧
    act s10.code = some (.init s9.x.recs.length) := by decide +kernel

/-- A child in an `if` block calls `onDestroy` and `onMount` through functions of other modules, and so does its
    parent. When the block destroys the child, the destruction callback of the child runs and not that of
    the parent (lifecycle.during-init). -/
def nested : List Stmt := [.mount none true [.set 0 ka (num 1), .call [.hook 1 .onDestroy [.say 2]], .handler [.inc 0]]
  [.effect .block [.guard 0 false [.comp true [.set 3 ka (num 2), .call [.call [.hook 4 .onDestroy [.say 5]],
    .hook 6 .onMount [.read 7 (.get ka)]]] [] []]]]]

example : (play {} 300 [.run nested, .click 0]).log =
    [(0, .val (num 1).val), (1, .val .undef), (3, .val (num 2).val), (4, .val .undef), (6, .val .undef),
      (7, .val (num 2).val), (5, .val .undef)] := by decide +kernel

/-- The hypotheses of `during_init` hold for the call 4 two functions deep, and its conclusion is not empty: the
    child is initialized at the end. -/
def s11 : St := next {} (calls 4) 100 (dispatch {} (.run nested))
example : calls 4 s11 ∧ act s11.code = some (.init 2) ∧
    (next {} (·.code.isEmpty) 200 (step {} s11)).inited[2]? = some true := by decide +kernel

/-- `onMount` and `onDestroy` called during the initialization by a derived that the script reads and by an
    expression of the template, in a runes mode and in a legacy component (lifecycle.during-init): the calls
    succeed, the callbacks run with the context of the component, and the destruction callbacks run when the
    block destroys the component. -/
def reacts : List Stmt := [.mount none true [.set 0 ka (num 1), .handler [.inc 0]]
  [.effect .block [.guard 0 false
    [.comp true [.set 1 ka (num 2), .derived 0 [.hook 2 .onMount [.read 3 (.get ka)]], .use 0]
        [.effect .text [.hook 4 .onMount [.read 5 (.get ka)], .call [.hook 6 .onDestroy [.say 7]]]] [],
      .comp false [.set 8 ka (num 3)] [.effect .text [.hook 9 .onMount [.read 10 (.get ka), .teardown [.say 11]]]] []]]]]

example : (play {} 300 [.run reacts, .click 0]).log =
    [(0, .val (num 1).val), (1, .val (num 2).val), (2, .val .undef), (4, .val .undef), (6, .val .undef),
      (8, .val (num 3).val), (9, .val .undef), (3, .val (num 2).val), (5, .val (num 2).val), (10, .val (num 3).val),
      (7, .val .undef), (11, .val .undef)] := by decide +kernel

/-- The hypotheses of `during_init_anywhere` and `hook_in_reaction` for the calls 2 (a derived), 6 (an expression,
    through a function of another module) and 9 (a legacy component). -/
def h1 : St := next {} (calls 2) 200 (dispatch {} (.run reacts))
def h2 : St := next {} (calls 6) 200 h1
def h3 : St := next {} (calls 9) 200 h2
example : calls 2 h1 ∧ 2 ∈ inits h1.code ∧ h1.x.cur = some 2 ∧ act h1.code = some (.react 3) ∧ plain h1.code ∧
    h1.runes[2]? = some true := by decide +kernel
example : calls 6 h2 ∧ 2 ∈ inits h2.code ∧ h2.x.cur = some 2 ∧ act h2.code = some (.react 5) ∧ plain h2.code := by
  decide +kernel
example : calls 9 h3 ∧ 3 ∈ inits h3.code ∧ h3.x.cur = some 3 ∧ h3.runes[3]? = some false ∧
    (next {} (·.code.isEmpty) 200 h3).inited[3]? = some true := by decide +kernel

/-- The hypotheses of `destroyed_with`: the branch 2 of the block is destroyed, and the effect 3 of `onDestroy`
    is a live child of it. -/
def kills2 (s : St) : Bool := match s.code with | .kill 2 :: _ => true | _ => false
def s12 : St := next {} kills2 200
  (dispatch (play {} 300 [.run nested]) (.click 0))
example : kills2 s12 ∧ (s12.rs[2]?.map (·.alive)) = some true ∧
    (s12.rs[3]?.map fun R => (R.kind, R.ctx, R.parent, R.alive, R.detached, R.teardowns.length)) =
      some (.hook, some 2, some 2, true, false, 1) := by decide +kernel

/-! ## mount -/

/-- A `mount` call at each place that component.mount.context-parent lists: the initialization, an effect, an
    `onMount` callback, an action, an attachment, and an event handler. Each tree logs `getContext("a")` in its
    root instance and, below it, in a descendant. -/
def tree' (l : Nat) : Stmt :=
  .mount none true [.read l (.get ka), .set (l + 1) kb (num 0)] [.comp true [.read (l + 2) (.get ka)] [] []]
def places : List Stmt := [.mount none true [.set 0 ka (num 1), tree' 10, .effect .user [tree' 20], .hook 1 .onMount [tree' 30],
  .handler [tree' 60]] [.effect .action [tree' 40], .effect .attach [tree' 50]]]

/-- The value of "a" in every tree: 1, except for the one of the event handler. -/
example : ((play {} 1000 [.run places, .click 0]).log.filter fun e => e.1 ≥ 10 ∧ e.1 % 10 ≠ 1) =
    [(10, .val (num 1).val), (12, .val (num 1).val), (40, .val (num 1).val), (42, .val (num 1).val),
      (50, .val (num 1).val), (52, .val (num 1).val), (20, .val (num 1).val), (22, .val (num 1).val),
      (30, .val (num 1).val), (32, .val (num 1).val), (60, .val .undef), (62, .val .undef)] := by decide +kernel

/-- The hypotheses of `mount_context_parent` for the tree of the effect: `s13` is before the `mount` call, and
    `s14` is the read of the descendant. -/
def s13 : St := next {} (fun s => mounts s && act s.code = some (.react 4)) 500 (dispatch {} (.run places))
def s14 : St := next {} (calls 22) 100 (step {} s13)
example : mounts s13 ∧ ctxOf s13 (act s13.code) = some 1 ∧ calls 22 s14 ∧ s14.x.cur = some (s13.x.recs.length + 2) ∧
    s13.x.recs.length ∈ chain s14.x.recs (s13.x.recs.length + 2) := by decide +kernel
example : Settled s14.x s14.born (s13.x.recs.length + 2) ∧ ∀ a ∈ chain s14.x.recs (s13.x.recs.length + 2),
    s13.x.recs.length ≤ a → lastSet ka.val (s14.x.setsOf a) = none := by unfold Settled; decide +kernel

end SvelteRender.Pkg15Components07
