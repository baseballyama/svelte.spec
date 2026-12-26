/-
  Annex D.6 (SvelteRender), work package 09-control-flow-09: build-time checks of the machine, and
  examples that satisfy the hypotheses of the theorems.

  The values are Strings: an expression is the name of a variable, a value is truthy if it is not
  empty, "null" is nullish, the thenables are `t0`, `t1` (they call nothing in `then`), `sync` and
  `syncrej` (they call a callback at once); reading `then` of `bad` throws.
-/
import SvelteRender.Pkg09ControlFlow09Place
import SvelteRender.Pkg09ControlFlow09Runs

namespace SvelteRender.Pkg09ControlFlow09.Examples

open SvelteCore SvelteRender

set_option autoImplicit false

/-- An expression with a text. -/
def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }

/-- Operations on Strings: an expression is a variable, a pattern a name. -/
def C : RCtx String :=
  { eval := fun sc e => match sc.lookup e.text with
      | some (.val v) => .ok v
      | _ => .error (.js "unbound")
    text := .ok
    truthy := fun v => v != ""
    nullish := fun v => v == "null"
    string? := some
    list := fun _ => .ok []
    bind := fun _ p v => .ok [(p.text, v)]
    bindParams := fun _ ps vs => .ok ((vs.take 1).map fun v => (ps.text, v))
    sameValueZero := fun a b => a == b
    strictEq := fun a b => a == b
    isUndefined := fun v => v == "undefined"
    classOf := fun _ v => .ok (some v)
    awaitState := fun v => .ok (if v == "t0" || v == "t1" then .pending else .value v)
    index := fun _ => "0"
    ofString := id
    true_ := "true"
    undefined := "undefined"
    duplicateKey := "duplicate"
    reset := "reset" }

/-- The thenables of the examples. -/
def T : Thens String :=
  { getThen := fun v => if v == "bad" then .error (.js "getter") else .ok v
    callable := fun v => ["t0", "t1", "sync", "syncrej"].contains v
    acts := fun v => if v == "sync" then [.settle (.fulfilled "now")]
      else if v == "syncrej" then [.settle (.rejected "no")] else []
    promise := fun _ => none }

/-- `{#await p}wait{x}{:then v}{v}{x}{:catch e}{e}{/await}`, with or without the catch clause. -/
def block (hasCatch : Bool) : Block :=
  { e := js "p", pend := [.text [.text "wait", .expr (js "x")]]
    thenPat := some (js "v"), thenBody := [.text [.expr (js "v"), .expr (js "x")]]
    catchPat := if hasCatch then some (js "e") else none
    catchBody := if hasCatch then [.text [.expr (js "e")]] else [], hasCatch := hasCatch }

/-- The block in the first branch of an if block, in a boundary with a `failed` snippet, in an
    element. -/
def frames : List Frame :=
  [.cond (js "on") [.text [.text "off"]] [] [], .bound (some 0) [.text [.text "a"]] [],
   .elem .html "p" [] [] [], .frag [] [.text [.text "z"]]]

/-- The components of the examples: `{#snippet failed(e)}failed {e}{/snippet}` is the snippet 0. -/
def S (hasCatch : Bool) (frames : List Frame := frames) : Sys String :=
  { P := { snippets := [(0, { params := some (js "e"), body := [.text [.text "failed ", .expr (js "e")]], group := [] })], comps := [] }
    C := C, T := T, fuel := 3, B := block hasCatch, frames := frames }

/-- The values of the variables. -/
def sc (p : String) (on : String := "1") (x : String := "x") : Scope String :=
  [("p", .val p), ("on", .val on), ("x", .val x)]

/-- After the mount with the value `p`, and a schedule. -/
def after (k : Bool) (p : String) (ops : List (Op String)) : St String := exec (S k) (start (S k) false [] (sc p)) ops

theorem reach (k : Bool) (p : String) (ops : List (Op String)) : Reachable (S k) (after k p ops) :=
  ⟨false, [], sc p, ops, rfl⟩

/-- `Calm` holds for these components (`fulfilled`, `rejected`, `pending`, `start_shows`,
    `flush_reruns_shows`, `missing_shows` and others suppose it). -/
theorem calm (k : Bool) (fs : List Frame) : Calm (S k fs) :=
  calm_of_plain _ fun st => by cases k <;> cases st <;> rfl

/-! ## The events and the DOM -/

/-- The events of a log, for the checks. -/
def names (l : List (Ev String)) : List String := l.map fun
  | .ran r v => s!"ran {r} {v}"
  | .callThen r _ => s!"then {r}"
  | .enter r b => s!"enter {r} {b}"
  | .handled e => s!"handled {e}"
  | .thrown e => s!"thrown {e}"

mutual
/-- The text of a tree, with the names of the elements. -/
def show1 : Tree String → String
  | .text s | .raw s => s
  | .elem _ t _ cs => s!"<{t}>{showL cs}</{t}>"
/-- The text of a forest. -/
def showL : List (Tree String) → String
  | [] => ""
  | t :: ts => show1 t ++ showL ts
end

/-- The DOM of a state of the machine. -/
def html (S : Sys String) (s : St String) : String := match dom S s with
  | .ok ts => showL ts
  | .error _ => "error"

-- pending no later than the flush, then the clause of the settlement; a second settlement updates it
#guard html (S true) (after true "t0" []) == "<p>a</p>z"
#guard html (S true) (after true "t0" [.flush]) == "<p>awaitx</p>z"
#guard html (S true) (after true "t0" [.flush, .settle 0 (.fulfilled "v")]) == "<p>avx</p>z"
#guard html (S true) (after true "t0" [.settle 0 (.rejected "e")]) == "<p>ae</p>z"
#guard names (after true "t0" [.settle 0 (.rejected "e"), .job, .flush]).log == ["ran 0 t0", "then 0", "enter 0 2"]
-- without a catch clause the boundary shows its snippet, and the block is destroyed
#guard html (S false) (after false "t0" [.flush, .settle 0 (.rejected "e")]) == "<p>failed e</p>z"
#guard names (after false "t0" [.settle 0 (.rejected "e"), .settle 0 (.fulfilled "v")]).log ==
  ["ran 0 t0", "then 0", "handled e"]
-- a new value: the settlement of the earlier one is ignored
#guard html (S true) (after true "t0" [.write (sc "t1") true, .flush, .settle 0 (.fulfilled "old")]) == "<p>awaitx</p>z"
-- a value that settles at once, and one that is not a thenable
#guard names (start (S true) true [] (sc "sync")).log == ["ran 0 sync", "then 0", "enter 0 1"]
#guard names (start (S true) false [] (sc "syncrej")).log == ["ran 0 syncrej", "then 0", "enter 0 2"]
#guard names (start (S true) false [] (sc "plain")).log == ["ran 0 plain", "enter 0 1"]
-- a getter that throws is an error of the block
#guard names (start (S true) false [] (sc "bad")).log == ["ran 0 bad", "handled getter"]

/-! ## Satisfiability of the hypotheses -/

/-- A thenable, by its getter (`thenable_iff`). -/
example : isThenable C T "t0" = .ok true := by rfl
/-- A current run with callbacks, that has not settled, in a clean state in which nothing waits:
    `pending`, `pending_after_flush`, `settled_shows`, `fulfilled`, `rejected`. -/
example : let s := after true "t0" [.flush]
    s.current 0 = true ∧ s.hasCallbacks 0 = true ∧ 0 ∉ s.settled ∧ s.inval = false ∧ s.stale = false ∧
      isOn (S true).C s.sc (S true).frames = true ∧ Clean s ∧ ∀ r, .check r ∉ s.jobs := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, by decide, .of_none rfl rfl ?_, ?_⟩
  · intro e he
    have : (after true "t0" [.flush]).log = [.ran 0 "t0", .callThen 0 "t0", .enter 0 0] := rfl
    rw [this] at he; simp at he
  · intro r hr
    have : (after true "t0" [.flush]).jobs = [] := rfl
    rw [this] at hr; cases hr
/-- The documents of the clauses exist (`fulfilled`, `rejected`, `dom_render`). -/
example : clauseDoc (S true) (sc "t0") (.value "v") = .ok [.text "vx"] ∧
    clauseDoc (S true) (sc "t0") (.rejected "e") = .ok [.text "e"] := ⟨rfl, rfl⟩
/-- A value and thenables that select a branch at once (`start_shows`, `flush_reruns_shows`,
    `runBlock_shows`), and that call a callback from within `then` (`sync_never_pending`). -/
example : Immediate (S true) "plain" (.value "plain") ∧ Immediate (S true) "sync" (.value "now") ∧
    SyncCall (S true) "sync" :=
  ⟨.value rfl, .settled (o := .fulfilled "now") rfl rfl (by simp), rfl, _, [], rfl⟩
/-- A write to a value that the expression read, with nothing waiting (`flush_reruns_shows`). -/
example : let s := after true "t0" [.flush, .job, .write (sc "sync") true]
    s.live = true ∧ s.inval = true ∧ input (S true) s.sc = .ok "sync" := ⟨rfl, rfl, rfl⟩
/-- A block without a catch clause inside a boundary (`rejected_without_catch`,
    `rejected_reported`): the frames up to the boundary, its snippet, and what the snippet denotes. -/
example : (S false).B.hasCatch = false ∧
    (S false).frames = [.cond (js "on") [.text [.text "off"]] [] []] ++
      .bound (some 0) [.text [.text "a"]] [] :: [.elem .html "p" [] [] [], .frag [] [.text [.text "z"]]] ∧
    (∃ d, (S false).P.snip 0 = some d ∧ failedDoc (S false) (sc "t0")
      [.elem .html "p" [] [] [], .frag [] [.text [.text "z"]]] d "e" = .ok [.text "failed e"]) :=
  ⟨rfl, rfl, _, rfl, rfl⟩
/-- No boundary is able to handle errors (`rejected_uncaught`). -/
example : ∀ f ∈ [Frame.bound none [] [], .elem .html "p" [] [] [], .frag [] []], f.able = false := by
  intro f hf; simp at hf; rcases hf with rfl | rfl | rfl <;> rfl
/-- A clause whose content throws (`settled_throws`). -/
example : clauseDoc (S true) [("on", .val "1")] (.value "v") = .error (.js "unbound") := rfl
/-- The test of the if block became falsy (`destroyed_by_if`); destroyed blocks (`destroyed_ignored`). -/
example : let s := after true "t0" [.flush, .write (sc "t0" "") false]
    s.stale = true ∧ s.live = true ∧ isOn (S true).C s.sc (S true).frames = false ∧
      (after true "t0" [.unmount]).live = false ∧ (0, "t0") ∈ rans (after true "t0" [.unmount]).log := by
  refine ⟨rfl, rfl, by decide, rfl, ?_⟩
  show (0, "t0") ∈ [(0, "t0")]
  simp
/-- Two runs (`earlier_ignored`). -/
example : rans (after true "t0" [.write (sc "t1") true, .flush]).log = [(0, "t0"), (1, "t1")] := rfl
/-- `Clean` as a check. -/
def cleanB (s : St String) : Bool :=
  s.exn.isNone && s.fault.isNone && s.log.all fun | .thrown _ => false | _ => true

theorem cleanB_sound {s : St String} (h : cleanB s = true) : Clean s := by
  simp only [cleanB, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h
  exact .of_none h.1.1 h.1.2 fun e he => by cases h.2 _ he

/-- The state after a hydration is clean (`hydrate_start`). -/
example : Clean (start (S true) true [] (sc "t0")) := cleanB_sound (by decide +kernel)
/-- Absent clauses (`missing_pending`, `missing_then`, `missing_shows`), and the scope of the block. -/
example : Absent (V := String) { block false with pend := [], thenBody := [], thenPat := none } .pending ∧
    Absent (V := String) { block false with pend := [], thenBody := [], thenPat := none } (.value "v") ∧
    ∃ s, siteScope C (sc "t0") frames = .ok s := ⟨rfl, ⟨rfl, rfl⟩, _, rfl⟩
/-- The template of the example, and the block that `locate` finds in it (`dom_render`). -/
example : locate (plug frames [(block true).node]) = some (frames, block true) := by rfl
/-- The DOM of a state that shows a clause (`dom_render`). -/
example : ∃ t, dom (S true) (after true "t0" [.flush]) = .ok t := ⟨_, rfl⟩

/-! ## The hypotheses of `Pkg09ControlFlow09Runs.lean` -/

/-- The component with no boundary that is able to handle errors, without a catch clause. -/
def bare : Sys String := S false [.elem .html "p" [] [] []]

/-- `Clean` holds in the run after a rejection that nothing handled (`pending`). -/
example : let s := exec bare (start bare false [] (sc "t0")) [.settle 0 (.rejected "e"), .write (sc "t1") true, .flush]
    .thrown "e" ∈ s.log ∧ Clean s ∧ s.current 1 = true ∧ s.hasCallbacks 1 = true ∧ 1 ∉ s.settled := by
  have hl : (exec bare (start bare false [] (sc "t0")) [.settle 0 (.rejected "e"), .write (sc "t1") true, .flush]).log =
      [.ran 0 "t0", .callThen 0 "t0", .thrown "e", .ran 1 "t1", .callThen 1 "t1", .enter 1 0] := rfl
  refine ⟨by rw [hl]; simp, ⟨rfl, rfl, fun l1 e l2 h => ?_⟩, by decide, by decide, by decide⟩
  rw [hl] at h
  rcases l1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, l1⟩⟩⟩⟩⟩⟩ <;> simp at h
  obtain ⟨_, _, _, h⟩ := h
  rw [← h]
  simp [rans]

/-- The component with `t0` as a promise. -/
def withPromise (k : Bool) : Sys String :=
  { S k with T := { T with promise := fun v => if v == "t0" then some 0 else none } }
/-- A reaction of the current run at the head of the queue (`reaction_shows`, `reaction_rejects`). -/
example (k : Bool) : let s := exec (withPromise k) (start (withPromise k) false [] (sc "t0")) [.flush, .promise 0 (.rejected "e")]
    s.jobs = [.react 0 (.rejected "e")] ∧ s.current 0 = true ∧ s.inval = false ∧ s.stale = false := by
  cases k <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- A write directly after `mount`: the task of run 0 waits (`flush_tasks_shows`). -/
example : let s := after true "t0" [.write (sc "sync") true]
    .check 0 ∈ s.jobs ∧ (runChecks (S true) s).exn = none ∧ (runChecks (S true) s).live = true ∧
      s.inval = true ∧ input (S true) s.sc = .ok "sync" := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  show Job.check 0 ∈ [Job.check 0, .flush]
  simp
/-- The if block shows the block again (`flush_creates_shows`, `flush_creates_rejects`). -/
example (k : Bool) : let s := after k "t0" [.write (sc "t0" "") false, .flush, .write (sc "syncrej") true]
    s.status = .off ∧ s.stale = true ∧ isOn (S k).C s.sc (S k).frames = true ∧
      input (S k) s.sc = .ok "syncrej" := by
  cases k <;> exact ⟨rfl, rfl, by decide, rfl⟩
/-- A thenable that rejects within `then` (`start_rejects`, `flush_rejects`,
    `start_rejects_uncaught`, `flush_rejects_uncaught`). -/
example : isThenable C T "syncrej" = .ok true ∧ T.acts "syncrej" = [.settle (.rejected "no")] ∧
    ∀ f ∈ bare.frames, f.able = false := by
  refine ⟨rfl, rfl, ?_⟩
  intro f hf; simp [bare, S] at hf; subst hf; rfl
#guard names (start (S false) false [] (sc "syncrej")).log == ["ran 0 syncrej", "then 0", "handled no"]
#guard html (S false) (start (S false) false [] (sc "syncrej")) == "<p>failed no</p>z"
#guard names (start bare false [] (sc "syncrej")).log == ["ran 0 syncrej", "then 0", "thrown no"]
#guard html (S true) (after true "t0" [.write (sc "t0" "") false, .flush, .write (sc "sync") true, .flush]) == "<p>anowx</p>z"

end SvelteRender.Pkg09ControlFlow09.Examples
