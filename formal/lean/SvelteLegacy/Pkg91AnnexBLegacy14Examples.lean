/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): the hypotheses of the theorems of
  Pkg91AnnexBLegacy14Reqs.lean and Pkg91AnnexBLegacy14Run.lean are satisfiable, and those that restrict a
  requirement are needed (sec-legacy-component-api, sec-legacy-run).
-/
import SvelteLegacy.Pkg91AnnexBLegacy14Command

namespace SvelteLegacy.Pkg91AnnexBLegacy14.Examples

open SvelteLegacy.LegacyFull

/-- A component with two props, an export, state that an effect writes, a context and an `onMount`
    callback that returns a function. -/
def C : Comp Nat :=
  { runes := false, props := ["a", "b"], through := ["a", "b"], exports := [("c", 7)], vars := [("x", 0)]
    pres := [{ label := "pre", reads := [.prop "a"], writes := fun f => [(.var "x", f (.prop "a"))] }]
    nodes := [⟨"p", [.prop "a", .prop "b"]⟩, ⟨"i", [.var "x", .ctx "k"]⟩]
    intros := ["intro"]
    users := [{ label := "mount", reads := [], writes := fun _ => [], down := true }] }

/-- The same component in runes mode, with props that are not `$bindable`. -/
def R : Comp Nat := { C with runes := true, through := [] }

/-- Two nodes in container 0, and what the server has rendered in container 1. -/
def pg : Page Nat :=
  { docs := fun t => if t = 0 then [.other 0 "b" [10] false, .other 1 "b" [11] false]
      else if t = 1 then [.other 2 "p" [1, 2] true, .other 3 "i" [1, 9] true] else []
    fresh := 4 }

example : pg.Free := by
  intro t n h
  unfold pg at h; simp only [] at h
  split at h
  · simp at h; rcases h with rfl | rfl <;> rfl
  · split at h
    · simp at h; rcases h with rfl | rfl <;> rfl
    · exact absurd h List.not_mem_nil

def options : OObj Nat :=
  [("target", .container 0), ("anchor", .node 1), ("props", .obj [("a", 1), ("b", 2)]), ("context", .obj [("k", 9)])]

/-- What holds for the instance of `new C(options)`. -/
def made (c : Comp Nat) (o : OObj Nat) (f : Inst Nat → Bool) : Bool :=
  match newComponent (c.compile true false) pg o with
  | .ok i => f i
  | .error _ => false

/-- `create_dom`, `create_effects_ran`: the call succeeds, its flush completes, the nodes are before the anchor
    and the state that the effect has assigned is shown; the effects are the one before the template, the
    template and the `onMount` callback. -/
example : made C options (fun i => !pending (i.comp.effs i.intro) i.st &&
    decide (i.view 0 = [("b", [10]), ("p", [1, 2]), ("i", [1, 9]), ("b", [11])]) &&
    decide (i.st.trace = [0, 1, 2])) = true := by decide +kernel

/-- `intros_iff`: with `intro: true` the `in:` directive plays before the `onMount` callback. -/
example : made C (options ++ [("intro", .bool true)]) (fun i => decide (i.st.trace = [0, 1, 2, 3])) = true := by
  decide +kernel

/-- `create_no_sync`: with `sync: false` the `onMount` callback waits. -/
example : made C (options ++ [("sync", .bool false)]) (fun i => decide (i.st.trace = [0, 1]) &&
    decide (i.flush.st.trace = [0, 1, 2]) && decide (i.view 0 = i.flush.view 0)) = true := by decide +kernel

/-- `Placed` with hydration: the nodes keep their identities; without the markup the target is cleared, or the
    call throws. -/
example : made C [("target", .container 1), ("hydrate", .bool true)] (fun i =>
    decide ((i.page.docs 1).map Node.id = [2, 3]) && decide (i.view 1 = [("p", [0, 0]), ("i", [0, 0])])) = true ∧
    made C [("target", .container 0), ("hydrate", .bool true)] (fun i =>
      decide ((i.page.docs 0).map Node.id = [4, 5])) = true ∧
    made C [("target", .container 0), ("hydrate", .bool true), ("recover", .bool false)] (fun _ => true) = false := by
  decide +kernel

/-- `new_eq`, `as_class_eq`: the options have no `component`. -/
example : options.lookup "component" = none ∧
    WithComponent C options (("component", .comp C) :: options) :=
  ⟨rfl, rfl, fun k hk => by have : (k == "component") = false := by simpa using hk
                            simp [List.lookup, this]⟩

/-- `set_class`: the DOM waits for the flush, which completes. -/
example : made C options (fun i =>
    let j := i.set ⟨[("a", 3), ("b", 4)], []⟩
    decide (j.view 0 = i.view 0) && !pending (j.flush.comp.effs j.flush.intro) j.flush.st &&
    decide (j.flush.view 0 = [("b", [10]), ("p", [3, 4]), ("i", [3, 9]), ("b", [11])])) = true := by decide +kernel

/-- `Keeps` and `Quiet`: the effects of `C` assign `x` and no prop; without its effect, nothing. -/
example : C.Keeps "a" ∧ ({ C with pres := [] } : Comp Nat).Quiet := by
  constructor
  · intro e he f w hw
    simp [C] at he
    rcases he with rfl | rfl
    · simp at hw; subst hw; simp
    · simp at hw
  · intro e he f
    simp [C] at he; subst he; rfl

/-- The hypothesis `hl` of `set_class` is needed: in runes mode an accessor of a prop that is not `$bindable`
    gives the component a value of its own, and `$set` with the value that the props object already has
    does not replace it. `Linked` holds for the legacy component. -/
example : made R options (fun i => decide ((((i.assign "a" 5).set ⟨[("a", 1)], []⟩).flush).get "a" = 5)) = true ∧
    made C options (fun i => decide ((((i.assign "a" 5).set ⟨[("a", 1)], []⟩).flush).get "a" = 1)) = true := by
  decide +kernel

/-- `set_same`: the same, stated by the theorem for the prop, and the other prop of the call changes. -/
example : made R options (fun i => decide ((((i.assign "a" 5).set ⟨[("a", 1), ("b", 6)], []⟩).flush).view 0 =
    [("b", [10]), ("p", [5, 6]), ("i", [5, 9]), ("b", [11])])) = true := by decide +kernel

/-- `mountComponent`: intros play by default with `mount`, and not with `hydrate`. -/
example : (match mountComponent false C pg [("target", .container 0)] with
      | .ok i => i.intro | .error _ => false) = true ∧
    (match mountComponent true C pg [("target", .container 1)] with
      | .ok i => i.intro | .error _ => true) = false := by decide +kernel

/-- `accessors`: the setter flushes, in runes mode as well. -/
example : made R options (fun i => decide ((i.assign "a" 5).view 0 =
      [("b", [10]), ("p", [5, 2]), ("i", [5, 9]), ("b", [11])]) &&
    !pending (i.comp.effs i.intro) (i.assign "a" 5).st) = true := by decide +kernel

/-- `destroy_spec`: the function returned by the `onMount` callback is called, and the nodes are removed. -/
example : made C options (fun i => decide (i.destroy.downs = ["mount"]) &&
    decide (i.destroy.view 0 = [("b", [10]), ("b", [11])])) = true := by decide +kernel

def mounted (f : Inst Nat → Bool) : Bool :=
  match mountComponent false (C.compile true false) pg options with
  | .ok i => f i
  | .error _ => false

/-- An object with own and inherited keys. -/
def next : JObj Nat := ⟨[("b", 5), ("c", 6), ("no", 1)], [[("a", 8), ("b", 0)]]⟩

/-- `set_mounted`: the keys are `b`, `c`, `no`, `a`; `no` is ignored; the effect that reads `a` runs once more. -/
example : next.forIn = ["b", "c", "no", "a"] ∧ next.forIn.Nodup ∧
    mounted (fun i => decide ((i.set next).get "a" = 8) && decide ((i.set next).get "b" = 5) &&
      decide ((i.set next).get "c" = 6) && !(i.set next).has "no" && i.comp.accessors &&
      !pending (i.comp.effs i.intro) (setKeys i next ["b"]).st) = true := by decide +kernel

/-! ## run -/

open Run

/-- `run` that assigns `x`, an `$effect` that assigns `y`, and a `run` that reads both. -/
def P : Prog Nat :=
  { vars := [("a", 1), ("x", 0), ("y", 0)]
    script := [.run ⟨"first", ["a"], fun f => [("x", f "a")]⟩, .assign "a" (fun f => f "a" + 1),
      .run ⟨"second", ["x", "y"], fun _ => []⟩, .effect ⟨"effect", ["a"], fun f => [("y", f "a")]⟩]
    shows := ["x", "y"] }

/-- The hypotheses about the program: `Tame`, and that no function assigns a variable that `second` reads fails
    for this program, but holds for `first`. -/
example : P.Tame ∧ (∀ s ∈ P.script, ∀ env, ∀ w ∈ s.fn.writes env, w.1 ∉ ["b"]) ∧
    P.entries[0]?.isSome = true ∧ P.tpl = 3 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro s hs hr env w hw
    simp [P] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [Stmt.fn, Stmt.isRun] at hw hr ⊢
    subst hw; simp
  · intro s hs env w hw
    simp [P] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [Stmt.fn] at hw ⊢ <;> subst hw <;> simp

/-- `run_mount`, `run_again`, `run_current`: `mount` runs the entries up to the template; the assignment of `a` after
    the first `run` marks it, so the first flush runs it again before the template; an assignment of `x` runs
    `second` before the template. -/
example : P.mount.1.trace = [0, 1, 2, 3] ∧ (P.flush P.mount).1.trace = [0, 1, 2, 3, 0, 2, 3, 4, 2, 3] ∧
    pending P.effs (P.flush P.mount).1 = false ∧
    "x" ∈ effSigs (P.flush P.mount).1.env [("x", 6)] ∧
    (P.flush (P.write [("x", 6)] (P.flush P.mount))).1.trace = [0, 1, 2, 3, 0, 2, 3, 4, 2, 3, 2, 3] := by
  decide +kernel

/-- `run_not_again` applies to `first` and an assignment of `y`. -/
example : (P.flush P.mount).1.stale 0 = false ∧
    (∀ s ∈ effSigs (P.flush P.mount).1.env [("y", 6)], s ∉ ["a"]) := by decide +kernel

/-- `run_server`: each function is called once, and the script goes on with what it has assigned. -/
example : P.server.calls = [("first", [1]), ("second", [1, 0])] ∧ P.server.env "a" = 2 := by decide +kernel

/-- `reads_again`, `reads_current`: a `run` that reads `a` only while `c` is 1. An assignment of `a` runs it before
    the template (entry 1) in the first case, and not in the second; `Calm` holds. -/
def Q : Reads.Prog Nat :=
  { vars := [("c", 1), ("a", 5)], shows := ["a"],
    script := [{ label := "f", isRun := true, reads := fun env => if env "c" = 1 then ["c", "a"] else ["c"],
                 writes := fun _ => [("x", 1)] }] }

example : let s := Q.flush Q.mount
    let t := Q.flush (Q.write [("a", 6)] s)
    let u := Q.flush (Q.write [("c", 0)] t)
    let v := Q.flush (Q.write [("a", 7)] u)
    s.trace = [(0, [1, 5]), (1, [5])] ∧ t.trace = s.trace ++ [(0, [1, 6]), (1, [6])] ∧
      u.trace = t.trace ++ [(0, [0])] ∧ v.trace = u.trace ++ [(1, [7])] ∧
      Reads.pending Q.entries v = false ∧ Q.tpl = 1 := by decide +kernel

example : ∀ e ∈ Q.script, Reads.Calm e := by
  intro e he env w hw
  simp [Q] at he; subst he
  simp at hw; subst hw
  simp only []; split <;> simp

end SvelteLegacy.Pkg91AnnexBLegacy14.Examples
