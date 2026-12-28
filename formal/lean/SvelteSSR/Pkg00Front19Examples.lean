/-
  Annex D.7 (SvelteSSR), work package 00-front-19: the hypotheses of the theorems can hold, and the theorems tell
  components apart.
-/
import SvelteSSR.Pkg00Front19Writes
import SvelteSSR.Pkg00Front19Command

namespace SvelteSSR.Pkg00Front19.Examples

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23

/-- `let { n } = $props(); let x = $state(n); $effect(() => console.log(2, x))` with a snippet that has an element with
    an attachment, a const tag, a key block, an element with a dynamic name, a boundary and an each block. -/
def app : AppX where
  props := [.num 1]
  script := [.state (.var 0), .eff .user 1 [.log 2 (.var 1)] true]
  body := [.el "b" [] [⟨"click", false, [.set 1 (.add (.var 1) (.lit (.num 1)))]⟩] [] [],
    .snippet 1 [.el "span" [.attr "title" (.var 2)] [] [⟨false, 3, [.log 4 (.var 2)], true⟩, ⟨true, 5, [], true⟩] [.text (.var 2)]]
      [.const (.add (.var 1) (.lit (.num 5))) [.render 0 [.var 2]],
        .key (.eq (.var 1) (.lit (.num 1))) [.render 0 [.var 1]],
        .dyn .html (.cond (.eq (.var 1) (.lit (.num 1))) (.lit (.str "em")) (.lit (.str "strong"))) [] [] [⟨false, 6, [], false⟩]
          [.text (.lit (.str "in"))],
        .boundary [.each true (.lit (.list [7, 8])) [.render 0 [.var 2]]]]]

-- the hypotheses of `client_runs`, `hydrate_html` and `hydrate_spec`; the command covers the component
example : app.quiet = true := by decide
example : app.lower.ok = true := by decide +kernel
example : ReadBack SvelteSSR.Cmd.modelMarkers app := by decide +kernel
example : wfList .html (bodyNodes SvelteSSR.Cmd.modelMarkers app.lower) = true := by decide +kernel
example : ∀ n ∈ ([] : List (DNode Unit)), n ≠ .comment (SvelteSSR.Cmd.modelMarkers.opening .root) := by simp
example : Reach app.lower ((Op.flush 3).run (mountApp app.lower).1).1 := .op _ .mount
example : (mountApp app.lower).1.tree.isSome = true := rfl
example : SnOK (semA (fun _ => []) true .empty .empty) [] [] [] := ⟨rfl, by simp⟩

/-- `app` with an effect that writes: outside of `client_runs`, but `client_all`, `client_batch` and `hydrate_html` are about it. -/
def writer : AppX := { app with script := app.script ++ [.eff .user 9 [.set 1 (.lit (.num 7))] false], body := [] }

example : writer.quiet = false := by decide
example : ReadBack SvelteSSR.Cmd.modelMarkers writer := by decide +kernel

/-- A source with the value `em`. -/
def one : Store := Store.empty.set ([], 0) (.str "em")

/-- The same source with the value `strong`. -/
def two : Store := one.set ([], 0) (.str "strong")

-- the hypotheses of `each_one`, `dyn_change`, `dyn_toggle` and `hook_order`
example : (CE.un .key (.get ([], 0))).eval one = .list [(Val.str "em").code] := rfl
example : ((Exp.var 0).close [.get ([], 0)]).eval one = .str "em" := by decide +kernel
example : (((Exp.var 0).close [.get ([], 0)]).eval one).truthy = true := by decide +kernel
example : (((Exp.var 0).close [.get ([], 0)]).eval two).truthy = true := by decide +kernel
example : (((Exp.var 0).close [.get ([], 0)]).eval .empty).truthy = false := by decide +kernel
example : [(⟨false, 1, [], false⟩ : Hook)] ≠ [] := by simp

/-- The labels of the events of each step. -/
def labels (t : Trace) : List (List Nat) := t.map fun s => s.1.map fun
  | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l

/-- `mount`, the first flush, a click, its flush, `unmount`. -/
def ops : List Op := [.flush 3, .click 0, .flush 3, .unmount]

-- the first flush: each `span` its attachment and action, the dynamic element its own; then the effect of the
-- component. The update destroys the content of the key block and the dynamic element.
#guard labels (runClient app.lower ops).2 ==
  [[], [3, 4, 5, 3, 4, 5, 6, 3, 4, 5, 3, 4, 5, 1, 2], [], [3, 5, 3, 3, 4, 3, 4, 5, 6, 1, 1, 2],
    [3, 5, 3, 5, 3, 5, 3, 5, 1]]
#guard (runHydrate SvelteSSR.Cmd.modelMarkers app.lower
    (parseHtml (Pkg00Front11.render SvelteSSR.Cmd.modelMarkers app.lower)) ops).map (labels ·.2) ==
  some (labels (runClient app.lower ops).2)

/-! ## Effects that write -/

/-- `let x = $state(1), y = $state(0); $effect(() => log(2, y)); $effect(() => { log(4, x); y = x }); $effect(() => log(6, y))`
    with a button that assigns `x + 1` to `x`. -/
def writes : AppX where
  props := []
  script := [.state (.lit (.num 1)), .state (.lit (.num 0)), .eff .user 1 [.log 2 (.var 1)] true,
    .eff .user 3 [.log 4 (.var 0), .set 1 (.var 0)] false, .eff .user 5 [.log 6 (.var 1)] false]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.add (.var 0) (.lit (.num 1)))]⟩] [] []]

example : writes.quiet = false ∧ writes.lower.ok = true := by decide +kernel

-- in the first flush all three run, the third one with the new value, and the first one again in a second batch;
-- after the click only the second effect is dirty at first, and what it writes makes the others run in the next batch
#guard labels (runClient writes.lower ops).2 == [[], [1, 2, 3, 4, 5, 6, 1, 1, 2], [], [3, 4, 1, 1, 2, 5, 6], [1]]

/-- `client_all` refuses a run that leaves a user effect out: the first flush has to run the first effect. -/
example {S S1 : Store} {σ σ' : Tag → Store} {d : List (DNode Unit)} {x : Spec} (hk : x.k = .user) :
    ¬ UserW S d [(x, true)] σ S [] σ' S1 := fun h => by
  have := new_runs h x List.mem_cons_self (by simp [hk])
  cases this

/-- Nor may an effect that has read something that changed stay as it is. -/
example {S S1 : Store} {σ σ' : Tag → Store} {d : List (DNode Unit)} {x : Spec} (hk : x.k = .user)
    (hs : stale S (readsOf x (σ x.t)) = true) : ¬ UserW S d [(x, false)] σ S [] σ' S1 := fun h => by
  generalize he : ([] : List Ev) = evs at h
  cases h with
  | run => simp [hk, stopsOf] at he
  | skip hc _ => simp [hk, hs] at hc

/-! ## The order of the user effects of an each block (reactivity.effect.order-update, sec-processbatch step 5.d) -/

/-- `{#each xs as i}<span {@attach () => x}>{i}</span>{/each}` (`keyed`: with the key `i`), and a click that assigns
    `[4, 1]` to `xs`, which was `[1]`, and another value to `x`. `text`: whether the content shows `i`. -/
def each (keyed text : Bool) : AppX where
  props := []
  script := [.state (.lit (.list [1])), .state (.lit (.num 0))]
  body := [.el "b" [] [⟨"click", false, [.set 0 (.lit (.list (if keyed then [4, 1] else if text then [4, 1] else [1, 4]))),
      .set 1 (.lit (.num 1))]⟩] [] [],
    .each keyed (.var 0) [.el "span" [] [] [⟨false, 3, [.log 4 (.var 1)], true⟩]
      [.text (if text then .var 2 else .lit (.str "a"))]]]

/-- The second flush traverses the tree again. -/
def twice (p : AppX) : Bool :=
  let st := (runOps [.flush 3, .click 0] (mountApp p.lower).1).1
  match st.tree with
  | some n => again st.S n
  | none => false

example : (each true true).quiet = true ∧ (each true true).lower.ok = true := by decide +kernel
example : (each false true).quiet = true ∧ (each false true).lower.ok = true := by decide +kernel
#guard !twice (each true true) && twice (each false true) && !twice (each false false)

/-- The labels of the second flush. -/
def second (p : AppX) : List Nat := (labels (runClient p.lower ops).2).getD 3 []

-- with keys the effect of the new item runs before that of the item that stays (teardown `3`, then `3`, `4`);
-- without keys the item that stays gets another value, so the effects run in tree order
#guard second (each true true) == [3, 4, 3, 3, 4]
#guard second (each false true) == [3, 3, 4, 3, 4]
#guard second (each false false) == [3, 4, 3, 3, 4]

/-- `{#each xs as i}{#if i === 1}a{/if}{/each}`: `App.ok` excludes a block that reads such an item. -/
def blockItem : AppX := { each false true with body := [.each false (.var 0) [.ifb (.eq (.var 2) (.lit (.num 1))) [] []]] }

example : blockItem.lower.ok = false := by decide +kernel

end SvelteSSR.Pkg00Front19.Examples
