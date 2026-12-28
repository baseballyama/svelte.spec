/-
  Annex D.7 (SvelteSSR), work package 00-front-18: states that satisfy the hypotheses of the theorems of
  Pkg00Front18Reqs.lean (conformance.runtime.exports, sec-context-server).
-/
import SvelteSSR.Pkg00Front18Reqs

namespace SvelteSSR.Pkg00Front18.Examples

open SvelteRender.Pkg15Components06

private def a : Arg := .lit (.sym 0)
private def one : Arg := .lit (.big 1)
private def two : Arg := .lit (.big 2)

/-- A component that sets a key, in a render whose `context` option has the key too. -/
private def inRender : List SCmd := [.render (some [(a, one)]), .enter, .op 0 (.set a two)]

/-- `server_reads`, `server_set`, `server_all`, `server_leaves`: a current context, whose own entry is the
    nearest one (context.get.nearest). -/
example : (srun inRender).ctx.cur = some 1 ∧ (srun inRender).ctx.nearest 1 (.sym 0) = some (.big 2) := by decide +kernel

/-- `server_set`: the root context is one that does not have the component among its ancestors, and it keeps its
    value (context.set.no-effect-on-ancestors). -/
example : 1 ∉ chain (srun inRender).ctx.recs 0 ∧ (srun inRender).ctx.nearest 0 (.sym 0) = some (.big 1) := by decide +kernel

/-- A nested `render` without the option starts from no entries, although the component that calls it has some
    (sec-rendercomponent step 3). -/
example : (srun (inRender ++ [.render none])).ctx.cur = some 2 ∧
    (srun (inRender ++ [.render none])).ctx.nearest 2 (.sym 0) = none := by decide +kernel

/-- `server_outside`: before and after a render there is no current context (context.outside). -/
example : (srun []).ctx.cur = none ∧ (srun (inRender ++ [.leave, .leave])).ctx.cur = none := by decide +kernel

/-- `server_create_get`, `server_create_set`, `server_create_has`, `server_create_distinct`, `server_key_secret`:
    after `x[0] = createContext()` and the reads of its elements, the variables hold the three functions of
    a key, and no code reads the keys of a context map (context.create). -/
example : ∃ cs r K, IsResult (srun cs).heap r K ∧ (srun cs).arg (.var 0) = .obj r ∧ IsKey (srun cs).heap K ∧
    Is (srun (cs ++ [.op 1 (.elem (.var 0) 0)])) (.var 1) .get K ∧
    Is (srun (cs ++ [.op 1 (.elem (.var 0) 1)])) (.var 1) .set K ∧
    Is (srun (cs ++ [.op 1 (.elem (.var 0) 2)])) (.var 1) .has K ∧ ∀ c ∈ cs, c.cmd.readsKey = false := by
  obtain ⟨r, K, h1, h2, _⟩ := server_create []
  have hs : srun [.op 0 .create] = { (evalOp (srun []) .create).1 with
      vars := assign (evalOp (srun []) .create).1.vars 0 (evalOp (srun []) .create).2,
      log := (evalOp (srun []) .create).1.log ++ [(evalOp (srun []) .create).2] } := rfl
  have h3 : IsResult (srun [.op 0 .create]).heap r K := by rw [hs]; exact h2
  have h4 : (srun [.op 0 .create]).arg (.var 0) = .obj r := by
    rw [hs, h1]; rfl
  exact ⟨[.op 0 .create], r, K, h3, h4, (let ⟨g, _, _, _, hg, _⟩ := h3; ⟨g, .get, hg⟩), (server_elements _ (.var 0) h4 h3 1).1,
    (server_elements _ (.var 0) h4 h3 1).2.1, (server_elements _ (.var 0) h4 h3 1).2.2, by simp [SCmd.cmd, Cmd.readsKey]⟩

end SvelteSSR.Pkg00Front18.Examples
