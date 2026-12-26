/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: satisfiability of the hypotheses of the theorems of
  Pkg00Front10.lean, and runtimes that do not conform, for which the statements are false
  (sec-annex-d-stdlib-pkg-runtime-exports).
-/
import SvelteStdlib.Pkg00Front10

namespace SvelteStdlib
namespace Pkg00Front10
namespace Examples

/-- The conditions of the harness: `node` and `import` of the host, `production`, and `browser` for the
    client graph. -/
example : ClientConditions ["node", "import", "browser", "production"] := by
  simp [ClientConditions]

example : ServerConditions ["node", "import", "production"] := by simp [ServerConditions]

example : ServerConditions [] := by simp [ServerConditions]

/-- The two sides differ: `mount` and `beforeUpdate` are other functions on the server. -/
example : importOf reference ["browser"] "svelte" "mount" = some ⟨"internal/client/render.js", "mount", .fn⟩ ∧
    importOf reference [] "svelte" "mount" = some ⟨"index-server.js", "mount", .fn⟩ ∧
    importOf reference [] "svelte" "beforeUpdate" = some ⟨"internal/shared/utils.js", "noop", .fn⟩ := by
  decide

/-- The reference with one change in a module. -/
def edit (m : String) (f : List Decl → List Decl) : Runtime :=
  { reference with graph := referenceGraph.map fun e => if e.1 = m then (m, f e.2) else e }

/-- A failed statement about a namespace that can be computed. -/
theorem not_provides {R : Runtime} {cs : List String} {s : String} {l : List String}
    (h : ∃ x ∈ l, typeofExport R cs s x ≠ some "function") : ¬ ProvidesFunctions R cs s l := by
  rintro ⟨_, _, hp⟩
  obtain ⟨x, hx, hn⟩ := h
  exact hn (hp x hx).2

/-- A server runtime without `fork` does not provide the exports of the experimental-async profile,
    although its client runtime does. -/
def noFork : Runtime := edit "index-server.js" (·.filter (· ≠ .loc "fork" "fork" .fn))

example : ¬ ProvidesFunctions noFork [] "svelte" ["fork", "hydratable"] := not_provides (by decide)

example : ProvidesFunctions noFork ["browser"] "svelte" ["fork", "hydratable"] :=
  ⟨moduleNs noFork.graph depth "index-client.js", by decide, by decide⟩

/-- The declaration of `render` is missing: the name is still in the export list of `svelte/server`, but it
    resolves to nothing. -/
def noRender : Runtime := edit "internal/server/index.js" (·.filter (· ≠ .loc "render" "render" .fn))

example : ¬ ProvidesFunctions noRender [] "svelte/server" ["render"] := not_provides (by decide)

/-- An export that is an object is no function. -/
example : ¬ ProvidesFunctions (edit "renderer/index-server.js" fun _ => [.loc "createRenderer" "createRenderer" .obj]) []
    "svelte/renderer" ["createRenderer"] := not_provides (by decide)

/-- A package without the module `svelte/legacy`. -/
example : ¬ ProvidesFunctions { reference with exports_ := referenceExports.filter (·.1 ≠ "svelte/legacy") } ["browser"]
    "svelte/legacy" ["run"] := not_provides (by decide)

/-- Two `export *` with the same name make it ambiguous, and the name is no export. -/
example : importOf (edit "motion/tweened.js" (.loc "spring" "spring" .fn :: ·)) [] "svelte/motion" "spring" = none := by
  decide

/-- Every profile of the table has an export of its own. -/
example : ∀ p ∈ [Profile.core, .ssr, .hydration, .legacy, .experimentalAsync, .customRenderers], listed p ≠ [] := by
  decide

/-- The table has 36 exports. -/
example : (table.flatMap (·.names)).length = 36 := by decide

end Examples
end Pkg00Front10
end SvelteStdlib
