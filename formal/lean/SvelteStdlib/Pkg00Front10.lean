/-
  Annex D.10 (SvelteStdlib), work package 00-front-10: what `import` gives for each name of the
  table of sec-conformance-runtime-exports, on every platform.

  The namespace of a public module is computed, not listed: the specifier is resolved against the
  conditional `exports` of the package (PACKAGE_TARGET_RESOLVE of Node.js) for an arbitrary list of
  conditions, and the module that this selects is linked with the algorithms of ECMA-262
  (ResolveExport, GetExportedNames, GetModuleNamespace), over the graph of
  Pkg00Front10Graph.lean. The runtime used with client code is the one that the condition `browser`
  selects, the runtime used with server code the one without it; the theorems hold for all lists of
  conditions, so for both, and for bundlers that set others. The command `runtime-exports` runs
  `namespaceOf` and `typeofExport`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-runtime-exports).
-/
import SvelteStdlib.Pkg00Front10Graph
import SvelteStdlib.Pkg20StdlibReactivity01
import SvelteStdlib.Pkg21StdlibMotion02Modules

namespace SvelteStdlib
namespace Pkg00Front10

/-! ### Resolution of a specifier -/

/-- PACKAGE_TARGET_RESOLVE of Node.js for an object: the target of the first condition, in the order
    of the object, that is in the list or is "default" (sec-conformance-runtime-exports). -/
def target (cs : List String) : List (String × String) → Option String
  | [] => none
  | (c, t) :: es => if c = "default" ∨ c ∈ cs then some t else target cs es

/-- The module of a specifier under the conditions `cs` (sec-conformance-runtime-exports). -/
def entry (E : Exports) (cs : List String) (spec : String) : Option String :=
  (E.lookup spec).bind (target cs)

/-! ### Linking (ECMA-262) -/

/-- A resolved binding (ECMA-262, ResolvedBinding Records): the module that declares it, its name
    there, and what it holds. -/
structure Binding where
  mod : String
  name : String
  kind : Kind
deriving DecidableEq, Repr

/-- The result of ResolveExport (ECMA-262, 16.2.1.7.2.2). -/
inductive Res where
  | found (b : Binding)
  | ambiguous
  | notFound
deriving DecidableEq, Repr

/-- The exports of a module of the graph. -/
def declsOf (G : Graph) (m : String) : List Decl := (G.lookup m).getD []

/-- The local or indirect export of `x` among the exports of module `m`: a binding, or the module and
    the name that it is imported from. -/
def direct (m x : String) : List Decl → Option (Binding ⊕ (String × String))
  | [] => none
  | .loc n l k :: ds => if n = x then some (.inl ⟨m, l, k⟩) else direct m x ds
  | .from_ n m' x' :: ds => if n = x then some (.inr (m', x')) else direct m x ds
  | .star _ :: ds => direct m x ds

/-- The modules of the `export *` entries. -/
def stars : List Decl → List String
  | [] => []
  | .star m :: ds => m :: stars ds
  | _ :: ds => stars ds

/-- One step of the loop over the `export *` entries of ResolveExport: two different bindings make the
    name ambiguous. -/
def joinStar : Res → Res → Res
  | .ambiguous, _ => .ambiguous
  | r, .notFound => r
  | .notFound, r => r
  | .found _, .ambiguous => .ambiguous
  | .found a, .found b => if a.mod = b.mod ∧ a.name = b.name then .found a else .ambiguous

/-- ResolveExport (ECMA-262, 16.2.1.7.2.2). The number bounds the length of a chain of re-exports
    (`depth_suffices`). -/
def resolve (G : Graph) : Nat → String → String → Res
  | 0, _, _ => .notFound
  | n + 1, m, x =>
    match direct m x (declsOf G m) with
    | some (.inl b) => .found b
    | some (.inr (m', x')) => resolve G n m' x'
    | none =>
      if x = "default" then .notFound
      else ((stars (declsOf G m)).map (resolve G n · x)).foldl joinStar .notFound

/-- The names of the local and indirect exports of a module. -/
def ownNames : List Decl → List String
  | [] => []
  | .loc n _ _ :: ds | .from_ n _ _ :: ds => n :: ownNames ds
  | .star _ :: ds => ownNames ds

/-- Append the names that are neither "default" nor in the list (GetExportedNames). -/
def addNames (l ns : List String) : List String :=
  ns.foldl (fun l n => if n = "default" ∨ n ∈ l then l else l ++ [n]) l

/-- GetExportedNames (ECMA-262, 16.2.1.7.2.1), with the same bound. -/
def exportedNames (G : Graph) : Nat → String → List String
  | 0, _ => []
  | n + 1, m => ((stars (declsOf G m)).map (exportedNames G n)).foldl addNames (ownNames (declsOf G m))

/-- GetModuleNamespace (ECMA-262, 16.2.1.10): the exported names that resolve to one binding. The
    order is not modelled. -/
def moduleNs (G : Graph) (d : Nat) (m : String) : List (String × Binding) :=
  (exportedNames G d m).filterMap fun x => match resolve G d m x with
    | .found b => some (x, b)
    | _ => none

/-- The length of the chains of re-exports that the computations follow. -/
def depth : Nat := 4

/-- A runtime as it is installed: its package and its modules (sec-conformance-runtime). -/
structure Runtime where
  graph : Graph
  exports_ : Exports

/-- The runtime of svelte 5.59.2. -/
def reference : Runtime := ⟨referenceGraph, referenceExports⟩

/-- `import * as ns from spec` under the conditions `cs`; `none` when the package has no such module
    (sec-conformance-runtime-exports). -/
def namespaceOf (R : Runtime) (cs : List String) (spec : String) : Option (List (String × Binding)) :=
  (entry R.exports_ cs spec).map (moduleNs R.graph depth)

/-- The binding that `import { x } from spec` gives. -/
def importOf (R : Runtime) (cs : List String) (spec x : String) : Option Binding :=
  (namespaceOf R cs spec).bind (·.lookup x)

/-- `typeof` of the value of a binding. A class is a function; so are the five properties of the global
    object that ECMA-262 and the URL Standard define as constructors. The type of another value is
    not known to the model. -/
def Kind.typeof : Kind → String
  | .fn | .cls => "function"
  | .obj => "object"
  | .host x => if x ∈ ["Date", "Map", "Set", "URL", "URLSearchParams"] then "function" else "unknown"
  | .val => "unknown"

/-- `typeof ns[x]` for the namespace object `ns` of the module `spec`; `none` when there is no such
    module. -/
def typeofExport (R : Runtime) (cs : List String) (spec x : String) : Option String :=
  (namespaceOf R cs spec).map fun ns => ((ns.lookup x).map (·.kind.typeof)).getD "undefined"

/-! ### The table of the specification -/

/-- The profiles that the table names (sec-conformance-profiles). -/
inductive Profile where
  | core
  | ssr
  | hydration
  | legacy
  | experimentalAsync
  | customRenderers
deriving DecidableEq, Repr

/-- The name of a profile. -/
def Profile.name : Profile → String
  | .core => "core"
  | .ssr => "ssr"
  | .hydration => "hydration"
  | .legacy => "legacy"
  | .experimentalAsync => "experimental-async"
  | .customRenderers => "custom-renderers"

/-- A row of the table: every export listed is a function. -/
structure Row where
  spec : String
  names : List String
  profile : Profile
deriving DecidableEq, Repr

/-- The table of sec-conformance-runtime-exports. The generator compares it with the text of the
    clause. -/
def table : List Row := [
  ⟨"svelte", ["mount", "unmount", "flushSync", "tick", "settled", "untrack", "onMount", "onDestroy", "getContext",
    "setContext", "hasContext", "getAllContexts", "createContext", "createRawSnippet", "getAbortSignal"], .core⟩,
  ⟨"svelte", ["hydrate"], .hydration⟩,
  ⟨"svelte", ["createEventDispatcher", "beforeUpdate", "afterUpdate"], .legacy⟩,
  ⟨"svelte", ["fork", "hydratable"], .experimentalAsync⟩,
  ⟨"svelte/server", ["render"], .ssr⟩,
  ⟨"svelte/legacy", ["asClassComponent", "createClassComponent", "run", "handlers", "createBubbler", "preventDefault",
    "stopPropagation", "stopImmediatePropagation", "self", "trusted", "once", "passive", "nonpassive"], .legacy⟩,
  ⟨"svelte/renderer", ["createRenderer"], .customRenderers⟩]

/-- The exports of the table that a profile owns, with their modules. -/
def listed (p : Profile) : List (String × String) :=
  (table.filter (·.profile = p)).flatMap fun r => r.names.map (r.spec, ·)

/-- A runtime provides the names `l` of the module `spec` under the conditions `cs`: the module
    exists, each name is an export of it, and it is a function. -/
def ProvidesFunctions (R : Runtime) (cs : List String) (spec : String) (l : List String) : Prop :=
  ∃ ns, namespaceOf R cs spec = some ns ∧ ∀ x ∈ l, x ∈ ns.map (·.1) ∧ typeofExport R cs spec x = some "function"

/-- The profiles that a claim of `p` includes (sec-conformance-profiles, column "Depends on"). -/
def Profile.closure : Profile → List Profile
  | .core => [.core]
  | .ssr => [.ssr, .core]
  | .hydration => [.hydration, .ssr, .core]
  | .legacy => [.legacy, .core]
  | .experimentalAsync => [.experimentalAsync, .core]
  | .customRenderers => [.customRenderers, .core]

/-! ### Resolution for all lists of conditions -/

/-- The targets that can be selected without the condition `types`, which only type checkers set. -/
def codeTargets (es : List (String × String)) : List String := (es.filter (·.1 ≠ "types")).map (·.2)

/-- A list of conditions that has "default" selects one of the code targets. -/
theorem target_mem (cs : List String) (ht : "types" ∉ cs) :
    ∀ es : List (String × String), "default" ∈ es.map (·.1) → ∃ t, target cs es = some t ∧ t ∈ codeTargets es
  | [], h => by simp at h
  | (c, t) :: es, h => by
    unfold target
    by_cases hc : c = "default" ∨ c ∈ cs
    · refine ⟨t, ite_eq_left hc, ?_⟩
      have : c ≠ "types" := by
        rintro rfl
        rcases hc with hc | hc
        · exact absurd hc (by decide)
        · exact ht hc
      simp [codeTargets, this]
    · rw [ite_eq_right hc]
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd (Or.inl h.symm) hc
      · obtain ⟨u, h1, h2⟩ := target_mem cs ht es h
        refine ⟨u, h1, ?_⟩
        simp only [codeTargets, List.mem_map, List.mem_filter] at h2 ⊢
        obtain ⟨a, ⟨h3, h4⟩, h5⟩ := h2
        exact ⟨a, ⟨List.mem_cons_of_mem _ h3, h4⟩, h5⟩

/-- A property of the namespaces of all the code targets of a specifier holds for its namespace under
    every list of conditions. -/
theorem every_condition {R : Runtime} {spec : String} {es : List (String × String)}
    (he : R.exports_.lookup spec = some es) (hd : "default" ∈ es.map (·.1))
    {P : List (String × Binding) → Prop} (hP : ∀ t ∈ codeTargets es, P (moduleNs R.graph depth t))
    (cs : List String) (ht : "types" ∉ cs) : ∃ ns, namespaceOf R cs spec = some ns ∧ P ns := by
  obtain ⟨t, h1, h2⟩ := target_mem cs ht es hd
  exact ⟨moduleNs R.graph depth t, by simp [namespaceOf, entry, he, h1], hP t h2⟩

/-- The names `l` are exported by `ns` and are functions. -/
def FunctionsIn (l : List String) (ns : List (String × Binding)) : Prop :=
  ∀ x ∈ l, x ∈ ns.map (·.1) ∧ ((ns.lookup x).map (·.kind.typeof)).getD "undefined" = "function"

instance (l : List String) (ns : List (String × Binding)) : Decidable (FunctionsIn l ns) :=
  inferInstanceAs (Decidable (∀ x ∈ l, _))

/-- The step from the code targets of a module to every list of conditions. -/
theorem provides {R : Runtime} {spec : String} {l : List String} {es : List (String × String)}
    (he : R.exports_.lookup spec = some es) (hd : "default" ∈ es.map (·.1))
    (hP : ∀ t ∈ codeTargets es, FunctionsIn l (moduleNs R.graph depth t))
    (cs : List String) (ht : "types" ∉ cs) : ProvidesFunctions R cs spec l := by
  obtain ⟨ns, h1, h2⟩ := every_condition he hd hP cs ht
  exact ⟨ns, h1, fun x hx => ⟨(h2 x hx).1, by simp [typeofExport, h1, (h2 x hx).2]⟩⟩

/-- The conditions of the runtime used with client code: `browser` and any others, except `types`,
    and except `worker`, which the package puts before `browser`. -/
def ClientConditions (cs : List String) : Prop := "browser" ∈ cs ∧ "worker" ∉ cs ∧ "types" ∉ cs

/-- The conditions of the runtime used with server code: none that selects the client build. -/
def ServerConditions (cs : List String) : Prop :=
  "browser" ∉ cs ∧ "svelte-custom-renderer" ∉ cs ∧ "types" ∉ cs

/-- The client and the server runtime of the four modules of the table: the module that a specifier
    selects under all conditions of the kind (sec-conformance-runtime-exports). `svelte/server` has
    one module. -/
theorem runtimes (cs : List String) :
    (ClientConditions cs →
      entry referenceExports cs "svelte" = some "index-client.js" ∧
      entry referenceExports cs "svelte/server" = some "server/index.js" ∧
      entry referenceExports cs "svelte/legacy" = some "legacy/legacy-client.js" ∧
      entry referenceExports cs "svelte/renderer" = some "renderer/index.js") ∧
    (ServerConditions cs →
      entry referenceExports cs "svelte" = some "index-server.js" ∧
      entry referenceExports cs "svelte/server" = some "server/index.js" ∧
      entry referenceExports cs "svelte/legacy" = some "legacy/legacy-server.js" ∧
      entry referenceExports cs "svelte/renderer" = some "renderer/index-server.js") := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [entry, referenceExports, List.lookup, target, h1, h2, h3]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [entry, referenceExports, List.lookup, target, h1, h2, h3]

/-! ### The requirements -/

/-- **conformance.runtime.exports.core**: under every list of conditions, so in the client and in the
    server runtime, `svelte` exports each of the 15 names of the core profile, and each is a
    function. -/
theorem core_exports (cs : List String) (ht : "types" ∉ cs) :
    ProvidesFunctions reference cs "svelte"
      ["mount", "unmount", "flushSync", "tick", "settled", "untrack", "onMount", "onDestroy", "getContext",
       "setContext", "hasContext", "getAllContexts", "createContext", "createRawSnippet", "getAbortSignal"] :=
  provides rfl (by decide) (by decide) cs ht

/-- **conformance.runtime.exports.ssr**: the module `svelte/server` exists under every list of
    conditions, and its export `render` is a function. -/
theorem ssr_exports (cs : List String) (ht : "types" ∉ cs) :
    ProvidesFunctions reference cs "svelte/server" ["render"] :=
  provides rfl (by decide) (by decide) cs ht

/-- **conformance.runtime.exports.hydration**: `hydrate` of `svelte` is a function in the client and in the
    server runtime. -/
theorem hydration_exports (cs : List String) (ht : "types" ∉ cs) :
    ProvidesFunctions reference cs "svelte" ["hydrate"] :=
  provides rfl (by decide) (by decide) cs ht

/-- **conformance.runtime.exports.legacy**: `createEventDispatcher`, `beforeUpdate` and `afterUpdate` of
    `svelte` and the 13 exports of `svelte/legacy` are functions in the client and in the server
    runtime. -/
theorem legacy_exports (cs : List String) (ht : "types" ∉ cs) :
    ProvidesFunctions reference cs "svelte" ["createEventDispatcher", "beforeUpdate", "afterUpdate"] ∧
    ProvidesFunctions reference cs "svelte/legacy"
      ["asClassComponent", "createClassComponent", "run", "handlers", "createBubbler", "preventDefault",
       "stopPropagation", "stopImmediatePropagation", "self", "trusted", "once", "passive", "nonpassive"] :=
  ⟨provides rfl (by decide) (by decide) cs ht, provides rfl (by decide) (by decide) cs ht⟩

/-- **conformance.runtime.exports.experimental-async**: `fork` and `hydratable` of `svelte` are functions
    in the client and in the server runtime. -/
theorem async_exports (cs : List String) (ht : "types" ∉ cs) :
    ProvidesFunctions reference cs "svelte" ["fork", "hydratable"] :=
  provides rfl (by decide) (by decide) cs ht

/-- **conformance.runtime.exports.custom-renderers**: the module `svelte/renderer` exists in the client
    and in the server runtime, and its export `createRenderer` is a function. -/
theorem renderer_exports (cs : List String) (ht : "types" ∉ cs) :
    ProvidesFunctions reference cs "svelte/renderer" ["createRenderer"] :=
  provides rfl (by decide) (by decide) cs ht

/-- conformance.runtime.exports, that every export is provided: under every list of conditions, for each
    claimed profile and each profile that it depends on, every export that the table gives to it is a
    function. -/
theorem table_exports (cs : List String) (ht : "types" ∉ cs) (claims : List Profile) :
    ∀ p ∈ claims.flatMap Profile.closure, ∀ r ∈ table, r.profile = p →
      ProvidesFunctions reference cs r.spec r.names := by
  intro p _ r hr _
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core_exports cs ht
  · exact hydration_exports cs ht
  · exact (legacy_exports cs ht).1
  · exact async_exports cs ht
  · exact ssr_exports cs ht
  · exact (legacy_exports cs ht).2
  · exact renderer_exports cs ht

/-- The specifiers of the public modules (sec-conformance-profiles). -/
def specifiers : List String := referenceExports.map (·.1)

/-- The bound `depth` cuts no chain of re-exports of a public module: with a greater bound every
    namespace is the same. -/
theorem depth_suffices (n : Nat) (cs : List String) (ht : "types" ∉ cs) :
    ∀ s ∈ specifiers, namespaceOf reference cs s = (entry referenceExports cs s).map (moduleNs referenceGraph (n + depth)) := by
  have key : ∀ e ∈ referenceExports, "default" ∈ e.2.map (·.1) ∧ referenceExports.lookup e.1 = some e.2 := by decide
  have main : ∀ e ∈ referenceExports, ∀ t ∈ codeTargets e.2,
      moduleNs referenceGraph (n + depth) t = moduleNs referenceGraph depth t := by
    intro e he t h
    have hall : t ∈ referenceExports.flatMap fun e => codeTargets e.2 := List.mem_flatMap.2 ⟨e, he, h⟩
    rw [show (referenceExports.flatMap fun e => codeTargets e.2) =
      ["index-client.js", "index-server.js", "index-client.js", "index-server.js", "server/index.js",
       "legacy/legacy-client.js", "legacy/legacy-server.js", "legacy/legacy-client.js", "legacy/legacy-server.js",
       "renderer/index.js", "renderer/index.js", "renderer/index-server.js",
       "store/index-client.js", "store/index-server.js", "store/index-client.js", "store/index-server.js",
       "reactivity/index-client.js", "reactivity/index-server.js", "reactivity/index-client.js",
       "reactivity/index-server.js", "reactivity/window/index.js", "motion/index.js", "transition/index.js",
       "animate/index.js", "easing/index.js", "events/index.js", "attachments/index.js"] from rfl] at hall
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hall
    rcases hall with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h <;> subst h <;> rfl
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
  obtain ⟨h1, h2⟩ := key e he
  obtain ⟨t, h3, h4⟩ := target_mem cs ht e.2 h1
  have h5 : entry referenceExports cs e.1 = some t := by simp [entry, h2, h3]
  simp only [namespaceOf, reference, h5, Option.map_some, main e he t h4]

/-! ### The other public modules -/

/-- The other public modules of the core profile whose exports the clauses named in
    sec-conformance-runtime-exports list, with `typeof` of each export. -/
def otherModules : List (String × List (String × String)) := [
  ("svelte/store", ["writable", "readable", "derived", "readonly", "get", "toStore", "fromStore"].map (·, "function")),
  ("svelte/reactivity", ["SvelteMap", "SvelteSet", "SvelteDate", "SvelteURL", "SvelteURLSearchParams", "MediaQuery",
    "createSubscriber"].map (·, "function")),
  ("svelte/reactivity/window", ["scrollX", "scrollY", "innerWidth", "innerHeight", "outerWidth", "outerHeight",
    "screenLeft", "screenTop", "online", "devicePixelRatio"].map (·, "object")),
  ("svelte/motion", [("Spring", "function"), ("Tween", "function"), ("spring", "function"), ("tweened", "function"),
    ("prefersReducedMotion", "object")]),
  ("svelte/transition", ["fade", "blur", "fly", "slide", "scale", "draw", "crossfade"].map (·, "function")),
  ("svelte/animate", [("flip", "function")]),
  ("svelte/easing", Pkg21StdlibMotion02.easingNames.map (·, "function")),
  ("svelte/events", [("on", "function")]),
  ("svelte/attachments", ["createAttachmentKey", "fromAction"].map (·, "function"))]

/-- conformance.runtime.exports for the other public modules of the core profile: under every list of
    conditions each export of lib.store.exports, lib.reactivity.exports, lib.window.exports,
    lib.motion.exports, lib.transition.exports, lib.animate.exports, lib.easing.exports,
    lib.events.exports and lib.attachments.exports is there, with its type. -/
theorem other_exports (cs : List String) (ht : "types" ∉ cs) :
    ∀ m ∈ otherModules, ∀ x ∈ m.2, typeofExport reference cs m.1 x.1 = some x.2 := by
  intro m hm x hx
  have key : ∀ m ∈ otherModules, "default" ∈ ((referenceExports.lookup m.1).getD []).map (·.1) ∧
      ∀ t ∈ codeTargets ((referenceExports.lookup m.1).getD []), ∀ x ∈ m.2,
        (((moduleNs referenceGraph depth t).lookup x.1).map (·.kind.typeof)).getD "undefined" = x.2 := by decide
  obtain ⟨h1, h2⟩ := key m hm
  cases he : referenceExports.lookup m.1 with
  | none => rw [he] at h1; simp at h1
  | some es =>
    rw [he] at h1 h2
    obtain ⟨t, h3, h4⟩ := target_mem cs ht es h1
    have := h2 t h4 x hx
    simp only [typeofExport, namespaceOf, reference, entry, he, Option.bind_some, h3, Option.map_some, this]

/-- The names of `otherModules` are those of the module environments with which the packages of
    `SvelteStdlib` prove the export lists of the single modules (`Pkg20StdlibReactivity01.moduleEnv`,
    `Pkg21StdlibMotion02.exportNames`), so the two models of the exports agree. -/
theorem other_agree (v : Pkg21StdlibMotion02.Variant) :
    (∀ s ∈ ["svelte/motion", "svelte/transition", "svelte/animate", "svelte/easing", "svelte/events", "svelte/attachments",
        "svelte/reactivity"],
      ∀ x ∈ Pkg21StdlibMotion02.exportNames v s, x ∈ ((otherModules.lookup s).getD []).map (·.1)) ∧
    ∀ w, ∀ e ∈ [("svelte/store", Pkg20StdlibReactivity01.Mod.store), ("svelte/reactivity", .reactivity),
        ("svelte/reactivity/window", .window)],
      ∀ x, x ∈ (Pkg20StdlibReactivity01.moduleEnv e.2 w).map (·.1) ↔ x ∈ ((otherModules.lookup e.1).getD []).map (·.1) := by
  constructor
  · cases v <;> decide
  · intro w e he x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> cases w <;>
      simp [Pkg20StdlibReactivity01.moduleEnv, otherModules, List.lookup] <;> grind

end Pkg00Front10
end SvelteStdlib
