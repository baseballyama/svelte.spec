/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: the export lists of the public
  modules `svelte/easing`, `svelte/transition`, `svelte/animate`, `svelte/motion`, `svelte/events` and
  `svelte/attachments` (lib.easing.exports, lib.transition.exports, lib.animate.exports,
  lib.motion.exports, lib.events.exports, lib.attachments.exports).

  The export and class structure of the source modules of the reference is data (`graph`), which the
  generator tools/lean-packages/21-stdlib-motion-02.js compares with the parsed files. The
  namespace of a module is computed from it by the algorithms of ECMA-262 (GetExportedNames,
  ResolveExport, GetModuleNamespace): the names of `svelte/motion` come through two
  `export *`, and `on` of `svelte/events` through a re-export of a module that has further exports.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-modules).
-/
import SvelteStdlib.Pkg21StdlibMotion01Tables

namespace SvelteStdlib
namespace Pkg21StdlibMotion02

/-- The variant of the runtime modules (sec-stdlib-reactivity-variants): that of the browser, or
    that of server rendering. -/
inductive Variant where
  | client
  | server
deriving DecidableEq, Repr

/-- An export of a source module (ECMA-262, ExportEntry records). `fn`, `cls` (with the class it extends,
    as a module and a name, or `none` for a global or no superclass), `new_` (`export const name = new
    cls(...args)`, the class imported from a specifier) and `val` (any other value) are local exports;
    `from_` is `export { imported as name } from mod`; `star` is `export * from mod`. -/
inductive Decl where
  | fn (name : String)
  | cls (name : String) (sup : Option (String × String))
  | new_ (name from_ cls : String) (args : List String)
  | val (name : String)
  | from_ (name mod imported : String)
  | star (mod : String)
deriving DecidableEq, Repr

/-- The exports of the source modules of svelte 5.59.2 that the modules of sec-stdlib-motion and
    `svelte/reactivity` (sec-svelte-reactivity) consist of, by path below `src`. -/
def graph : List (String × List Decl) := [
  ("easing/index.js", [.fn "linear", .fn "backInOut", .fn "backIn", .fn "backOut", .fn "bounceOut", .fn "bounceInOut", .fn "bounceIn", .fn "circInOut", .fn "circIn", .fn "circOut", .fn "cubicInOut", .fn "cubicIn", .fn "cubicOut", .fn "elasticInOut", .fn "elasticIn", .fn "elasticOut", .fn "expoInOut", .fn "expoIn", .fn "expoOut", .fn "quadInOut", .fn "quadIn", .fn "quadOut", .fn "quartInOut", .fn "quartIn", .fn "quartOut", .fn "quintInOut", .fn "quintIn", .fn "quintOut", .fn "sineInOut", .fn "sineIn", .fn "sineOut"]),
  ("transition/index.js", [.fn "blur", .fn "fade", .fn "fly", .fn "slide", .fn "scale", .fn "draw", .fn "crossfade"]),
  ("animate/index.js", [.fn "flip"]),
  ("motion/index.js", [.star "motion/spring.js", .star "motion/tweened.js", .new_ "prefersReducedMotion" "svelte/reactivity" "MediaQuery" ["(prefers-reduced-motion: reduce)"]]),
  ("motion/spring.js", [.fn "spring", .cls "Spring" none]),
  ("motion/tweened.js", [.fn "tweened", .cls "Tween" none]),
  ("events/index.js", [.from_ "on" "internal/client/dom/elements/events.js" "on"]),
  ("internal/client/dom/elements/events.js", [.val "event_symbol", .val "all_registered_events", .val "root_event_handles", .fn "replay_events", .fn "create_event", .fn "on", .fn "event", .fn "delegated", .fn "delegate", .fn "listen_to_delegated_events", .fn "handle_event_propagation", .fn "apply"]),
  ("attachments/index.js", [.fn "createAttachmentKey", .fn "fromAction"]),
  ("reactivity/index-client.js", [.from_ "SvelteDate" "reactivity/date.js" "SvelteDate", .from_ "SvelteSet" "reactivity/set.js" "SvelteSet", .from_ "SvelteMap" "reactivity/map.js" "SvelteMap", .from_ "SvelteURL" "reactivity/url.js" "SvelteURL", .from_ "SvelteURLSearchParams" "reactivity/url-search-params.js" "SvelteURLSearchParams", .from_ "MediaQuery" "reactivity/media-query.js" "MediaQuery", .from_ "createSubscriber" "reactivity/create-subscriber.js" "createSubscriber"]),
  ("reactivity/index-server.js", [.val "SvelteDate", .val "SvelteSet", .val "SvelteMap", .val "SvelteURL", .val "SvelteURLSearchParams", .cls "MediaQuery" none, .fn "createSubscriber"]),
  ("reactivity/date.js", [.cls "SvelteDate" none]),
  ("reactivity/set.js", [.cls "SvelteSet" none]),
  ("reactivity/map.js", [.cls "SvelteMap" none]),
  ("reactivity/url.js", [.fn "get_current_url", .cls "SvelteURL" none]),
  ("reactivity/url-search-params.js", [.val "REPLACE", .cls "SvelteURLSearchParams" none]),
  ("reactivity/media-query.js", [.cls "MediaQuery" (some ("reactivity/reactive-value.js", "ReactiveValue"))]),
  ("reactivity/reactive-value.js", [.cls "ReactiveValue" none]),
  ("reactivity/create-subscriber.js", [.fn "createSubscriber"])]

/-- The source module of a specifier (the `exports` of the package): `svelte/reactivity` has a client
    and a server variant (sec-stdlib-reactivity-variants), the other modules of
    sec-stdlib-motion have one. -/
def entry (v : Variant) : String → String
  | "svelte/easing" => "easing/index.js"
  | "svelte/transition" => "transition/index.js"
  | "svelte/animate" => "animate/index.js"
  | "svelte/motion" => "motion/index.js"
  | "svelte/events" => "events/index.js"
  | "svelte/attachments" => "attachments/index.js"
  | "svelte/reactivity" => match v with
    | .client => "reactivity/index-client.js"
    | .server => "reactivity/index-server.js"
  | m => m

/-- The exports of a source module. -/
def declsOf (m : String) : List Decl := (graph.lookup m).getD []

/-- What a local export is bound to. -/
inductive Kind where
  | fn
  | cls (sup : Option (String × String))
  | inst (from_ cls : String) (args : List String)
  | val
deriving DecidableEq, Repr

/-- A resolved binding (ECMA-262, ResolvedBinding records): the module that declares it, its name
    there, and what it is. -/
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

/-- The local export of `x` among the entries of module `m`, or the module and name that an indirect
    export names. -/
def direct (m x : String) : List Decl → Option (Binding ⊕ (String × String))
  | [] => none
  | .fn n :: ds => if n = x then some (.inl ⟨m, n, .fn⟩) else direct m x ds
  | .cls n s :: ds => if n = x then some (.inl ⟨m, n, .cls s⟩) else direct m x ds
  | .new_ n f c as :: ds => if n = x then some (.inl ⟨m, n, .inst f c as⟩) else direct m x ds
  | .val n :: ds => if n = x then some (.inl ⟨m, n, .val⟩) else direct m x ds
  | .from_ n m' x' :: ds => if n = x then some (.inr (m', x')) else direct m x ds
  | .star _ :: ds => direct m x ds

/-- The modules of the `export *` entries. -/
def stars : List Decl → List String
  | [] => []
  | .star m :: ds => m :: stars ds
  | _ :: ds => stars ds

/-- One step of the loop over the `export *` entries of ResolveExport (step 9 of the algorithm of
    ECMA-262): two different bindings make the name ambiguous. -/
def joinStar : Res → Res → Res
  | .ambiguous, _ => .ambiguous
  | r, .notFound => r
  | .notFound, r => r
  | .found _, .ambiguous => .ambiguous
  | .found a, .found b => if a.mod = b.mod ∧ a.name = b.name then .found a else .ambiguous

/-- ResolveExport (ECMA-262, 16.2.1.7.2.2); the first argument bounds the length of the chain of
    re-exports (`depth_suffices`). -/
def resolve : Nat → String → String → Res
  | 0, _, _ => .notFound
  | n + 1, m, x =>
    match direct m x (declsOf m) with
    | some (.inl b) => .found b
    | some (.inr (m', x')) => resolve n m' x'
    | none => if x = "default" then .notFound else ((stars (declsOf m)).map (resolve n · x)).foldl joinStar .notFound

/-- The names of the local and indirect exports of a module. -/
def ownNames : List Decl → List String
  | [] => []
  | .fn n :: ds | .cls n _ :: ds | .new_ n _ _ _ :: ds | .val n :: ds | .from_ n _ _ :: ds => n :: ownNames ds
  | .star _ :: ds => ownNames ds

/-- Append the names that are neither "default" nor in the list (GetExportedNames, step 9.b). -/
def addNames (l : List String) (ns : List String) : List String :=
  ns.foldl (fun l n => if n = "default" ∨ n ∈ l then l else l ++ [n]) l

/-- GetExportedNames (ECMA-262, 16.2.1.7.2.1), with the same bound. -/
def exportedNames : Nat → String → List String
  | 0, _ => []
  | n + 1, m => ((stars (declsOf m)).map (exportedNames n)).foldl addNames (ownNames (declsOf m))

/-- The length of the chains of re-exports that the computations follow. -/
def depth : Nat := 3

/-- GetModuleNamespace (ECMA-262, 16.2.1.10): the exported names that resolve to one binding, with
    that binding. The order (code unit order in ECMA-262) is not modelled. -/
def moduleNs (d : Nat) (v : Variant) (spec : String) : List (String × Binding) :=
  (exportedNames d (entry v spec)).filterMap fun x => match resolve d (entry v spec) x with
    | .found b => some (x, b)
    | _ => none

/-- `Object.keys` of the namespace object of the module, up to the order. -/
def exportNames (v : Variant) (spec : String) : List String := (moduleNs depth v spec).map (·.1)

/-- The binding of an exported name. -/
def exported (v : Variant) (spec x : String) : Option Binding := (moduleNs depth v spec).lookup x

/-- `typeof` of an exported binding: a class is a function (ECMA-262, typeof). The type of a value
    of kind `val` is not known to the model. -/
def typeofKind : Kind → String
  | .fn | .cls _ => "function"
  | .inst .. => "object"
  | .val => "unmodelled"

/-- `typeof ns[x]` for the namespace object `ns` of a module. -/
def typeofExport (v : Variant) (spec x : String) : String :=
  match exported v spec x with
  | some b => typeofKind b.kind
  | none => "undefined"

/-! ### Theorems -/

theorem lookup_none {α : Type} (x : String) : ∀ l : List (String × α), x ∉ l.map (·.1) → l.lookup x = none
  | [], _ => rfl
  | (k, a) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (x == k) = false := by simpa using h.1
    simp only [List.lookup, this]
    exact lookup_none x l h.2

/-- A name that is no export is `undefined`. -/
theorem typeof_other (v : Variant) (spec x : String) (h : x ∉ exportNames v spec) :
    typeofExport v spec x = "undefined" := by
  simp only [typeofExport, exported, lookup_none x _ h]

/-- The 31 names of lib.easing.exports, in the order of the clause. -/
def easingNames : List String :=
  ["linear", "backIn", "backOut", "backInOut", "bounceIn", "bounceOut", "bounceInOut", "circIn", "circOut",
   "circInOut", "cubicIn", "cubicOut", "cubicInOut", "elasticIn", "elasticOut", "elasticInOut", "expoIn", "expoOut",
   "expoInOut", "quadIn", "quadOut", "quadInOut", "quartIn", "quartOut", "quartInOut", "quintIn", "quintOut",
   "quintInOut", "sineIn", "sineOut", "sineInOut"]

/-- The specifiers of the modules of sec-stdlib-motion and `svelte/reactivity`. -/
def specifiers : List String :=
  ["svelte/easing", "svelte/transition", "svelte/animate", "svelte/motion", "svelte/events", "svelte/attachments",
   "svelte/reactivity"]

/-- The bound `depth` cuts no chain of re-exports: with any greater bound the namespaces are the same. -/
theorem depth_suffices (n : Nat) (v : Variant) : ∀ s ∈ specifiers, moduleNs (n + depth) v s = moduleNs depth v s := by
  intro s hs
  simp only [specifiers, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h <;> subst h <;> cases v <;> rfl

/-- The statement of an export requirement for a list of names: the names of the list are exported, each
    once, and denote functions. -/
def ExportsFunctions (v : Variant) (spec : String) (l : List String) : Prop :=
  (exportNames v spec).Nodup ∧ l.Nodup ∧ ∀ n ∈ l, n ∈ exportNames v spec ∧ typeofExport v spec n = "function"

instance (v : Variant) (spec : String) (l : List String) : Decidable (ExportsFunctions v spec l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **lib.easing.exports**: in both variants, the namespace of `svelte/easing` has exactly the 31 names
    of the clause, each once; each denotes a function, and any other name is undefined. An exported
    name is exactly one for which sec-svelte-easing has a table (`Pkg21StdlibMotion01.table`) and
    for which the reference has a body (`Pkg21StdlibMotion01.reference`), so no easing function of the
    clause is missing from the module and none is added. -/
theorem easing_exports (v : Variant) :
    easingNames.length = 31 ∧ ExportsFunctions v "svelte/easing" easingNames ∧
    (∀ n, n ∈ exportNames v "svelte/easing" ↔ n ∈ easingNames) ∧
    (∀ n, typeofExport v "svelte/easing" n = if n ∈ easingNames then "function" else "undefined") ∧
    (∀ n, n ∈ exportNames v "svelte/easing" ↔ (Pkg21StdlibMotion01.table n).isSome) ∧
    (∀ n, n ∈ exportNames v "svelte/easing" ↔ (Pkg21StdlibMotion01.reference n).isSome) := by
  have he : ExportsFunctions v "svelte/easing" easingNames := by cases v <;> decide
  have h1 : ∀ n ∈ exportNames v "svelte/easing", n ∈ easingNames := by cases v <;> decide
  have h2 : ∀ n, n ∈ exportNames v "svelte/easing" ↔ n ∈ easingNames := fun n => ⟨h1 n, fun h => (he.2.2 n h).1⟩
  have t1 : ∀ n ∈ easingNames, (Pkg21StdlibMotion01.table n).isSome := by decide
  have t2 : ∀ n ∈ easingNames, (Pkg21StdlibMotion01.reference n).isSome := by decide
  refine ⟨rfl, he, h2, fun n => ?_, fun n => (h2 n).trans ⟨t1 n, ?_⟩, fun n => (h2 n).trans ⟨t2 n, ?_⟩⟩
  · by_cases h : n ∈ easingNames
    · rw [ite_eq_left h]; exact (he.2.2 n h).2
    · rw [ite_eq_right h]; exact typeof_other v _ n (fun hn => h (h1 n hn))
  · unfold Pkg21StdlibMotion01.table
    split <;> first | (intro _; decide) | (intro h; cases h)
  · unfold Pkg21StdlibMotion01.reference
    split <;> first | (intro _; decide) | (intro h; cases h)

/-- **lib.transition.exports**: `svelte/transition` exports the seven functions in both variants. -/
theorem transition_exports (v : Variant) :
    ExportsFunctions v "svelte/transition" ["fade", "blur", "fly", "slide", "scale", "draw", "crossfade"] := by
  cases v <;> decide

/-- **lib.animate.exports**: `svelte/animate` exports the function `flip` in both variants. -/
theorem animate_exports (v : Variant) : ExportsFunctions v "svelte/animate" ["flip"] := by
  cases v <;> decide

/-- **lib.events.exports**: `svelte/events` exports the function `on` in both variants, and nothing of the
    further exports of the module that declares it (whose own namespace has them). -/
theorem events_exports (v : Variant) :
    ExportsFunctions v "svelte/events" ["on"] ∧ exportNames v "svelte/events" = ["on"] ∧
    "delegated" ∈ exportNames v "internal/client/dom/elements/events.js" := by
  cases v <;> decide

/-- **lib.attachments.exports**: `svelte/attachments` exports the two functions in both variants. -/
theorem attachments_exports (v : Variant) :
    ExportsFunctions v "svelte/attachments" ["createAttachmentKey", "fromAction"] := by
  cases v <;> decide

/-- **lib.motion.exports**: in both variants, `svelte/motion` exports `Spring` and `Tween`, which are
    classes, `spring` and `tweened`, which are functions, and `prefersReducedMotion`, which is the
    object that the module creates with the class `MediaQuery` of `svelte/reactivity`
    (sec-prefers-reduced-motion). The first four come through `export *`, and no name is ambiguous. -/
theorem motion_exports (v : Variant) :
    ExportsFunctions v "svelte/motion" ["Spring", "Tween", "spring", "tweened"] ∧
    (∀ n ∈ ["Spring", "Tween"], ((exported v "svelte/motion" n).map (·.kind)) = some (.cls none)) ∧
    (∀ n ∈ ["spring", "tweened"], ((exported v "svelte/motion" n).map (·.kind)) = some .fn) ∧
    "prefersReducedMotion" ∈ exportNames v "svelte/motion" ∧
    exported v "svelte/motion" "prefersReducedMotion" =
      some ⟨"motion/index.js", "prefersReducedMotion", .inst "svelte/reactivity" "MediaQuery" ["(prefers-reduced-motion: reduce)"]⟩ := by
  cases v <;> decide

end Pkg21StdlibMotion02
end SvelteStdlib
