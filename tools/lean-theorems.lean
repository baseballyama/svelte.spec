/-
  Counts the theorems of each Lean library of Annex D and collects the axioms they depend on.

    cd formal/lean && lake env lean --run ../../tools/lean-theorems.lean

  A theorem is a declaration of kind `theorem` whose module belongs to the library (the root
  module or a module under it, also one that only `Main.lean` imports), excluding the theorems that Lean generates (injectivity of
  constructors, equation lemmas, `brecOn`, congruence lemmas and the like, `generated`). With
  the environment variable `LIST` set, every theorem is listed. The run fails (exit 1) if a theorem depends on an axiom other than `propext`,
  `Classical.choice` and `Quot.sound`.
-/
import Lean
open Lean

def libs : List Name :=
  [`SvelteReactivity, `SvelteCore, `SvelteSyntax, `SvelteStatic, `SvelteRender, `SvelteSSR,
   `SvelteAsync, `SvelteStyle, `SvelteStdlib, `SvelteLegacy, `SvelteElements]

/-- Names that Lean generates for inductive types, structures and recursive definitions. -/
def generatedSuffixes : List String :=
  ["inj", "injEq", "ofNat_ctorIdx", "brecOn", "binductionOn", "congr_simp", "eq_def", "sizeOf_spec",
   "splitter", "induct", "induct_unfolding", "mutual_induct", "fun_cases", "ext_iff"]

def generated (n : Name) : Bool :=
  n.isInternal || n.components.any fun c => match c with
    | .str _ s => generatedSuffixes.contains s || s.startsWith "eq_" || s.startsWith "proof_"
        || s.startsWith "match_" || s.startsWith "brecOn_" || s.startsWith "_"
    | _ => false

abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- `Main` imports the modules that no library root can import, because they use several libraries
  let env ← importModules ((libs ++ [`Main]).map fun l => ({ module := l } : Import)).toArray {} 0
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  let mut bad := false
  for l in libs do
    let mut names : Array Name := #[]
    for (n, ci) in env.constants.map₁.toList do
      if let .thmInfo _ := ci then
        if generated n then continue
        let some idx := env.getModuleIdxFor? n | continue
        let mod := env.header.moduleNames[idx.toNat]!
        if mod.getRoot == l then names := names.push n
    let used : NameSet := names.foldl (init := {}) fun acc n =>
      ((collectAxioms n : EnvM (Array Name)).run env).foldl (init := acc) fun acc a => acc.insert a
    let axs : List Name := used.toList.filter (fun a => !allowed.contains a)
    total := total + names.size
    IO.println s!"{l}: {names.size} theorems; axioms used: {used.toList}"
    if (← IO.getEnv "LIST").isSome then for n in names do IO.println s!"  {n}"
    unless axs.isEmpty do
      bad := true
      IO.eprintln s!"  non-standard axioms: {axs}"
  IO.println s!"total: {total} theorems"
  return if bad then 1 else 0
