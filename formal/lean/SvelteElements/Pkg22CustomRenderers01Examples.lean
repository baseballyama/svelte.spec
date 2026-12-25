/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-01": the hypotheses of the theorems are
  satisfiable (sec-annex-d-lean-checking).
-/
import SvelteElements.Pkg22CustomRenderers01ClientProofs
import SvelteElements.Pkg22CustomRenderers01ServerProofs

namespace SvelteElements.Pkg22CustomRenderers01

open SvelteCore SvelteStatic
open SvelteStatic.A11y (RendererModule)

/-! ## A project -/

/-- A component with an `<svelte:options>` element with the items `as`, and the nodes `ns`. -/
def exComp (as : List AttrItem) (ns : List Node) : Component :=
  { source := "", ts := false, scripts := [], styles := [],
    options := if as.isEmpty then [] else
      [{ form := .options, name := "svelte:options", nameSpan := ⟨0, 0⟩, attributes := as, children := [],
         ending := .selfClosing, span := ⟨0, 0⟩ }],
    fragment := ns }

/-- `customRenderer="./r.js"`. -/
def exAttr : Attribute :=
  { name := "customRenderer", nameSpan := ⟨0, 0⟩,
    value := .chunks .double [.text "./r.js" "./r.js" ⟨0, 0⟩], span := ⟨0, 0⟩ }

/-- The renderer of the examples. -/
def exRd : Rd := .custom 1 true true

/-- A project with a component `app/Main.svelte` and a renderer module `app/r.js`. -/
def exProject (o : ROpt) (c : Component) : Project :=
  { files := [(["app", "Main.svelte"], .component c),
      (["app", "r.js"], .js [("other", .other), ("default", .renderer true exRd)])],
    host := fun _ s => if s == "kit" then some ["app", "r.js"] else none,
    opt := o, base := [], async := .undefined,
    syn := fun _ => (SyntaxTable.mk [] []).toJsSyntax,
    st := fun _ => { boundNames := fun _ => [], site := fun _ => default },
    jc := fun _ => {} }

/-- `<box>x</box>`. -/
def exNodes : List Node :=
  [.element { form := .regular, name := "box", nameSpan := ⟨1, 2⟩, attributes := [],
              children := [.text ⟨"x", "x", ⟨3, 4⟩⟩], ending := .endTag, span := ⟨1, 5⟩ }]

/-- The path of the component. -/
def exPath : Path := ["app", "Main.svelte"]

/-- The hypotheses `hf`, `hattr`, `hs` and `hr` of `mount_attribute` (and `mount_custom`) hold
    together; `herr` is the first `#guard` below. -/
example : (exProject (.value (.bool true)) (exComp [.attribute exAttr] exNodes)).file exPath =
      some (.component (exComp [.attribute exAttr] exNodes)) ∧
    optAttr (exComp [.attribute exAttr] exNodes) "customRenderer" = some exAttr ∧
    attrModule (SyntaxTable.mk [] []).toJsSyntax exAttr = .ok (.module "./r.js") ∧
    (exProject (.value (.bool true)) (exComp [.attribute exAttr] exNodes)).importValue exPath
      "./r.js" "default" = some (.renderer exRd) := ⟨rfl, rfl, rfl, rfl⟩

/-- The hypotheses `hattr`, `hrel` and `hr` of `mount_string` hold together. -/
example : Options.isRelativePath "kit" = false ∧
    optAttr (exComp [] exNodes) "customRenderer" = none ∧
    (exProject (.value (.string "kit")) (exComp [] exNodes)).importValue exPath "kit" "default" =
      some (.renderer exRd) := by
  refine ⟨?_, rfl, rfl⟩
  simp [Options.isRelativePath]

/-- A function option that depends on the filename. -/
def exFn : OptValue → OptValue
  | .object [⟨_, .string f⟩] => if f == "app/Main.svelte" then .string "./r.js" else .null
  | _ => .undefined

/-- The hypotheses `hs` of `mount_function` and `mount_function_null`, and of
    `compile_function_invalid`. -/
example : exFn (callArg "app/Main.svelte") = .string "./r.js" ∧
    exFn (callArg "app/Other.svelte") = .null := by
  simp [exFn, callArg]

-- the compile errors (`herr`) and the validation (`hopts`) of these projects, by evaluation: the
-- rules of `checkAll` are defined by well-founded recursion, which the kernel does not unfold
#guard ((exProject (.value (.bool true)) (exComp [.attribute exAttr] exNodes)).errors exPath
  (exComp [.attribute exAttr] exNodes)).isEmpty
#guard ((exProject (.value (.string "kit")) (exComp [] exNodes)).errors exPath
  (exComp [] exNodes)).isEmpty
#guard ((exProject (.fn exFn) (exComp [] exNodes)).errors exPath (exComp [] exNodes)).isEmpty
#guard (Options.validate ((exProject (.fn fun _ => .number "1") (exComp [] exNodes)).options
  exPath)).toOption.isSome
#guard !((exProject (.fn fun _ => .number "1") (exComp [] exNodes)).errors exPath
  (exComp [] exNodes)).isEmpty

/-- The specifiers of `resolve_moved`, `resolve_relative_file` and `resolve_bare`. -/
example : relSpecifier "./r.js" = true ∧ segments [] "./r.js".toList = [".", "r.js"] ∧
    relSpecifier "../x/r.js" = true ∧ relSpecifier "kit" = false ∧ relSpecifier "#kit" = false ∧
    resolve (fun _ _ => none) ["a", "b", "C.svelte"] "../x/r.js" = some ["a", "x", "r.js"] := by
  decide +kernel

/-- The hypothesis `hb` of `renderer_like_import`. -/
example : bindingOf [⟨"./r.js", [("default", "r")]⟩] "r" = some ("./r.js", "default") := by
  decide +kernel

/-- The hypothesis of `project_true` holds for a project without `customRenderer` attributes, also
    with `{@html}`-like constructs: it only reads the `<svelte:options>` elements. -/
example (o : ROpt) (ns : List Node) : ∀ q c, (exProject o (exComp [] ns)).file q = some (.component c) →
    optAttr c "customRenderer" = none := by
  intro q c h
  unfold Project.file exProject at h
  simp only [List.lookup_cons, List.lookup_nil] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h

/-! ## A server program -/

namespace Srv

open SvelteRender SvelteSSR

/-- A component `Scene` with a script, a style sheet and a template. -/
def exProg : SProg :=
  { snippets := [],
    comps := [("Scene", { defn := { props := [], body := [.text [.text "s"]] },
                          script := [⟨.expression, ⟨0, 0⟩, "\"x\""⟩], css := some "b" })] }

/-- A page that uses `Scene` with props that are an expression and a text. -/
def exPage : List RNode :=
  [.comp "Scene" [("a", .expr ⟨.expression, ⟨0, 0⟩, "1 + 2"⟩), ("b", .text "t")] [], .text [.text "x"]]

/-- The hypotheses `hP` and `hq` of `render_prune`. -/
example : KnownProg (fun n => n == "Scene") exProg ∧ KnownL (fun n => n == "Scene") exProg exPage := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro name d hd
    unfold SProg.comp exProg at hd
    simp only [List.lookup_cons] at hd
    split at hd
    · cases hd; intro u hu; simp [usesL, usesN] at hu
    · cases hd
  · intro sid d hd; cases hd
  · intro u hu
    simp only [exPage, usesL, usesN, beq_self_eq_true, ↓reduceIte, List.append_nil,
      List.mem_singleton] at hu
    subst hu
    rfl

/-- The render of the page, with the custom renderer component `Scene`. -/
def exRender (ns : List RNode) :=
  renderPage (L := Unit) (compileServer (fun n => n == "Scene") exProg) Cmd.tinyS Cmd.modelMarkers 9
    [] ns

-- the hypothesis `ht`, by evaluation (the expressions are parsed): this render succeeds and no
-- props threw
#guard (exRender exPage).2.toOption.isSome && (exRender exPage).1 == []
-- props that throw give the event that `ht` excludes
#guard (exRender [.comp "Scene" [("a", .expr ⟨.expression, ⟨0, 0⟩, "null.x"⟩)] []]).1 ==
  [Ev.threw "Scene"]

/-- `ScriptsRun` holds for a program whose scripts log nothing, and for one whose script logs a value
    that has a String. -/
example : ScriptsRun (V := Tiny.TV) { snippets := [], comps := [] } Cmd.tinyS := by
  intro name d hd; cases hd

example : ScriptsRun exProg Cmd.tinyS := by
  intro name d hd s
  unfold SProg.comp exProg at hd
  simp only [List.lookup_cons] at hd
  split at hd
  · cases hd
    rfl
  · cases hd

end Srv

end SvelteElements.Pkg22CustomRenderers01
