/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-02": the styles of a custom renderer
  component (sec-custom-renderer-css).

  * `cssOut`: what a compilation does with the `<style>` element: the style sheet that the compiler
    returns, and the one that the compiled component injects (options.css.injected,
    ce.compile.css-injected, renderer.css.not-injected).
  * `mountCompL`: `Project.mountComp` of package 01 with the instances that it creates, in order
    (`mountCompL_fst`: it is the same mount). Every instance runs AppendStyles
    (`SvelteStyle.appendStyles`) for its root node when its component injects styles (`styleOps`).
  * `css_option_checked`: the `css` option values "external" and "injected" give the same errors and
    warnings.
  * `css_returned`: a custom renderer component returns its style sheet whatever `css` and
    `customElement` are.
  * `mount_not_injected`, `custom_element_not_injected`: no style element of a custom renderer
    component is ever added, in a mount of a project or in a document with custom elements.
-/
import SvelteElements.Pkg22CustomRenderers02Relax
import SvelteElements.CEIntDoc
import SvelteStyle.FullRuntime

namespace SvelteElements.Pkg22CustomRenderers02

open SvelteCore SvelteStatic
open SvelteStatic.A11y (RendererModule)
open SvelteElements.Pkg22CustomRenderers01

/-! ## The result of a compilation -/

/-- The `css` compile option with its default (sec-compile-options-list). -/
def cssDefault : OptValue → OptValue
  | .undefined => .string "external"
  | v => v

/-- Whether a value of the `css` compile option is accepted (options.compile.css-value,
    options.compile.css-function): absent, `"external"`, `"injected"`, or a function that returns
    one of them. -/
def cssAccepted (v : OptValue) : Bool :=
  (Options.evaluateFunction (cssDefault v) [.string "external", .string "injected"]).isSome

/-- Whether the `css` option of the component is `"injected"` (ResolveComponentOptions,
    sec-resolvecomponentoptions): the `css` attribute of `<svelte:options>` decides, and otherwise
    the `css` compile option, a value or the result of a function (sec-evaluatefunctionoption). -/
def cssIsInjected (y : XCtx) : Bool :=
  match y.optionsAttr "css" with
  | some a => match y.x.staticOptionValue a.value with
    | .str s => s == "injected"
    | _ => false
  | none =>
    match Options.evaluateFunction (cssDefault (y.co.get "css"))
        [.string "external", .string "injected"] with
    | some (.string s) => s == "injected"
    | _ => false

/-- The styles of a compiled component: the style sheet that the compiler returns as separate CSS,
    and the style sheet that the compiled component adds to its root node. -/
structure CssOut where
  returned : Option Style
  injected : Option Style

/-- What the compiler does with the `<style>` element of a component (sec-css-output): it is injected
    with `css: "injected"` (options.css.injected) and for a custom element (ce.compile.css-injected),
    but never for a custom renderer component (renderer.css.not-injected); otherwise it is returned.
    That it is not also returned when it is injected into a custom element is implementation-defined
    (Annex E, sec-annex-e-styling); the model does as the reference implementation. -/
def cssOut (y : XCtx) : CssOut :=
  if (cssIsInjected y || y.isCustomElement) && !y.isCustomRenderer
  then ⟨none, y.x.c.styles.head?⟩
  else ⟨y.x.c.styles.head?, none⟩

/-- The styles of the component `c` at `p` of a project. -/
def cssOutAt (P : Project) (p : Path) (c : Component) : CssOut :=
  cssOut (ctxOf (P.syn p) (P.st p) (P.jc p) (P.options p) c)

/-! ## Mounting with the instances -/

/-- The result of a mount and the paths of the components of the instances that it creates, in
    order (an instance is recorded before the instances of its template). -/
abbrev Mounted := Except MErr (List HTree × List Path)

/-- `enter` of package 01 for a body with instances. -/
def enterL (cur : Rd) (guest : Option Rd) (body : Rd → Mounted) : Mounted :=
  match guest with
  | none => body cur
  | some g => match place cur g with
    | .inPlace => body g
    | .cannotCross => .error .cannotCross
    | how => (body g).bind fun r => .ok ([.cross how g r.1], r.2)

/-- `Project.mountWith` of package 01 with the instances. -/
def mountWithL (P : Project) (rec : ClientModule → Rd → List Node → Mounted) (cur : Rd) (p : Path) :
    Mounted :=
  match P.file p with
  | some (.component c) => match P.compileClient p c with
    | .error ds => .error (.compile ds)
    | .ok m => (P.instanceRenderer m).bind fun g =>
      (enterL cur g fun r => rec m r m.template).bind fun r => .ok (r.1, p :: r.2)
  | _ => .error (.link "component")

/-- `Project.mountNode` of package 01 with the instances. -/
def mountNodeL (P : Project) (rec : ClientModule → Rd → List Node → Mounted) (m : ClientModule)
    (cur : Rd) : Node → Mounted
  | .text t => .ok ([.text t.data], [])
  | .htmlTag t => match htmlString (P.syn m.path) t.expr with
    | some s => .ok ([.raw s], [])
    | none => .error .unsupported
  | .element e =>
    if !e.attributes.isEmpty then .error .unsupported
    else match e.form with
    | .regular => (rec m cur e.children).bind fun r => .ok ([.el cur e.name r.1], r.2)
    | .component =>
      if !e.children.isEmpty then .error .unsupported
      else match P.link m.path m.imports e.name with
      | some (.component p) => mountWithL P rec cur p
      | _ => .error (.link "component")
    | _ => .error .unsupported
  | _ => .error .unsupported

/-- `Project.mountNodes` of package 01 with the instances. -/
def mountNodesL (P : Project) : Nat → ClientModule → Rd → List Node → Mounted
  | 0, _, _, _ => .error .fuel
  | _ + 1, _, _, [] => .ok ([], [])
  | n + 1, m, cur, x :: xs =>
    (mountNodeL P (mountNodesL P n) m cur x).bind fun a =>
      (mountNodesL P n m cur xs).bind fun b => .ok (a.1 ++ b.1, a.2 ++ b.2)

/-- Mounts the component at `p` (sec-mount), with the instances. -/
def mountCompL (P : Project) (fuel : Nat) (cur : Rd) (p : Path) : Mounted :=
  mountWithL P (mountNodesL P fuel) cur p

/-- The host tree of a result with instances. -/
def fstR (r : Mounted) : Except MErr (List HTree) := r.map (·.1)

theorem fstR_bind {α : Type} (x : Except MErr α) (f : α → Mounted) :
    fstR (x.bind f) = x.bind fun a => fstR (f a) := by
  cases x <;> rfl

theorem bind_fstR {x : Mounted} {β : Type} (f : List HTree → Except MErr β) :
    (fstR x).bind f = x.bind fun a => f a.1 := by
  cases x <;> rfl

theorem enterL_fst (cur : Rd) (g : Option Rd) (body : Rd → Mounted) :
    fstR (enterL cur g body) = enter cur g fun r => fstR (body r) := by
  unfold enterL enter
  cases g with
  | none => rfl
  | some g =>
    dsimp only
    cases place cur g <;> first | rfl | (dsimp only; rw [fstR_bind, bind_fstR]; rfl)

theorem mountWithL_fst (P : Project) (rec : ClientModule → Rd → List Node → Mounted) (cur : Rd)
    (p : Path) : fstR (mountWithL P rec cur p) =
      P.mountWith (fun m r ns => fstR (rec m r ns)) cur p := by
  unfold mountWithL Project.mountWith
  cases P.file p with
  | none => rfl
  | some f =>
    cases f with
    | js es => rfl
    | component c =>
      dsimp only
      cases P.compileClient p c with
      | error ds => rfl
      | ok m =>
        dsimp only
        rw [fstR_bind]
        congr 1
        funext g
        rw [← enterL_fst, fstR_bind]
        cases enterL cur g fun r => rec m r m.template <;> rfl

theorem mountNodeL_fst (P : Project) (rec : ClientModule → Rd → List Node → Mounted)
    (m : ClientModule) (cur : Rd) (x : Node) : fstR (mountNodeL P rec m cur x) =
      P.mountNode (fun m r ns => fstR (rec m r ns)) m cur x := by
  cases x with
  | text t => rfl
  | htmlTag t =>
    unfold mountNodeL Project.mountNode
    dsimp only
    cases htmlString (P.syn m.path) t.expr <;> rfl
  | element e =>
    unfold mountNodeL Project.mountNode
    dsimp only
    split
    · rfl
    · cases e.form with
      | regular => dsimp only; rw [fstR_bind, bind_fstR]; rfl
      | component =>
        dsimp only
        split
        · rfl
        · cases P.link m.path m.imports e.name with
          | none => rfl
          | some v =>
            cases v with
            | component p => exact mountWithL_fst P rec cur p
            | _ => rfl
      | _ => rfl
  | _ => rfl

theorem mountNodesL_fst (P : Project) : ∀ (n : Nat) (m : ClientModule) (cur : Rd) (ns : List Node),
    fstR (mountNodesL P n m cur ns) = P.mountNodes n m cur ns
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl
  | n + 1, m, cur, x :: xs => by
    have ih : (fun m r ns => fstR (mountNodesL P n m r ns)) = P.mountNodes n := by
      funext m r ns; exact mountNodesL_fst P n m r ns
    unfold mountNodesL Project.mountNodes
    rw [← ih, ← mountNodeL_fst, fstR_bind, bind_fstR]
    congr 1
    funext a
    rw [fstR_bind, bind_fstR]
    rfl

/-- **The mount with instances is the mount of package 01** (sec-mount): the same host tree, and the
    same failures. -/
theorem mountCompL_fst (P : Project) (fuel : Nat) (cur : Rd) (p : Path) :
    fstR (mountCompL P fuel cur p) = P.mountComp fuel cur p := by
  unfold mountCompL Project.mountComp
  rw [mountWithL_fst]
  congr 1
  funext m r ns
  exact mountNodesL_fst P fuel m r ns

/-! ## The style elements -/

/-- The number that identifies a component in the style elements: its position in the project. -/
def compId (P : Project) (p : Path) : Nat := P.files.findIdx (·.1 == p)

/-- Whether the component at `p` adds its style sheet to its root node. -/
def injectsAt (P : Project) (p : Path) : Bool :=
  match P.file p with
  | some (.component c) => (cssOutAt P p c).injected.isSome
  | _ => false

/-- The operations on the style elements of the instances `ps` (sec-css-output-injected-client): the
    instance `i` is rendered at a node whose root is `ρ i`. -/
def styleOps (P : Project) (ρ : Nat → SvelteStyle.RootOf) (ps : List Path) :
    List SvelteStyle.CssOp :=
  ps.zipIdx.map fun x => .mount (compId P x.1) (injectsAt P x.1) (ρ x.2)

/-- The style elements after a mount whose instances are `ps`, from the style elements `st`. -/
def stylesAfter (P : Project) (ρ : Nat → SvelteStyle.RootOf) (st : SvelteStyle.Injected)
    (ps : List Path) : SvelteStyle.Injected :=
  SvelteStyle.cssRunOps st (styleOps P ρ ps)

/-- The style elements after operations: the old ones, and one for each mount of a component that
    injects its styles, at the target of its root (css.injected.client, css.output.external). -/
theorem mem_cssRunOps (x : SvelteStyle.StyleTarget × Nat) :
    ∀ (ops : List SvelteStyle.CssOp) (st : SvelteStyle.Injected),
      x ∈ SvelteStyle.cssRunOps st ops ↔
        x ∈ st ∨ ∃ r, .mount x.2 true r ∈ ops ∧ x.1 = SvelteStyle.appendTarget r
  | [], st => by simp [SvelteStyle.cssRunOps]
  | op :: ops, st => by
    have ih := mem_cssRunOps x ops (SvelteStyle.cssStep st op)
    unfold SvelteStyle.cssRunOps at ih ⊢
    rw [List.foldl_cons, ih]
    have hstep : x ∈ SvelteStyle.cssStep st op ↔
        x ∈ st ∨ ∃ r, op = .mount x.2 true r ∧ x.1 = SvelteStyle.appendTarget r := by
      cases op with
      | destroy c r => simp [SvelteStyle.cssStep]
      | mount c inj r =>
        cases inj with
        | false => simp [SvelteStyle.cssStep]
        | true =>
          obtain ⟨t, k⟩ := x
          simp only [SvelteStyle.cssStep, SvelteStyle.appendStyles,
            SvelteStyle.CssOp.mount.injEq, true_and]
          split
          · rename_i hc
            rw [List.contains_iff_mem] at hc
            constructor
            · exact .inl
            · rintro (h | ⟨r', ⟨rfl, rfl⟩, rfl⟩)
              · exact h
              · exact hc
          · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro (h | ⟨rfl, rfl⟩)
              · exact .inl h
              · exact .inr ⟨r, ⟨rfl, rfl⟩, rfl⟩
            · rintro (h | ⟨r', ⟨rfl, rfl⟩, rfl⟩)
              · exact .inl h
              · exact .inr ⟨rfl, rfl⟩
    rw [hstep]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨r, rfl, h⟩) | ⟨r, h, h'⟩)
      · exact .inl h
      · exact .inr ⟨r, .inl rfl, h⟩
      · exact .inr ⟨r, .inr h, h'⟩
    · rintro (h | ⟨r, rfl | h, h'⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨r, rfl, h'⟩)
      · exact .inr ⟨r, h, h'⟩

/-- Components at different paths have different numbers. -/
theorem compId_inj (P : Project) {p q : Path} {f : File} (hp : P.file p = some f)
    (h : compId P p = compId P q) : p = q := by
  have hmem : ∃ x ∈ P.files, (x.1 == p) = true := by
    unfold Project.file at hp
    clear h
    revert hp
    generalize P.files = l
    induction l with
    | nil => intro hp; cases hp
    | cons a l ih =>
      intro hp
      rw [List.lookup] at hp
      split at hp
      · rename_i hc
        have hpa : p = a.1 := by simpa using hc
        exact ⟨a, List.mem_cons_self .., by simp [hpa]⟩
      · obtain ⟨x, hx, hxp⟩ := ih hp
        exact ⟨x, List.mem_cons_of_mem _ hx, hxp⟩
  unfold compId at h
  have hlt := List.findIdx_lt_length_of_exists (xs := P.files) (p := (·.1 == p)) hmem
  have h1 := List.findIdx_getElem (w := hlt)
  have hlt' : P.files.findIdx (·.1 == q) < P.files.length := h ▸ hlt
  have h2 := List.findIdx_getElem (w := hlt')
  have h3 : (P.files[P.files.findIdx (·.1 == p)]'hlt) = (P.files[P.files.findIdx (·.1 == q)]'hlt') := by
    congr 1
  rw [h3] at h1
  have e1 := eq_of_beq h1
  have e2 := eq_of_beq h2
  exact e1.symm.trans e2

/-- **Which style elements a mount adds**: exactly those of the instances whose compiled component
    injects its styles, at the target of the root of the instance. -/
theorem mem_stylesAfter (P : Project) (ρ : Nat → SvelteStyle.RootOf) (st : SvelteStyle.Injected)
    (ps : List Path) (t : SvelteStyle.StyleTarget) {q : Path} {f : File} (hq : P.file q = some f) :
    (t, compId P q) ∈ stylesAfter P ρ st ps ↔
      (t, compId P q) ∈ st ∨
        injectsAt P q = true ∧ ∃ i, ps[i]? = some q ∧ t = SvelteStyle.appendTarget (ρ i) := by
  unfold stylesAfter
  rw [mem_cssRunOps]
  refine or_congr_right ?_
  unfold styleOps
  simp only [List.mem_map, SvelteStyle.CssOp.mount.injEq]
  constructor
  · rintro ⟨r, ⟨⟨p, i⟩, hx, hid, hin, rfl⟩, ht⟩
    have := compId_inj P hq hid.symm
    subst this
    exact ⟨hin, i, List.mk_mem_zipIdx_iff_getElem?.mp hx, ht⟩
  · rintro ⟨hin, i, hi, ht⟩
    exact ⟨ρ i, ⟨(q, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, rfl, hin, rfl⟩, ht⟩

/-! ## renderer.css.not-injected -/

section css
variable (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (base : List OptProp) (async : OptValue)
  (o : ROpt) (filename : String) (c : Component)

/-- **renderer.css.not-injected**, the compiler: a custom renderer component returns its style sheet
    and injects nothing, for every value of the `css` and `customElement` options, and every
    attribute of `<svelte:options>`. -/
theorem css_custom {r : String} (h : (rendererModuleOf syn o filename c).2 = .ok (.module r)) :
    cssOut (ctxOf syn st jc (compileOptions base async o filename) c) = ⟨c.styles.head?, none⟩ := by
  unfold cssOut
  rw [isCustomRenderer_eq syn st jc base async o filename c h]
  simp [isCustom, ctxOf, mkCtx]

/-- **renderer.css.not-injected**, "the CSS is returned by the compiler as with `css: "external"`":
    the styles of a custom renderer component with any other compile options (`base`: `css`,
    `customElement`, ...) are those of the same component compiled as a DOM component with
    `css: "external"` and not as a custom element. -/
theorem css_returned {r : String} (h : (rendererModuleOf syn o filename c).2 = .ok (.module r))
    (base' : List OptProp) (o' : ROpt)
    (hdom : cssIsInjected (ctxOf syn st jc (compileOptions base' async o' filename) c) = false)
    (hce : (ctxOf syn st jc (compileOptions base' async o' filename) c).isCustomElement = false) :
    cssOut (ctxOf syn st jc (compileOptions base async o filename) c) =
      cssOut (ctxOf syn st jc (compileOptions base' async o' filename) c) := by
  rw [css_custom syn st jc base async o filename c h]
  unfold cssOut
  rw [hdom, hce]
  simp [ctxOf, mkCtx]

/-- The contrast: a DOM component with a `<style>` element and `css: "injected"`, or compiled as a
    custom element, injects its style sheet (options.css.injected, ce.compile.css-injected). -/
theorem css_dom {m : RendererModule} (h : (rendererModuleOf syn o filename c).2 = .ok m)
    (hm : isCustom m = false)
    (hi : cssIsInjected (ctxOf syn st jc (compileOptions base async o filename) c) = true ∨
      (ctxOf syn st jc (compileOptions base async o filename) c).isCustomElement = true) :
    cssOut (ctxOf syn st jc (compileOptions base async o filename) c) = ⟨none, c.styles.head?⟩ := by
  unfold cssOut
  rw [isCustomRenderer_eq syn st jc base async o filename c h, hm]
  rcases hi with hi | hi <;> rw [hi] <;> simp [ctxOf, mkCtx]

section option
variable (rest : List OptProp) (v v' : OptValue)

theorem get_css : (compileOptions (⟨"css", v⟩ :: rest) async o filename).get "css" = v := by
  simp [compileOptions, OptValue.get]

theorem get_not_css (k : String) (hk : k ≠ "css") :
    (compileOptions (⟨"css", v⟩ :: rest) async o filename).get k =
      (compileOptions (⟨"css", v'⟩ :: rest) async o filename).get k := by
  have : ("css" == k) = false := by simpa using fun h : "css" = k => hk h.symm
  simp only [compileOptions, OptValue.get, List.find?_cons, this]

theorem validate_css :
    Options.validate (compileOptions (⟨"css", v⟩ :: rest) async o filename) =
      Options.validate (compileOptions (⟨"css", v'⟩ :: rest) async o filename) := by
  have hget := get_not_css async o filename rest v v'
  have hrow : ∀ (k : String) (a : Options.Accept), (k = "css" → a = .css) →
      Options.checkValue a ((compileOptions (⟨"css", v⟩ :: rest) async o filename).get k) =
        Options.checkValue a ((compileOptions (⟨"css", v'⟩ :: rest) async o filename).get k) := by
    intro k a hk
    by_cases he : k = "css"
    · subst he
      rw [hk rfl, get_css, get_css]
      simp only [Options.checkValue, Options.accepts]
      cases v.isDefined <;> cases v'.isDefined <;> rfl
    · rw [hget k he]
  have hfold : ∀ (l : List (String × Options.Accept)),
      (∀ p ∈ l, p.1 = "css" → p.2 = .css) → ∀ acc : List AnyCode,
      l.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a
          ((compileOptions (⟨"css", v⟩ :: rest) async o filename).get k)
        pure (acc ++ w)) acc =
      l.foldlM (m := Except XCode) (fun acc (k, a) => do
        let w ← Options.checkValue a
          ((compileOptions (⟨"css", v'⟩ :: rest) async o filename).get k)
        pure (acc ++ w)) acc := by
    intro l
    induction l with
    | nil => intro _ acc; rfl
    | cons p l ih =>
      intro hl acc
      simp only [List.foldlM_cons]
      rw [hrow p.1 p.2 (hl p (by simp))]
      congr 1
      funext w
      exact ih (fun q hq => hl q (by simp [hq])) w
  refine validate_object_congr _ _ (by simp) (hfold Options.topRows (by decide) []) ?_ ?_ ?_
  · simp only [Options.removedErrors, List.any_cons, List.any_nil]
    unfold compileOptions at hget
    rw [hget "legacy" (by decide), hget "format" (by decide), hget "tag" (by decide),
      hget "sveltePath" (by decide), hget "errorMode" (by decide), hget "varsReport" (by decide)]
  · simp only [Options.removedWarnings, List.filterMap_cons, List.filterMap_nil]
    unfold compileOptions at hget
    rw [hget "loopGuardTimeout" (by decide), hget "enableSourcemap" (by decide),
      hget "hydratable" (by decide)]
  · simp only [Options.otherWarnings]
    unfold compileOptions at hget
    rw [hget "accessors" (by decide), hget "immutable" (by decide), hget "generate" (by decide)]

theorem ofCompile_css :
    CheckOptions.ofCompile (compileOptions (⟨"css", v⟩ :: rest) async o filename) =
      CheckOptions.ofCompile (compileOptions (⟨"css", v'⟩ :: rest) async o filename) := by
  have hget := get_not_css async o filename rest v v'
  unfold CheckOptions.ofCompile
  rw [hget "runes" (by decide), hget "customElement" (by decide), hget "experimental" (by decide)]

theorem compileOptionsDiags_css (val : Except XCode (List AnyCode)) (ce : OptValue)
    (cr : List XDiagnostic) (hv : cssAccepted v = true) (hv' : cssAccepted v' = true) :
    compileOptionsDiags c val v ce cr = compileOptionsDiags c val v' ce cr := by
  unfold compileOptionsDiags
  cases val with
  | error e => rfl
  | ok ws =>
    dsimp only
    congr 3
    split
    · rfl
    · exact (ite_eq_left hv).trans (ite_eq_left hv').symm

/-- **renderer.restrict.css-injected**, the compile option: two accepted values of the `css` option
    (absent, `"external"`, `"injected"`, or a function that returns one of them) give the same errors and
    warnings, for every component, renderer option and other option. So `css: "injected"` is accepted
    in a custom renderer component exactly when `css: "external"` is, and `css_custom` says that it
    has no effect. -/
theorem css_option_checked (filtered : List String)
    (hv : cssAccepted v = true) (hv' : cssAccepted v' = true) :
    checkAll syn st jc (compileOptions (⟨"css", v⟩ :: rest) async o filename) filtered c =
      checkAll syn st jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename) filtered c := by
  have hget := get_not_css async o filename rest v v'
  have hco := ofCompile_css async o filename rest v v'
  have hrules : ∀ x : Ctx,
      (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).rules =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).rules := by
    intro x
    have hce : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).ceOption =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).ceOption := by
      unfold XCtx.ceOption
      dsimp only
      rw [hget "customElement" (by decide)]
    have hcr : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).isCustomRenderer =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).isCustomRenderer := by
      unfold XCtx.isCustomRenderer
      dsimp only
      rw [hget "experimental" (by decide)]
      rfl
    have h1 : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).checkCompileOptions =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).checkCompileOptions := by
      have key : ∀ co, (XCtx.mk x jc co).checkCompileOptions =
          compileOptionsDiags x.c (Options.validate co) (co.get "css") (co.get "customElement")
            (match (co.get "experimental").get "customRenderer" with
             | .function r => match r with
               | .string _ | .null => []
               | _ => [xdiag .options_invalid_value noSpan]
             | _ => []) := fun _ => rfl
      rw [key, key, validate_css async o filename rest v v', hget "customElement" (by decide),
        hget "experimental" (by decide), get_css, get_css]
      exact compileOptionsDiags_css x.c v v' _ _ _ hv hv'
    have h2 : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).checkOptionsAttributes =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).checkOptionsAttributes := by
      unfold XCtx.checkOptionsAttributes
      rw [hce]
      dsimp only
      rw [hget "experimental" (by decide)]
      rfl
    have h3 : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).checkCustomElementProps =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).checkCustomElementProps := by
      unfold XCtx.checkCustomElementProps XCtx.isCustomElement
      rw [hce]
      rfl
    have h4 : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).checkTags =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).checkTags := by
      unfold XCtx.checkTags
      rw [hcr]
      have hrd := fun t => renderDiags_co x jc
        (compileOptions (⟨"css", v⟩ :: rest) async o filename)
        (compileOptions (⟨"css", v'⟩ :: rest) async o filename) t
      have hdd := fun t => debugDiags_co x jc
        (compileOptions (⟨"css", v⟩ :: rest) async o filename)
        (compileOptions (⟨"css", v'⟩ :: rest) async o filename) t
      simp only [hrd, hdd]
      rfl
    have h5 : (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).checkCustomRenderer =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).checkCustomRenderer := by
      unfold XCtx.checkCustomRenderer
      rw [hcr]
      rfl
    unfold XCtx.rules
    rw [h1, h2, h3, h4, h5]
    rfl
  have hcr : ∀ x : Ctx,
      (XCtx.mk x jc (compileOptions (⟨"css", v⟩ :: rest) async o filename)).isCustomRenderer =
        (XCtx.mk x jc (compileOptions (⟨"css", v'⟩ :: rest) async o filename)).isCustomRenderer := by
    intro x
    unfold XCtx.isCustomRenderer
    dsimp only
    rw [hget "experimental" (by decide)]
    rfl
  unfold checkAll
  simp only [hco, hrules, hcr]

open SvelteStatic.Unified in
/-- `css_option_checked` for the unified check, the function that the command runs. -/
theorem css_option_unified (u : UInput) (hv : cssAccepted v = true) (hv' : cssAccepted v' = true) :
    checkUnifiedFull
        { u with compileOptions := compileOptions (⟨"css", v⟩ :: rest) async o filename } c =
      checkUnifiedFull
        { u with compileOptions := compileOptions (⟨"css", v'⟩ :: rest) async o filename } c := by
  unfold checkUnifiedFull checkUnified UInput.ctx
  dsimp only
  rw [ofCompile_css async o filename rest v v', css_option_checked _ _ _ _ _ _ _ _ v v' _ hv hv']

end option

end css

/-- **renderer.css.not-injected**, instances: whatever instances `ps` are created, in any order and
    any number, by any templates (blocks, snippets, dynamic components and crossings included), and
    whatever the roots of the instances are (documents, shadow roots, detached nodes), no style
    element is added for a custom renderer component, whatever the `css` and `customElement` options
    are. -/
theorem instances_not_injected (P : Project) (ps : List Path) (ρ : Nat → SvelteStyle.RootOf)
    (st : SvelteStyle.Injected) (q : Path) (c : Component) (hq : P.file q = some (.component c))
    {r : String} (hr : (P.rendererModule q c).2 = .ok (.module r)) (t : SvelteStyle.StyleTarget) :
    (t, compId P q) ∈ stylesAfter P ρ st ps ↔ (t, compId P q) ∈ st := by
  have hin : injectsAt P q = false := by
    unfold injectsAt cssOutAt
    rw [hq]
    dsimp only
    unfold Project.options
    rw [css_custom (P.syn q) (P.st q) (P.jc q) P.base P.async P.opt (fileName q) c hr]
    rfl
  rw [mem_stylesAfter P ρ st ps t hq, hin]
  simp

/-- `instances_not_injected` for the instances of a mount of a project (`mountCompL`, the mount of
    package 01), with any current renderer. -/
theorem mount_not_injected (P : Project) (fuel : Nat) (cur : Rd) (p : Path) (hs : List HTree)
    (ps : List Path) (_ : mountCompL P fuel cur p = .ok (hs, ps)) (ρ : Nat → SvelteStyle.RootOf)
    (st : SvelteStyle.Injected) (q : Path) (c : Component) (hq : P.file q = some (.component c))
    {r : String} (hr : (P.rendererModule q c).2 = .ok (.module r)) (t : SvelteStyle.StyleTarget) :
    (t, compId P q) ∈ stylesAfter P ρ st ps ↔ (t, compId P q) ∈ st :=
  instances_not_injected P ps ρ st q c hq hr t

/-- The contrast: every instance of a DOM component with styles and `css: "injected"` has its style
    element, also inside a custom renderer component or around one. -/
theorem mount_injected (P : Project) (ps : List Path) (ρ : Nat → SvelteStyle.RootOf)
    (st : SvelteStyle.Injected) (q : Path) (c : Component) (hq : P.file q = some (.component c))
    {m : RendererModule} (hr : (P.rendererModule q c).2 = .ok m) (hm : isCustom m = false)
    (hi : cssIsInjected (ctxOf (P.syn q) (P.st q) (P.jc q) (P.options q) c) = true)
    (hsty : c.styles ≠ []) (i : Nat) (hp : ps[i]? = some q) :
    (SvelteStyle.appendTarget (ρ i), compId P q) ∈ stylesAfter P ρ st ps := by
  rw [mem_stylesAfter P ρ st ps _ hq]
  refine .inr ⟨?_, i, hp, rfl⟩
  unfold injectsAt cssOutAt
  rw [hq]
  dsimp only
  unfold Project.options at hi ⊢
  rw [css_dom (P.syn q) (P.st q) (P.jc q) P.base P.async P.opt (fileName q) c hr hm (.inl hi)]
  cases hs : c.styles with
  | nil => exact absurd hs hsty
  | cons a l => rfl

open SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext SvelteElements.CE.CEInt in
/-- **renderer.css.not-injected**, custom elements (renderer.ce.crossing): in a document with custom
    elements of any classes, nested in any way, whatever the program does with them (`drun`), the
    style sheet of a class whose component is a custom renderer component is never in a root node:
    neither in the shadow root of an element nor in the document. `hcss` says that the class adds
    styles when its compiled component injects them. -/
theorem custom_element_not_injected {V : Type} [BEq V] (cls : Nat → Cls V)
    (hs : List (Nat × ShadowCfg × Root)) (ops : List (Nat × XOp V)) (d : Doc V)
    (h : drun cls (Doc.new hs) ops = .ok d) (P : Project) (q : Path) (c : Component) (k : Nat)
    (hcss : (cls k).css = (cssOutAt P q c).injected.isSome) {r : String}
    (hr : (P.rendererModule q c).2 = .ok (.module r)) (root : Root) : (root, k) ∉ d.styled := by
  intro hk
  have hin : (cls k).css = false := by
    rw [hcss]
    unfold cssOutAt Project.options
    rw [css_custom (P.syn q) (P.st q) (P.jc q) P.base P.async P.opt (fileName q) c hr]
    rfl
  have := ((doc_style_once cls hs ops d h root).2 k).mp hk
  unfold effSeq at this
  rw [mem_firsts] at this
  rcases this with h' | h'
  · cases h'
  · unfold effK at h'
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp h'
    split at hx
    · split at hx
      · rename_i hc
        cases hx
        exact absurd (hin.symm.trans hc.2) (by decide)
      · cases hx
    · cases hx

end SvelteElements.Pkg22CustomRenderers02
