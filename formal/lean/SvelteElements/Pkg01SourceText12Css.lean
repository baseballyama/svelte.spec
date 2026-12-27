/-
  Annex D.12 (SvelteElements), package "01-source-text-12": the option `css` (options.css.injected,
  options.css.external).

  A component has the compile option `css` and the options record of its `<svelte:options>`
  (`SvelteStatic.Pkg01SourceText09.Record`, the result of SvelteOptionsRecord). `isInjected` is
  ResolveComponentOptions for `css`: the attribute wins, then the compile option, then `"external"`.
  `Src.comp` is the component of the model of styling (`SvelteStyle/Pkg17Styling10*.lean`), which compiles
  it (`compile`, `Compiled.returned`), mounts it into a page (`run`) and renders it on the server
  (`serverHead`). `css_injected` and `css_external` put the parts of the two requirements together: the
  result of the compiler, the client and the server.
-/
import SvelteStyle.Pkg17Styling10Inject
import SvelteStatic.Pkg01SourceText09

namespace SvelteElements.Pkg01SourceText12.Css

open SvelteStyle SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07 SvelteStyle.Pkg17Styling10
open SvelteStatic.Pkg01SourceText09 (Record)

set_option autoImplicit false

/-- The values of the compile option `css` (sec-compile-options-list). -/
inductive CssOpt where
  | injected
  | external
deriving DecidableEq, Repr

/-- The resolved option `css` is `"injected"` (sec-resolvecomponentoptions): with a `css` attribute, whose
    only value is `"injected"` (options.element.css-value), else with the compile option. -/
def isInjected (o : Option CssOpt) (r : Record) : Bool := match r.css with
  | some s => s == "injected"
  | none => o == some .injected

/-- A component with its compile option `css` and its options record. The field `injected` of `base` is not
    used. -/
structure Src where
  opt : Option CssOpt := none
  record : Record := {}
  base : Comp

/-- The component with the resolved option. -/
def Src.comp (k : Src) : Comp := { k.base with injected := isInjected k.opt k.record }

theorem comp_get {srcs : List Src} {c : Nat} {k : Src} (h : srcs[c]? = some k) :
    (srcs.map Src.comp)[c]? = some k.comp := by
  rw [List.getElem?_map, h]; rfl

/-- **`css: "injected"`** (options.css.injected), by the attribute or by the compile option, for every component
    `k` of a set of components: the compiler returns no style sheet; when an instance of it is mounted at a
    node of a document, itself (`c' = c`) or in the output of another component, the head of the document
    has its effective style sheet once the effects have run, and the rules apply to the elements that they
    match; and the `head` of server rendering has it exactly if the component was rendered, once. -/
theorem css_injected (srcs : List Src) (c' : Nat) (k : Src) (hk : srcs[c']? = some k)
    (hi : isInjected k.opt k.record = true) (hce : k.base.customElement = false) :
    (compile k.comp).returned = none ∧
    (∀ (s : St) (t r h : Nat) (d : DN), Free s.nodes → s.pend = [] → RootIs s.nodes t r → s.nodes[r]? = some d →
      d.kind = .doc → headOf s.nodes r = some h → ∀ (c : Nat) (body : List Out), c' ∈ c :: instsL body →
      let cs := (srcs.map Src.comp).map compile
      let ns' := (run cs s [.mount t c body, .flush]).nodes
      HasStyle ns' h k.comp.content ∧
      ∀ ext (o : Opq Own) (T : Tree Own) (R : FlatRule), R ∈ effectiveG k.comp.sheet k.comp.marks →
        ∀ p ∈ treePos [] (view cs k.comp.scope T), ∀ w, p.info.src = some w → applies o R p = true →
          ∀ prop ∈ R.props, prop ∈ propsFor cs o (sheetsOf ns' ext r) T w) ∧
    (∀ (content : List String) (l : List Nat),
      (.inr c' ∈ serverHead content (rendered ((srcs.map Src.comp).map compile) l) ↔ c' ∈ l) ∧
      ((serverHead content (rendered ((srcs.map Src.comp).map compile) l)).count (.inr c') = 1 ↔ c' ∈ l)) := by
  have hget := comp_get hk
  have hin : k.comp.injected = true := hi
  refine ⟨external_applies.1.mpr (.inl hin), ?_, ?_⟩
  · intro s t r h d hf hp hr hd hdk hh c body hc
    obtain ⟨h1, _, h3⟩ := injected_client hf hp hr hd hdk hh c body c' k.comp hc hget (.inl hin)
    exact ⟨h1, h3⟩
  · intro content l
    have h1 := external_server (comps := srcs.map Src.comp) content l c' hget
    have h2 : c' ∈ l ∧ k.comp.injected = true ∧ k.comp.customElement = false ↔ c' ∈ l :=
      ⟨fun h => h.1, fun h => ⟨h, hin, hce⟩⟩
    refine ⟨h1.trans h2, ?_⟩
    rw [(serverHead_spec content (rendered ((srcs.map Src.comp).map compile) l) c').1, ← mem_serverHead]
    exact h1.trans h2

/-- **`css: "external"`** (options.css.external), the default, for every component `k` that is not compiled as a
    custom element: the compiler returns its effective style sheet; no sequence of mounts, hydrations,
    destructions, moves and flushes in which only such components are instantiated adds a `style` element to
    any node or removes one; beside other components, a new style element comes from an instance of a
    component whose style sheet is injected; and the `head` of server rendering never has the style sheet. -/
theorem css_external (srcs : List Src) (c : Nat) (k : Src) (hk : srcs[c]? = some k)
    (hi : isInjected k.opt k.record = false) (hce : k.base.customElement = false) :
    (compile k.comp).returned = some k.comp.content ∧
    (∀ (s : St), Free s.nodes → s.pend = [] → ∀ (ops : List Op) (u : Nat),
      ((∀ c' ∈ created ops, ∀ k', srcs[c']? = some k' →
          isInjected k'.opt k'.record = false ∧ k'.base.customElement = false) →
        stylesIn (run ((srcs.map Src.comp).map compile) s ops).nodes u = stylesIn s.nodes u) ∧
      ∀ x ∈ stylesIn (run ((srcs.map Src.comp).map compile) s ops).nodes u, x ∈ stylesIn s.nodes u ∨
        ∃ c' k', c' ≠ c ∧ c' ∈ created ops ∧ srcs[c']? = some k' ∧ k'.comp.content = x ∧
          (isInjected k'.opt k'.record = true ∨ k'.base.customElement = true)) ∧
    (∀ (content : List String) (l : List Nat),
      .inr c ∉ serverHead content (rendered ((srcs.map Src.comp).map compile) l)) := by
  have hget := comp_get hk
  have hin : k.comp.injected = false := hi
  refine ⟨((external_applies (k := k.comp)).2 hin hce).1, ?_, ?_⟩
  · intro s hf hp ops u
    refine ⟨fun h => external_client hf hp ops (fun c' hc' k' hk' => ?_) u, fun x hx => ?_⟩
    · rw [List.getElem?_map, Option.map_eq_some_iff] at hk'
      obtain ⟨k0, h1, rfl⟩ := hk'
      exact h c' hc' k0 h1
    · rcases style_origin _ u x ops s hx with h | ⟨c', k', h1, h2, h3⟩
      · exact .inl h
      · right
        rcases h1 with ⟨h1, hinj⟩ | ⟨q, hq, _⟩
        · have h2' := h2
          rw [List.getElem?_map, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at h2
          obtain ⟨k0, h4, rfl⟩ := h2
          have h5 : isInjected k0.opt k0.record = true ∨ k0.base.customElement = true := by
            have : (compile k0.comp).injects = true := by
              simpa only [injects, h2', Function.comp, Option.map_some, Option.getD_some] using hinj
            simpa [compile, Compiled.injects, Src.comp] using this
          refine ⟨c', k0, ?_, h1, h4, h3, h5⟩
          rintro rfl
          rw [hk] at h4; cases h4
          rcases h5 with h5 | h5
          · rw [hi] at h5; cases h5
          · rw [hce] at h5; cases h5
        · rw [hp] at hq; cases hq
  · intro content l h
    have := (external_server (comps := srcs.map Src.comp) content l c hget).mp h
    rw [hin] at this; exact absurd this.2.1 (by decide)

end SvelteElements.Pkg01SourceText12.Css
