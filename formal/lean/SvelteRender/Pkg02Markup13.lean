/-
  Annex D.6 (SvelteRender), package 02-markup-13: the classification of the elements of a template
  (sec-namespace-classification), as rules over the nodes that enclose an element.

  The nodes that enclose a fragment or an element are given innermost first (`up`). `Nearest`, `SvgByAncestry` and
  `IsSvgElement` are the definitions of sec-issvgelement, written as inductive relations over `up`; they do not refer to
  the contexts of the lowering. `Ctx` says what a context of the lowering (`FCtx`) must know of `up`, and `below_ctx`
  proves, by induction over the path, that the lowering gives every fragment at any depth of a template such a context.
  `cls_svg`, `cls_mathml` and `cls_html`: the classification that the lowering uses (`clsU`) is then the one of the
  relations, for every element of every fragment.

  Clause references: sec-namespace-classification, sec-issvgelement, sec-svelteelementnamespace.
-/
import SvelteRender.Pkg02Markup12Reqs

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup12 (Child Below headCtx dynNs)

/-! ## The enclosing elements -/

/-- A node is a regular element (sec-elements-syntax). -/
def isRegular : Node → Bool
  | .element e => e.form == .regular
  | _ => false

/-- A node is a `svelte:head` element. It is only valid at the root of a component, so nothing of the component
    encloses its content as a parent element (sec-svelte-head). -/
def isHead : Node → Bool
  | .element e => e.form == .special .head
  | _ => false

/-- A node through which the walk of sec-content-restrictions goes: a block or `svelte:boundary`. It stops at components,
    `svelte:element`, `svelte:fragment` and snippet blocks (sec-issvgelement). -/
def passes : Node → Bool
  | .ifBlock _ | .eachBlock _ | .awaitBlock _ | .keyBlock _ => true
  | .element e => e.form == .special .boundary
  | _ => false

/-- `e` is the nearest enclosing regular element of a place that the nodes `up` enclose, innermost first, found through
    blocks, snippet blocks, components and special elements; `rest` are the nodes that enclose `e` (sec-issvgelement). -/
inductive Nearest : List Node → Element → List Node → Prop
  | here {e : Element} {up : List Node} : e.form = .regular → Nearest (.element e :: up) e up
  | through {m : Node} {up : List Node} {e : Element} {rest : List Node} :
      isRegular m = false → isHead m = false → Nearest up e rest → Nearest (m :: up) e rest

/-- A place has an enclosing regular element in its component (sec-elementnamespace step 1). -/
def Enclosed (up : List Node) : Prop := ∃ e rest, Nearest up e rest

/-- The nearest enclosing regular element of a place in its component is an `annotation-xml` element (sec-elementnamespace
    step 2). -/
def InAnnotation (up : List Node) : Prop := ∃ e rest, Nearest up e rest ∧ e.name = "annotation-xml"

/-- A place has a nearest enclosing regular element in the sense of sec-content-restrictions (sec-issvgelement
    step 2). -/
inductive Restricted : List Node → Prop
  | here {e : Element} {up : List Node} : e.form = .regular → Restricted (.element e :: up)
  | through {m : Node} {up : List Node} : passes m = true → Restricted up → Restricted (m :: up)

/-- IsSvgElementByAncestry (sec-issvgelement) of an element named `name` that the nodes `up` enclose. -/
inductive SvgByAncestry : List Node → String → Prop
  | name {up : List Node} {name : String} : name ∈ Markup.svgNames → SvgByAncestry up name
  | parent {up : List Node} {name : String} {e : Element} {rest : List Node} : name = "a" ∨ name = "title" →
      Nearest up e rest → SvgByAncestry rest e.name → SvgByAncestry up name

/-- IsSvgElement (sec-issvgelement) of the element `e` that the nodes `up` enclose. -/
inductive IsSvgElement : List Node → Element → Prop
  | ancestry {up : List Node} {e : Element} : SvgByAncestry up e.name → IsSvgElement up e
  | child {up : List Node} {e k : Element} : e.name = "a" → ¬ Restricted up → .element k ∈ e.children →
      k.form = .regular → k.name ≠ "svg" → IsSvgElement (.element e :: up) k → IsSvgElement up e

/-- IsMathMLElement (sec-namespace-classification). -/
def IsMathMLElement (e : Element) : Prop := e.name ∈ Markup.mathNames

theorem form_regular {e : Element} : (e.form == .regular) = true ↔ e.form = .regular := by
  cases h : e.form with
  | special k => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ => first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem regular_true {e : Element} (h : e.form = .regular) : isRegular (.element e) = true := form_regular.mpr h

theorem head_false {e : Element} (h : e.form = .regular) : isHead (.element e) = false := by
  simp only [isHead, h]; rfl

/-- A place has at most one nearest enclosing regular element (sec-issvgelement). -/
theorem Nearest.unique {up : List Node} {e e' : Element} {r r' : List Node} (h : Nearest up e r) (h' : Nearest up e' r') :
    e = e' ∧ r = r' := by
  induction h with
  | here hr =>
    cases h' with
    | here => exact ⟨rfl, rfl⟩
    | through hm => rw [regular_true hr] at hm; cases hm
  | through hm _ _ ih =>
    cases h' with
    | here hr => rw [regular_true hr] at hm; cases hm
    | through _ _ h2 => exact ih h2

/-! ## The contexts of the lowering -/

/-- What a context of the lowering knows of the nodes `up` that enclose its fragment (sec-namespace-classification,
    sec-elementnamespace, sec-svelteelementnamespace step 3); `o` is the namespace of the `namespace` option. -/
structure Ctx (o : Ns) (f : FCtx) (up : List Node) : Prop where
  encl : ∀ n, f.encl = some n ↔ ∃ e rest, Nearest up e rest ∧ e.name = n
  anc : f.cls.anc = some true ↔ ∃ e rest, Nearest up e rest ∧ SvgByAncestry rest e.name
  restricted : f.cls.crParent = true ↔ Restricted up
  seCls : f.cls.seCls = clsOfNs o
  opt : f.optNs = o

theorem Ctx.enclosed {o : Ns} {f : FCtx} {up : List Node} (h : Ctx o f up) : f.encl.isSome = true ↔ Enclosed up := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨n, h1⟩ => let ⟨e, r, h2, _⟩ := (h.encl n).mp h1; ⟨e, r, h2⟩, fun ⟨e, r, h1⟩ => ⟨_, (h.encl _).mpr ⟨e, r, h1, rfl⟩⟩⟩

theorem nearest_through {m : Node} {up : List Node} (h1 : isRegular m = false) (h2 : isHead m = false) {e : Element}
    {rest : List Node} : Nearest (m :: up) e rest ↔ Nearest up e rest := by
  constructor
  · intro h
    cases h with
    | here hr => rw [regular_true hr] at h1; cases h1
    | through _ _ h => exact h
  · exact .through h1 h2

theorem nearest_here {e : Element} (h : e.form = .regular) {up : List Node} {e' : Element} {rest : List Node} :
    Nearest (.element e :: up) e' rest ↔ e' = e ∧ rest = up := by
  constructor
  · intro h'
    exact ⟨((Nearest.here h).unique h').1.symm, ((Nearest.here h).unique h').2.symm⟩
  · rintro ⟨rfl, rfl⟩; exact .here h

theorem nearest_head {m : Node} (h : isHead m = true) {up : List Node} {e : Element} {rest : List Node} :
    ¬ Nearest (m :: up) e rest := by
  intro h'
  cases h' with
  | here hr => rw [head_false hr] at h; cases h
  | through _ h2 => rw [h] at h2; cases h2

theorem restricted_stop {m : Node} (h1 : isRegular m = false) (h2 : passes m = false) {up : List Node} :
    ¬ Restricted (m :: up) := by
  intro h
  cases h with
  | here hr => rw [regular_true hr] at h1; cases h1
  | through hp => rw [h2] at hp; cases hp

theorem restricted_through {m : Node} (h1 : isRegular m = false) (h2 : passes m = true) {up : List Node} :
    Restricted (m :: up) ↔ Restricted up := by
  constructor
  · intro h
    cases h with
    | here hr => rw [regular_true hr] at h1; cases h1
    | through _ h => exact h
  · exact .through h2

/-- IsSvgElementByAncestry as the lowering computes it (`svgByAnc`) is that of the relation (ns.svg-names,
    ns.svg-a-title). -/
theorem svgByAnc_iff {o : Ns} {f : FCtx} {up : List Node} (h : Ctx o f up) (name : String) :
    svgByAnc f.cls.anc name = true ↔ SvgByAncestry up name := by
  unfold svgByAnc
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact .name h1
    · obtain ⟨e, rest, h3, h4⟩ := h.anc.mp h2
      exact .parent h1 h3 h4
  · intro h1
    cases h1 with
    | name h1 => exact .inl h1
    | parent h1 h3 h4 => exact .inr ⟨h1, h.anc.mpr ⟨_, _, h3, h4⟩⟩

/-- A context below a node that keeps the enclosing elements (blocks, `svelte:boundary`). -/
theorem ctx_below {o : Ns} {f : FCtx} {up : List Node} (h : Ctx o f up) (fns : Ns) {m : Node} (h1 : isRegular m = false)
    (h2 : isHead m = false) (h3 : passes m = true) : Ctx o (f.below fns) (m :: up) where
  encl := by simp only [FCtx.below, nearest_through h1 h2]; exact h.encl
  anc := by simp only [FCtx.below, nearest_through h1 h2]; exact h.anc
  restricted := by simp only [FCtx.below, restricted_through h1 h3]; exact h.restricted
  seCls := h.seCls
  opt := h.opt

/-- A context below a component, a snippet block or `svelte:element`: the ancestry goes through them, the content
    restrictions stop at them (sec-issvgelement). -/
theorem ctx_reset {o : Ns} {f : FCtx} {up : List Node} (h : Ctx o f up) (fns : Ns) {m : Node} (h1 : isRegular m = false)
    (h2 : isHead m = false) (h3 : passes m = false) : Ctx o (f.resetC fns) (m :: up) where
  encl := by simp only [FCtx.resetC, FCtx.below, nearest_through h1 h2]; exact h.encl
  anc := by simp only [FCtx.resetC, FCtx.below, ClsCtx.reset, nearest_through h1 h2]; exact h.anc
  restricted := by
    simp only [FCtx.resetC, ClsCtx.reset, Bool.false_eq_true, false_iff]
    exact restricted_stop h1 h3
  seCls := h.seCls
  opt := h.opt

/-! ## The fragments of a template and what encloses them -/

/-- What encloses a fragment directly below the node `m` (sec-fragments-syntax), innermost first: `m`, and for a snippet
    block in the content of a component or `svelte:boundary` the snippet block in it. `f` and `fns` are the context and the
    namespace of the fragment of `m`, `g` and `q` the context and the parent of the fragment `c` (`Child`). -/
inductive Step (f : FCtx) (fns : Ns) (m : Node) : List Node → FCtx → PKind → List Node → Prop
  | node {g : FCtx} {q : PKind} {c : List Node} : Child f fns m g q c →
      (q ≠ .rootLike ∨ (∃ b, m = .snippetBlock b) ∨ ∃ e, m = .element e ∧ e.form = .component) → Step f fns m [m] g q c
  | snippet {e : Element} {b : SnippetBlock} : m = .element e → e.form = .component ∨ e.form = .special .boundary →
      .snippetBlock b ∈ e.children → Step f fns m [.snippetBlock b, m] (f.resetC fns) .rootLike b.body

theorem Step.child {f : FCtx} {fns : Ns} {m : Node} {ms : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Step f fns m ms g q c) : Child f fns m g q c := by
  cases h with
  | node h => exact h
  | snippet he hf hb => subst he; exact .snippetOf _ _ hf hb

/-- Every fragment below a node is reached by a step (sec-fragments-syntax). -/
theorem Step.of_child {f : FCtx} {fns : Ns} {m : Node} {g : FCtx} {q : PKind} {c : List Node} (h : Child f fns m g q c) :
    ∃ ms, Step f fns m ms g q c := by
  cases h with
  | snippetOf e b he hb => exact ⟨_, .snippet rfl he hb⟩
  | snippet b => exact ⟨_, .node (.snippet b) (.inr (.inl ⟨b, rfl⟩))⟩
  | component e he hp => exact ⟨_, .node (.component e he hp) (.inr (.inr ⟨e, rfl, he⟩))⟩
  | regular e he => exact ⟨_, .node (.regular e he) (.inl (by simp))⟩
  | ifBranch b br hb => exact ⟨_, .node (.ifBranch b br hb) (.inl (by simp))⟩
  | ifElse b _ hn ha => exact ⟨_, .node (.ifElse b _ hn ha) (.inl (by simp))⟩
  | eachBody b => exact ⟨_, .node (.eachBody b) (.inl (by simp))⟩
  | eachElse b _ hx => exact ⟨_, .node (.eachElse b _ hx) (.inl (by simp))⟩
  | keyBody b => exact ⟨_, .node (.keyBody b) (.inl (by simp))⟩
  | pending b _ hp => exact ⟨_, .node (.pending b _ hp) (.inl (by simp))⟩
  | thenBody b c hc => exact ⟨_, .node (.thenBody b c hc) (.inl (by simp))⟩
  | catchBody b c hc => exact ⟨_, .node (.catchBody b c hc) (.inl (by simp))⟩
  | dynamic e s he hs => exact ⟨_, .node (.dynamic e s he hs) (.inl (by simp))⟩
  | boundary e he => exact ⟨_, .node (.boundary e he) (.inl (by simp))⟩
  | head e he ht => exact ⟨_, .node (.head e he ht) (.inl (by simp))⟩

/-- `c` is a fragment, at any depth, of the fragment `l0` with the context `f0` and the parent `p0`
    (sec-fragments-syntax); the nodes `up` enclose it, innermost first; `g` and `q` are its context and its parent. -/
inductive Inside (f0 : FCtx) (p0 : PKind) (l0 : List Node) : List Node → FCtx → PKind → List Node → Prop
  | root : Inside f0 p0 l0 [] f0 p0 l0
  | step {up ms : List Node} {f g : FCtx} {p q : PKind} {l c : List Node} {m : Node} : Inside f0 p0 l0 up f p l → m ∈ l →
      Step f (fragNs f.cls f.inh p l) m ms g q c → Inside f0 p0 l0 (ms ++ up) g q c

theorem below_snoc {f : FCtx} {p : PKind} {l as : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Below f p l as g q c) {m : Node} {g' : FCtx} {q' : PKind} {c' : List Node} (hm : m ∈ c)
    (hc : Child g (fragNs g.cls g.inh q c) m g' q' c') : Below f p l (as ++ [m]) g' q' c' := by
  induction h with
  | here => exact .sub hm hc (.here _ _ _)
  | sub hm1 hc1 _ ih => exact .sub hm1 hc1 (ih hm hc)

/-- The fragments are those that `Pkg02Markup12.lower_every` speaks about (sec-fragments-syntax). -/
theorem Inside.toBelow {f0 : FCtx} {p0 : PKind} {l0 up : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Inside f0 p0 l0 up g q c) : ∃ as, Below f0 p0 l0 as g q c := by
  induction h with
  | root => exact ⟨[], .here _ _ _⟩
  | step _ hm hs ih => obtain ⟨as, h⟩ := ih; exact ⟨_, below_snoc h hm hs.child⟩

/-- And every fragment that `Pkg02Markup12.lower_every` speaks about is one of them (sec-fragments-syntax). -/
theorem Inside.ofBelow {f0 : FCtx} {p0 : PKind} {l0 as : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Below f0 p0 l0 as g q c) : ∃ up, Inside f0 p0 l0 up g q c := by
  have key : ∀ {f : FCtx} {p : PKind} {l as : List Node} {g : FCtx} {q : PKind} {c : List Node}, Below f p l as g q c →
      ∀ {up : List Node}, Inside f0 p0 l0 up f p l → ∃ up', Inside f0 p0 l0 up' g q c := by
    intro f p l as g q c h
    induction h with
    | here => exact fun h => ⟨_, h⟩
    | sub hm hc _ ih => exact fun h => let ⟨_, hs⟩ := Step.of_child hc; ih (.step h hm hs)
  exact key h .root

theorem regular_not {e : Element} {k : ElementForm} (h1 : e.form = k) (h2 : k ≠ .regular) :
    isRegular (.element e) = false := by
  simp only [isRegular, h1]; cases k <;> first | rfl | exact absurd rfl h2

/-- **Every step down a template gives a context of the enclosing nodes** (sec-namespace-classification). -/
theorem step_ctx {o : Ns} {f : FCtx} {up : List Node} (h : Ctx o f up) {fns : Ns} {m : Node} {ms : List Node} {g : FCtx}
    {q : PKind} {c : List Node} (hc : Step f fns m ms g q c) : Ctx o g (ms ++ up) := by
  have elt : ∀ {e : Element} {k : ElementForm}, e.form = k → k ≠ .regular → isRegular (.element e) = false := regular_not
  cases hc with
  | snippet he hf _ =>
    subst he
    -- the walk of the content restrictions stops at the snippet block
    have h1 : ∀ e : Element, e.form = .component ∨ e.form = .special .boundary →
        isRegular (.element e) = false ∧ isHead (.element e) = false := by
      rintro e (he | he) <;> simp only [isRegular, isHead, he] <;> exact ⟨rfl, rfl⟩
    obtain ⟨h2, h3⟩ := h1 _ hf
    refine ⟨?_, ?_, ?_, h.seCls, h.opt⟩
    · simp only [FCtx.resetC, FCtx.below, List.cons_append, List.nil_append,
        nearest_through (m := .snippetBlock _) rfl rfl, nearest_through h2 h3]
      exact h.encl
    · simp only [FCtx.resetC, FCtx.below, ClsCtx.reset, List.cons_append, List.nil_append,
        nearest_through (m := .snippetBlock _) rfl rfl, nearest_through h2 h3]
      exact h.anc
    · simp only [FCtx.resetC, ClsCtx.reset, Bool.false_eq_true, false_iff]
      exact restricted_stop rfl rfl
  | node hc hq =>
    cases hc with
    | regular e he =>
      refine ⟨?_, ?_, ?_, h.seCls, h.opt⟩
      · intro n
        simp only [FCtx.inside, Option.some.injEq]
        exact ⟨fun h1 => ⟨e, up, .here he, h1⟩, fun ⟨_, _, h1, h2⟩ => ((nearest_here he).mp h1).1 ▸ h2⟩
      · simp only [FCtx.inside, ClsCtx.inside, Option.some.injEq, svgByAnc_iff h]
        constructor
        · exact fun h1 => ⟨e, up, .here he, h1⟩
        · rintro ⟨e', rest, h1, h2⟩
          obtain ⟨rfl, rfl⟩ := (nearest_here he).mp h1
          exact h2
      · simp only [FCtx.inside, ClsCtx.inside, true_iff]; exact .here he
    | snippet b => exact ctx_reset h fns rfl rfl rfl
    | component e he =>
      exact ctx_reset h fns (elt he (by simp)) (by simp only [isHead, he]; rfl) (by simp only [passes, he]; rfl)
    | dynamic e s he =>
      have := ctx_reset h s (elt he (by simp)) (by simp only [isHead, he]; rfl) (by simp only [passes, he]; rfl)
      exact ⟨this.encl, this.anc, this.restricted, this.seCls, this.opt⟩
    | boundary e he =>
      exact ctx_below h fns (elt he (by simp)) (by simp only [isHead, he]; rfl) (by simp only [passes, he]; rfl)
    | snippetOf e b he hb =>
      rcases he with he | he
      · exact ctx_reset h fns (elt he (by simp)) (by simp only [isHead, he]; rfl) (by simp only [passes, he]; rfl)
      · rcases hq with hq | ⟨_, hq⟩ | ⟨_, hq, hq'⟩
        · exact absurd rfl hq
        · cases hq
        · cases hq; rw [he] at hq'; cases hq'
    | head e he =>
      have hh : isHead (.element e) = true := by simp only [isHead, he]; rfl
      refine ⟨?_, ?_, ?_, ?_, h.opt⟩
      · intro n
        simp only [headCtx, reduceCtorEq, false_iff]
        rintro ⟨_, _, h1, _⟩; exact nearest_head hh h1
      · simp only [headCtx, reduceCtorEq, false_iff]
        rintro ⟨_, _, h1, _⟩; exact nearest_head hh h1
      · simp only [headCtx, Bool.false_eq_true, false_iff]
        exact restricted_stop (elt he (by simp)) (by simp only [passes, he]; rfl)
      · simp only [headCtx, h.opt]
    | _ => exact ctx_below h fns rfl rfl rfl

/-- The context of the root of a component, which nothing encloses (sec-instantiatefragment). -/
theorem root_ctx (co : Rows.CompileRun) (tmpl : List Node) :
    Ctx (Rows.resolveRun co tmpl).ns (Rows.rootCtxCo co tmpl) [] where
  encl := by intro n; simp only [Rows.rootCtxCo, reduceCtorEq, false_iff]; rintro ⟨_, _, h, _⟩; cases h
  anc := by simp only [Rows.rootCtxCo, reduceCtorEq, false_iff]; rintro ⟨_, _, h, _⟩; cases h
  restricted := by simp only [Rows.rootCtxCo, Bool.false_eq_true, false_iff]; intro h; cases h
  seCls := rfl
  opt := rfl

/-- **The context of every fragment of a component describes the nodes that enclose it** (sec-namespace-classification). -/
theorem inside_ctx {co : Rows.CompileRun} {tmpl up : List Node} {g : FCtx} {q : PKind} {c : List Node}
    (h : Inside (Rows.rootCtxCo co tmpl) .rootLike tmpl up g q c) : Ctx (Rows.resolveRun co tmpl).ns g up := by
  induction h with
  | root => exact root_ctx co tmpl
  | step _ _ hs ih => exact step_ctx ih hs

/-! ## The classification -/

/-- No name is both an SVG and a MathML element name, and `a` and `title` are neither (sec-namespaces). -/
theorem names_disjoint : (∀ n ∈ Markup.mathNames, n ∉ Markup.svgNames) ∧ "a" ∉ Markup.svgNames ∧ "title" ∉ Markup.svgNames ∧
    "a" ∉ Markup.mathNames ∧ "title" ∉ Markup.mathNames := by decide

/-- **IsSvgElement** (ns.svg-names, ns.svg-a-title, ns.svg-a-children): the lowering classifies an element as an SVG element
    exactly when the rules of sec-issvgelement do. -/
theorem cls_svg {o : Ns} {f : FCtx} {up : List Node} (hc : Ctx o f up) {e : Element} (he : e.form = .regular) :
    clsU f.cls e.name e.children = .svg ↔ IsSvgElement up e := by
  have h0 : clsU f.cls e.name e.children = .svg ↔ isSvgEl f.cls e.name e.children = true := by
    unfold clsU
    split
    · simp [*]
    · split <;> simp [*]
  rw [h0]
  simp only [isSvgEl, Bool.or_eq_true, svgByAnc_iff hc, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true]
  constructor
  · rintro (h1 | ⟨⟨h1, h2⟩, k, h3, h4⟩)
    · exact .ancestry h1
    · have h5 : ¬ Restricted up := fun h => by rw [hc.restricted.mpr h] at h2; cases h2
      cases k with
      | element k =>
        simp only [svgChild, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at h4
        exact .child h1 h5 h3 (form_regular.mp h4.1.1) h4.2 (.ancestry (.name h4.1.2))
      | _ => cases h4
  · intro h1
    cases h1 with
    | ancestry h1 => exact .inl h1
    | @child _ _ k h1 h2 h3 h4 h5 h6 =>
      -- the nearest enclosing regular element of a child is `e`
      by_cases h7 : SvgByAncestry up e.name
      · exact .inl h7
      · refine .inr ⟨⟨h1, ?_⟩, .element k, h3, ?_⟩
        · cases hr : f.cls.crParent
          · rfl
          · exact absurd (hc.restricted.mp hr) h2
        · cases h6 with
          | ancestry h6 =>
            cases h6 with
            | name h6 => simp [svgChild, form_regular.mpr h4, h6, h5]
            | parent _ h8 h9 =>
              obtain ⟨rfl, rfl⟩ := (nearest_here he).mp h8
              exact absurd h9 h7
          | child _ h8 => exact absurd (Restricted.here he) h8

/-- **IsMathMLElement** (ns.mathml-names): exactly the elements whose tag name is a MathML element name. -/
theorem cls_mathml {o : Ns} {f : FCtx} {up : List Node} (hc : Ctx o f up) {e : Element} (he : e.form = .regular) :
    clsU f.cls e.name e.children = .mathml ↔ IsMathMLElement e := by
  have key : IsMathMLElement e → ¬ IsSvgElement up e := by
    intro hm hs
    have hn := names_disjoint
    cases hs with
    | ancestry hs =>
      cases hs with
      | name hs => exact hn.1 _ hm hs
      | parent hs => rcases hs with hs | hs <;> (unfold IsMathMLElement at hm; rw [hs] at hm)
                     · exact hn.2.2.2.1 hm
                     · exact hn.2.2.2.2 hm
    | child hs => unfold IsMathMLElement at hm; rw [hs] at hm; exact hn.2.2.2.1 hm
  constructor
  · intro h
    unfold clsU at h
    split at h
    · cases h
    · split at h
      · rename_i h1; exact List.contains_iff_mem.mp h1
      · cases h
  · intro h
    have h1 : clsU f.cls e.name e.children ≠ .svg := fun h2 => key h ((cls_svg hc he).mp h2)
    unfold clsU at h1 ⊢
    split
    · rename_i h2; rw [ite_eq_left h2] at h1; exact absurd rfl h1
    · rw [ite_eq_left (List.contains_iff_mem.mpr h)]

/-- An element that is neither an SVG nor a MathML element (sec-namespace-classification). -/
theorem cls_html {o : Ns} {f : FCtx} {up : List Node} (hc : Ctx o f up) {e : Element} (he : e.form = .regular) :
    clsU f.cls e.name e.children = .html ↔ ¬ IsSvgElement up e ∧ ¬ IsMathMLElement e := by
  rw [← cls_svg hc he, ← cls_mathml hc he]
  cases clsU f.cls e.name e.children <;> simp

end SvelteRender.Pkg02Markup13
