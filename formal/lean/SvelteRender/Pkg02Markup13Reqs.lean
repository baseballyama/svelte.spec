/-
  Annex D.6 (SvelteRender), package 02-markup-13: the requirements of sec-namespaces on the classification of elements, on
  the namespace of fragments and on the namespace of elements.

  Each theorem is about a program that `compile` makes of any components with any compile options, any component of it, and
  any fragment `c` of its template at any depth (`Frag`), with the nodes `up` that enclose it. Its hypotheses are on the
  source text: names, enclosing elements (`IsSvgElement`, `Enclosed`) and the elements that the walk of
  InferFragmentNamespace reaches (`reachL`). Its conclusion is the namespace of the DOM element of every regular element of
  the fragment in every instance (`Creates`), after the mount and after every update.

  Clause references: sec-namespace-classification, sec-fragment-namespace, sec-elementnamespace.
-/
import SvelteRender.Pkg02Markup13Dom

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup12 (dynNs cleaned)
open Markup (Leaf)

/-! ## Classification -/

/-- IsSvgElement without its recursion (sec-issvgelement): the nearest enclosing regular element of a child of `e` is `e`,
    so only the names of the children matter in step 2. -/
theorem isSvg_iff {up : List Node} {e : Element} (he : e.form = .regular) : IsSvgElement up e ↔
    SvgByAncestry up e.name ∨ (e.name = "a" ∧ ¬ Restricted up ∧
      ∃ k, .element k ∈ e.children ∧ k.form = .regular ∧ k.name ∈ Markup.svgNames ∧ k.name ≠ "svg") := by
  constructor
  · intro h
    cases h with
    | ancestry h => exact .inl h
    | child h1 h2 h3 h4 h5 h6 =>
      cases h6 with
      | child _ h7 => exact absurd (.here he) h7
      | ancestry h6 =>
        cases h6 with
        | name h6 => exact .inr ⟨h1, h2, _, h3, h4, h6, h5⟩
        | parent _ h7 h8 => obtain ⟨rfl, rfl⟩ := (nearest_here he).mp h7; exact .inl h8
  · rintro (h | ⟨h1, h2, k, h3, h4, h5, h6⟩)
    · exact .ancestry h
    · exact .child h1 h2 h3 h4 h6 (.ancestry (.name h5))

theorem ancestry_through {m : Node} (h1 : isRegular m = false) (h2 : isHead m = false) {up : List Node} {n : String} :
    SvgByAncestry (m :: up) n ↔ SvgByAncestry up n := by
  constructor <;> intro h <;> cases h with
    | name h => exact .name h
    | parent h h3 h4 => first
      | exact .parent h ((nearest_through h1 h2).mp h3) h4
      | exact .parent h ((nearest_through h1 h2).mpr h3) h4

/-- **Blocks do not change the classification of the elements in them** (sec-issvgelement): both walks go through `if`,
    `each`, `await` and `key` blocks and `svelte:boundary`. So the elements that InferFragmentNamespace reaches in the
    blocks of a fragment are classified as if they were nodes of the fragment. -/
theorem svg_through {m : Node} (h1 : isRegular m = false) (h2 : isHead m = false) (h3 : passes m = true) {up : List Node}
    {e : Element} (he : e.form = .regular) : IsSvgElement (m :: up) e ↔ IsSvgElement up e := by
  rw [isSvg_iff he, isSvg_iff he, ancestry_through h1 h2, restricted_through h1 h3]

/-- The static namespace of a `svelte:element` that is not inside another element of its fragment (sec-svelteelementnamespace):
    that of its text `xmlns` attribute, else the namespace `o` of the `namespace` option. -/
def staticNs (o : Ns) (e : Element) : Ns := (dynNs { seNs := o } e).getD o

/-- The value of the `xmlns` attribute (sec-svelteelementnamespace step 1). -/
def xmlnsOf (e : Element) : Option AttrValue :=
  e.attributes.findSome? (fun a => match a with
      | .attribute a => if a.name == "xmlns" then some a.value else none
      | _ => none)

theorem seCls_static {o : Ns} {c : ClsCtx} (h : c.seCls = clsOfNs o) (e : Element) :
    seClsOf c e = clsOfNs (staticNs o e) := by
  have h1 : seClsOf c e = match xmlnsOf e with
      | some v => match Lower.avalOf v with
        | .text t => if t == "http://www.w3.org/2000/svg" then .svg
            else if t == "http://www.w3.org/1998/Math/MathML" then .mathml else .html
        | _ => c.seCls
      | none => c.seCls := rfl
  have h2 : dynNs { seNs := o } e = match xmlnsOf e with
      | none => some o
      | some v => match avalOf v with
        | .text t => some (if t == "http://www.w3.org/2000/svg" then Ns.svg
            else if t == "http://www.w3.org/1998/Math/MathML" then Ns.mathml else Ns.html)
        | _ => none := rfl
  rw [staticNs, h1, h2]
  cases xmlnsOf e with
  | none => exact h
  | some v =>
    simp only
    cases avalOf v with
    | text t => simp only [Option.getD_some]; split <;> (try split) <;> rfl
    | _ => exact h

/-- What an element counts as in the walk of InferFragmentNamespace (sec-inferfragmentnamespace step 2.b): a regular element
    by IsSvgElement and IsMathMLElement, a `svelte:element` by its static namespace; `o` is the namespace of the
    `namespace` option and `up` encloses the fragment. -/
inductive Counts (o : Ns) (up : List Node) : Node → Markup.Cls → Prop
  | svg {e : Element} : e.form = .regular → IsSvgElement up e → Counts o up (.element e) .svg
  | mathml {e : Element} : e.form = .regular → IsMathMLElement e → Counts o up (.element e) .mathml
  | html {e : Element} : e.form = .regular → ¬ IsSvgElement up e → ¬ IsMathMLElement e → Counts o up (.element e) .html
  | dynamic {e : Element} : e.form = .special .element → Counts o up (.element e) (clsOfNs (staticNs o e))

theorem leaf_counts {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) (n : Node) (k : Markup.Cls) :
    leafOf g.cls n = .elem k ↔ Counts o up n k := by
  cases n with
  | element e =>
    simp only [leafOf]
    split
    · rename_i he
      simp only [Leaf.elem.injEq]
      constructor
      · rintro rfl
        cases hk : clsU g.cls e.name e.children with
        | svg => exact .svg he ((cls_svg hc he).mp hk)
        | mathml => exact .mathml he ((cls_mathml hc he).mp hk)
        | html => exact .html he ((cls_html hc he).mp hk).1 ((cls_html hc he).mp hk).2
      · intro h
        cases h with
        | svg _ h => exact (cls_svg hc he).mpr h
        | mathml _ h => exact (cls_mathml hc he).mpr h
        | html _ h1 h2 => exact (cls_html hc he).mpr ⟨h1, h2⟩
        | dynamic h => rw [he] at h; cases h
    · rename_i he
      simp only [Leaf.elem.injEq]
      rw [seCls_static hc.seCls]
      constructor
      · rintro rfl; exact .dynamic he
      · intro h
        cases h with
        | dynamic => rfl
        | svg h => rw [he] at h; cases h
        | mathml h => rw [he] at h; cases h
        | html h => rw [he] at h; cases h
    · rename_i h1 h2
      constructor
      · intro h; cases h
      · intro h
        cases h with
        | svg h => exact absurd h h1
        | mathml h => exact absurd h h1
        | html h => exact absurd h h1
        | dynamic h => exact absurd h h2
  | _ => constructor <;> intro h <;> cases h

theorem counts_regular {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {e : Element} (he : e.form = .regular)
    (k : Markup.Cls) : clsU g.cls e.name e.children = k ↔ Counts o up (.element e) k := by
  rw [← leaf_counts hc]; simp only [leafOf, he, Leaf.elem.injEq]

/-- A node is a text with a code point that is not white space (sec-inferfragmentnamespace step 2.b.iii). -/
def SolidText (n : Node) : Prop := ∃ t, n = .text t ∧ ∃ c ∈ t.data.toList, Markup.isEsWs c = false

theorem leaf_solid (c : ClsCtx) (n : Node) : Solid (leafOf c n) ↔ SolidText n := by
  cases n with
  | text t =>
    simp only [leafOf, Solid, SolidText, List.any_eq_true, Bool.not_eq_true', Node.text.injEq]
    exact ⟨fun h => ⟨t, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | element e =>
    have : ¬ SolidText (.element e) := by rintro ⟨_, h, _⟩; cases h
    simp only [this, iff_false, leafOf]
    split <;> exact id
  | _ => exact ⟨False.elim, fun ⟨_, h, _⟩ => by cases h⟩

/-! ## The namespace of a fragment -/

theorem toM_ofM (n : Markup.Ns) : toM (ofM n) = n := by cases n <;> rfl
theorem ofM_toM (n : Ns) : ofM (toM n) = n := by cases n <;> rfl

theorem top_ns {inh : Ns} {cs : List Markup.Cls} {n : Markup.Ns} (h : Top (toM inh) cs n) :
    (cs = [] → ofM n = inh) ∧ (∀ k, cs ≠ [] → (∀ c ∈ cs, c = k) → ofM n = ofM (nsOfCls k)) ∧
      (Markup.Cls.html ∈ cs → ofM n = .html) := by
  cases h with
  | none h => exact ⟨fun _ => ofM_toM _, fun _ h1 => absurd h h1, fun h1 => by rw [h] at h1; cases h1⟩
  | @all k h1 h2 =>
    refine ⟨fun h => absurd h h1, fun k' _ h4 => ?_, fun h => ?_⟩
    · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h1
      rw [← h2 x (List.mem_cons_self ..), ← h4 x (List.mem_cons_self ..)]
    · rw [← h2 _ h]; rfl
  | mixed h1 h2 h3 =>
    exact ⟨fun h => (by rw [h] at h1; cases h1), fun k _ h4 => absurd ((h4 _ h1).trans (h4 _ h2).symm) h3, fun _ => rfl⟩

theorem fragNs_block (c : ClsCtx) (inh : Ns) (l : List Node) :
    Top (toM inh) (classes c l) (toM (fragNs c inh .block l)) := by
  simp only [fragNs, toM_ofM, Markup.inferNs]; exact inferTop_top _ c _ l

/-- InferFragmentNamespace for the root of a component, the content of a component and the body of a snippet
    (sec-inferfragmentnamespace steps 2 to 5), by what the walk reaches. -/
theorem fragNs_root (c : ClsCtx) (inh : Ns) {l : List Node} (hs : sizeL l ≤ limit) :
    let ls := (reachL l).map (leafOf c)
    (Leaf.elem .html ∈ ls → fragNs c inh .rootLike l = .html) ∧
      (Leaf.elem .html ∉ ls →
        ((∃ x ∈ ls, Solid x) ∨ firstElem ls = none → Top (toM inh) (classes c l) (toM (fragNs c inh .rootLike l))) ∧
        (∀ k, (∀ x ∈ ls, ¬ Solid x) → firstElem ls = some k → fragNs c inh .rootLike l = ofM (nsOfCls k))) := by
  intro ls
  have hw : Markup.walk (l.map (nnodeOf c 100000)) = ls.foldl Markup.walkLeaf .keep := walk_eq c l hs
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun k h1 h2 => ?_⟩⟩
  · simp only [fragNs, Markup.inferNs, hw, fold_html h]; rfl
  · have : ls.foldl Markup.walkLeaf .keep = .maybeHtml ∨ ls.foldl Markup.walkLeaf .keep = .keep := by
      by_cases h2 : ∃ x ∈ ls, Solid x
      · exact .inl ((fold_other h).1 _ (by simp) h2)
      · refine .inr ?_
        rw [((fold_other h).2 (fun x hx hs => h2 ⟨x, hx, hs⟩)).2.2, h1.resolve_left h2]
    rcases this with h2 | h2 <;>
      (simp only [fragNs, Markup.inferNs, hw, h2, toM_ofM]; exact inferTop_top _ c _ l)
  · simp only [fragNs, Markup.inferNs, hw, ((fold_other h).2 h1).2.2, h2]

theorem firstElem_none : ∀ {ls : List Leaf}, firstElem ls = none ↔ ∀ k, Leaf.elem k ∉ ls
  | [] => by simp [firstElem]
  | .elem c :: ls => by simp only [firstElem, reduceCtorEq, false_iff]; exact fun h => h c (List.mem_cons_self ..)
  | .text t :: ls => by simp [firstElem, firstElem_none (ls := ls)]
  | .other :: ls => by simp [firstElem, firstElem_none (ls := ls)]

theorem firstElem_mem : ∀ {ls : List Leaf} {k : Markup.Cls}, firstElem ls = some k → Leaf.elem k ∈ ls
  | .elem c :: ls, k, h => by cases h; exact List.mem_cons_self ..
  | .text t :: ls, k, h => List.mem_cons_of_mem _ (firstElem_mem (ls := ls) h)
  | .other :: ls, k, h => List.mem_cons_of_mem _ (firstElem_mem (ls := ls) h)

/-- A regular element that is a node of a fragment is reached by the walk (sec-inferfragmentnamespace step 2.b). -/
theorem reach_node {l : List Node} {e : Element} (h : .element e ∈ l) : .element e ∈ reachL l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [reachL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (List.mem_singleton.mpr rfl)
    · exact .inr (ih h)

theorem classes_mem {c : ClsCtx} {l : List Node} {k : Markup.Cls} :
    k ∈ classes c l ↔ ∃ e, .element e ∈ l ∧ e.form = .regular ∧ clsU c e.name e.children = k := by
  simp only [classes, List.mem_filterMap]
  constructor
  · rintro ⟨n, h1, h2⟩
    cases n with
    | element e =>
      simp only at h2
      split at h2
      · rename_i h3; cases h2; exact ⟨e, h1, form_regular.mp h3, rfl⟩
      · cases h2
    | _ => cases h2
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨_, h1, by simp only [form_regular.mpr h2, ite_true, h3]⟩

theorem classes_nil {c : ClsCtx} {l : List Node} : classes c l = [] ↔ ∀ e, .element e ∈ l → e.form ≠ .regular := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact ⟨fun h e h1 h2 => h _ (classes_mem.mpr ⟨e, h1, h2, rfl⟩), fun h k hk => let ⟨e, h1, h2, _⟩ := classes_mem.mp hk; h e h1 h2⟩

/-! ## The namespace of an element -/

/-- ElementNamespace (sec-elementnamespace) of an element named `name` in a fragment of the namespace `fns`, which the nodes
    `up` enclose. -/
inductive ElementNs (up : List Node) (name : String) (fns : Ns) : Ns → Prop
  | svg : fns = .html ∨ ¬ Enclosed up → name = "svg" → ElementNs up name fns .svg
  | math : fns = .html ∨ ¬ Enclosed up → name = "math" → ElementNs up name fns .mathml
  | annotation : InAnnotation up → name = "svg" → ElementNs up name fns .svg
  | other : ¬ ((fns = .html ∨ ¬ Enclosed up) ∧ (name = "svg" ∨ name = "math")) → ¬ (InAnnotation up ∧ name = "svg") →
      ElementNs up name fns fns

/-- ElementNamespace gives every element a namespace (sec-elementnamespace). -/
theorem elementNs_total (up : List Node) (name : String) (fns : Ns) : ∃ n, ElementNs up name fns n := by
  by_cases h1 : (fns = .html ∨ ¬ Enclosed up) ∧ (name = "svg" ∨ name = "math")
  · rcases h1 with ⟨h1, h2 | h2⟩
    · exact ⟨_, .svg h1 h2⟩
    · exact ⟨_, .math h1 h2⟩
  · by_cases h2 : InAnnotation up ∧ name = "svg"
    · exact ⟨_, .annotation h2.1 h2.2⟩
    · exact ⟨_, .other h1 h2⟩

/-- The model computes ElementNamespace (sec-elementnamespace). -/
theorem elemNs_eq {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {name : String} {fns n : Ns}
    (h : ElementNs up name fns n) : elemNs name fns g.encl = n := by
  have he : g.encl.isSome = false ↔ ¬ Enclosed up := by rw [← hc.enclosed]; cases g.encl <;> simp
  have key : (toM fns == Markup.Ns.html || !g.encl.isSome) = true ↔ (fns = .html ∨ ¬ Enclosed up) := by
    rw [← he]; cases fns <;> cases g.encl <;> simp [toM]
  have ha : (g.encl == some "annotation-xml") = true ↔ InAnnotation up := by rw [beq_iff_eq]; exact hc.encl _
  unfold elemNs Markup.elementNs
  cases h with
  | svg h1 h2 => rw [ite_eq_left (key.mpr h1), h2]; rfl
  | math h1 h2 => rw [ite_eq_left (key.mpr h1), h2]; rfl
  | annotation h1 h2 =>
    subst h2
    split
    · rfl
    · simp only [ha.mpr h1]; rfl
  | other h1 h4 =>
    split
    · rename_i h2
      have h3 : name ≠ "svg" ∧ name ≠ "math" :=
        ⟨fun h => h1 ⟨key.mp h2, .inl h⟩, fun h => h1 ⟨key.mp h2, .inr h⟩⟩
      simp only [beq_iff_eq, h3.1, h3.2, ite_false, ofM_toM]
    · rw [ite_eq_right]
      · exact ofM_toM _
      · rw [Bool.and_eq_true, ha, beq_iff_eq]; exact fun h => h4 ⟨h.2, h.1⟩

section
variable {co : Rows.CompileRun} {rc : Js → Option (String × List Js × Bool)} {comps : Comps} {P : Prog} {name : String}
  {tmpl up : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **Every regular element is created in the namespace ElementNamespace(element, the namespace of its fragment)**
    (ns.element), in every fragment at any depth and in every instance of it. `fragNs` is the namespace of the fragment
    (`root_inferred`, `branch_inferred`, `ns_option` and the theorems on children say which one it is). -/
theorem element_ns (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) :
    ∃ n, ElementNs up e.name (fragNs g.cls g.inh q c) n ∧ Creates (comps.map (·.1)) rc P name g q c e n := by
  obtain ⟨n, hn⟩ := elementNs_total up e.name (fragNs g.cls g.inh q c)
  refine ⟨n, hn, ?_⟩
  rw [← elemNs_eq h.ctx hn]; exact creates h hm he

theorem creates_ns (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) {n : Ns} (hn : ElementNs up e.name (fragNs g.cls g.inh q c) n) :
    Creates (comps.map (·.1)) rc P name g q c e n := by
  rw [← elemNs_eq h.ctx hn]; exact creates h hm he

/-- **`svg` and `math` elements have their own namespace** when the namespace of their fragment is HTML, or they have no
    enclosing regular element in their component (ns.svg-root-element), whatever the namespace of the fragment is. -/
theorem svg_root_element (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) (hr : fragNs g.cls g.inh q c = .html ∨ ¬ Enclosed up) :
    (e.name = "svg" → Creates (comps.map (·.1)) rc P name g q c e .svg) ∧
      (e.name = "math" → Creates (comps.map (·.1)) rc P name g q c e .mathml) :=
  ⟨fun h1 => creates_ns h hm he (.svg hr h1), fun h1 => creates_ns h hm he (.math hr h1)⟩

/-- The content of a regular element is a fragment that it encloses (sec-instantiateregularelement). -/
theorem Frag.content (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) : Frag co rc comps P name tmpl (.element p :: up)
      (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children :=
  h.step hp (.node (.regular p hr) (.inl (by simp)))

theorem enclosed_child {p : Element} (hr : p.form = .regular) : Enclosed (.element p :: up) := ⟨p, up, .here hr⟩

/-- ChildNamespace (sec-childnamespace) of an element of a fragment, by its classification. -/
theorem child_ns (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hr : p.form = .regular) (cls : ClsCtx)
    (inh : Ns) : fragNs cls inh (contentParent g p) p.children =
      if p.name = "foreignObject" then .html else ofM (nsOfCls (clsU g.cls p.name p.children)) := by
  have := h.ctx; have := hr
  simp only [fragNs, Markup.childNs, beq_iff_eq]
  split
  · rfl
  · cases clsU g.cls p.name p.children <;> rfl

theorem annotation_child {p : Element} (hr : p.form = .regular) :
    InAnnotation (.element p :: up) ↔ p.name = "annotation-xml" :=
  ⟨fun ⟨_, _, h1, h2⟩ => ((nearest_here hr).mp h1).1 ▸ h2, fun h => ⟨p, up, .here hr, h⟩⟩

/-- The elements of the content of an SVG element are SVG elements and those of a MathML element are MathML elements, except
    an `svg` element in an `annotation-xml` element (sec-childnamespace, sec-elementnamespace). -/
theorem children_foreign (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) (hf : p.name ≠ "foreignObject") {k : Markup.Cls} (hk : clsU g.cls p.name p.children = k)
    (hn : k ≠ .html) {e : Element} (hm : .element e ∈ p.children) (he : e.form = .regular)
    (ha : p.name = "annotation-xml" → e.name ≠ "svg") :
    Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e
      (ofM (nsOfCls k)) := by
  have h1 := child_ns h hr (contentCtx g (fragNs g.cls g.inh q c) p).cls (contentCtx g (fragNs g.cls g.inh q c) p).inh
  rw [ite_eq_right hf, hk] at h1
  have h2 := creates_ns (h.content hp hr) hm he (n := ofM (nsOfCls k)) (by
    rw [h1]
    refine .other ?_ (fun h2 => ha ((annotation_child hr).mp h2.1) h2.2)
    rintro ⟨h2 | h2, _⟩
    · cases k <;> first | exact absurd rfl hn | cases h2
    · exact h2 (enclosed_child hr))
  exact h2

/-- **The children of an SVG element other than `foreignObject` are in the SVG namespace** (ns.children-svg), whatever their
    names are: `math`, `a` and unknown elements too. The elements outside foreign content are among them here: the model
    creates the elements one by one; `Pkg02Markup13.children_layout` says which of them keep this namespace for an
    implementation that creates them with the HTML parser. -/
theorem children_svg (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) (hs : IsSvgElement up p) (hf : p.name ≠ "foreignObject") {e : Element}
    (hm : .element e ∈ p.children) (he : e.form = .regular) :
    Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e .svg :=
  children_foreign h hp hr hf ((cls_svg h.ctx hr).mpr hs) (by simp) hm he fun ha => by
    have h1 : clsU g.cls p.name p.children = .mathml :=
      (cls_mathml h.ctx hr).mpr (by unfold IsMathMLElement; rw [ha]; decide)
    rw [(cls_svg h.ctx hr).mpr hs] at h1; cases h1

/-- **The children of a MathML element are in the MathML namespace** (ns.children-mathml), whatever their names are, except an
    `svg` element in an `annotation-xml` element (`nested_foreign`). -/
theorem children_mathml (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) (hs : IsMathMLElement p) {e : Element} (hm : .element e ∈ p.children) (he : e.form = .regular)
    (ha : p.name = "annotation-xml" → e.name ≠ "svg") :
    Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e
      .mathml :=
  children_foreign h hp hr (by rintro h1; unfold IsMathMLElement at hs; rw [h1] at hs; exact absurd hs (by decide))
    ((cls_mathml h.ctx hr).mpr hs) (by simp) hm he ha

/-- The elements of content whose namespace is HTML (sec-elementnamespace step 1). -/
theorem children_of_html (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular)
    (h1 : ∀ cls inh, fragNs cls inh (contentParent g p) p.children = .html) {e : Element}
    (hm : .element e ∈ p.children) (he : e.form = .regular) {n : Ns}
    (hn : n = if e.name = "svg" then .svg else if e.name = "math" then .mathml else .html) :
    Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e n := by
  refine creates_ns (h.content hp hr) hm he ?_
  rw [h1]
  subst hn
  split
  · exact .svg (.inl rfl) ‹_›
  · split
    · exact .math (.inl rfl) ‹_›
    · refine .other ?_ (fun h => absurd h.2 ‹_›)
      rintro ⟨_, h2 | h2⟩ <;> contradiction

/-- **The children of a `foreignObject` element are HTML elements, except `svg` and `math` elements**, which have their own
    namespaces (ns.foreign-object): a `rect` or `g` directly in `foreignObject` is an HTML element. -/
theorem foreign_object (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) (hf : p.name = "foreignObject") {e : Element} (hm : .element e ∈ p.children)
    (he : e.form = .regular) :
    Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e
      (if e.name = "svg" then .svg else if e.name = "math" then .mathml else .html) :=
  children_of_html h hp hr (fun cls inh => by rw [child_ns h hr, ite_eq_left hf]) hm he rfl

/-- **The children of an element that is neither an SVG nor a MathML element are HTML elements, except `svg` and `math`
    elements** (ns.children-html): a `rect` directly in a `div` is an HTML element. -/
theorem children_html (h : Frag co rc comps P name tmpl up g q c) {p : Element} (hp : .element p ∈ c)
    (hr : p.form = .regular) (hs : ¬ IsSvgElement up p) (hk : ¬ IsMathMLElement p) {e : Element}
    (hm : .element e ∈ p.children) (he : e.form = .regular) :
    Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e
      (if e.name = "svg" then .svg else if e.name = "math" then .mathml else .html) :=
  children_of_html h hp hr (fun cls inh => by
    rw [child_ns h hr, (cls_html h.ctx hr).mpr ⟨hs, hk⟩]; split <;> rfl) hm he rfl

/-- **An `svg` or `math` element inside the content of an SVG or MathML element is in the namespace of its fragment**
    (ns.nested-foreign): in general, when it has an enclosing regular element and the namespace of its fragment is not HTML
    (then ns.svg-root-element applies); and directly in an SVG (MathML) element other than `foreignObject`, `math` is an SVG
    element and `svg` a MathML element. An `svg` element whose nearest enclosing regular element is an `annotation-xml` element
    is an SVG element, whatever the namespace of its fragment is, and its content is SVG content. -/
theorem nested_foreign (h : Frag co rc comps P name tmpl up g q c) :
    (∀ {e : Element}, .element e ∈ c → e.form = .regular → e.name = "svg" ∨ e.name = "math" → Enclosed up →
      (InAnnotation up → e.name ≠ "svg") → fragNs g.cls g.inh q c ≠ .html → Creates (comps.map (·.1)) rc P name g q c e (fragNs g.cls g.inh q c)) ∧
    (∀ {e : Element}, .element e ∈ c → e.form = .regular → e.name = "svg" → InAnnotation up →
      Creates (comps.map (·.1)) rc P name g q c e .svg ∧ ∀ cls inh, fragNs cls inh (contentParent g e) e.children = .svg) ∧
    ∀ {p e : Element}, .element p ∈ c → p.form = .regular → .element e ∈ p.children → e.form = .regular →
      (e.name = "math" → IsSvgElement up p → p.name ≠ "foreignObject" →
        Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e
          .svg) ∧
      (e.name = "svg" → IsMathMLElement p → p.name ≠ "annotation-xml" →
        Creates (comps.map (·.1)) rc P name (contentCtx g (fragNs g.cls g.inh q c) p) (contentParent g p) p.children e
          .mathml) := by
  refine ⟨fun hm he _ hx ha hn => creates_ns h hm he (.other ?_ fun h1 => ha h1.1 h1.2), fun hm he hs ha =>
    ⟨creates_ns h hm he (.annotation ha hs), fun cls inh => ?_⟩, fun hp hr hm he =>
    ⟨fun _ hs hf => children_svg h hp hr hs hf hm he, fun _ hs hx => children_mathml h hp hr hs hm he (absurd · hx)⟩⟩
  rotate_left
  · rw [child_ns h he, (cls_svg h.ctx he).mpr (.ancestry (.name (by rw [hs]; decide))), ite_eq_right (by rw [hs]; decide)]; rfl
  rintro ⟨h1 | h1, _⟩
  · exact hn h1
  · exact h1 hx

/-! ## The requirements on the classification -/

/-- **An element whose tag name is an SVG element name is classified as an SVG element, case-sensitively**
    (ns.svg-names): the names of the table are classified as SVG wherever the element is; a name that is not in the table,
    such as `foreignobject`, is not, unless it is `a` or `title` (`svg_a_title`, `svg_a_children`). The classification is
    what the lowering uses: the content of the element is then in the SVG namespace. -/
theorem svg_names (h : Frag co rc comps P name tmpl up g q c) {e : Element} (he : e.form = .regular) :
    (e.name ∈ Markup.svgNames → clsU g.cls e.name e.children = .svg ∧ (e.name ≠ "foreignObject" →
      ∀ cls inh, fragNs cls inh (contentParent g e) e.children = .svg)) ∧
      (e.name ∉ Markup.svgNames → e.name ≠ "a" → e.name ≠ "title" → clsU g.cls e.name e.children ≠ .svg) := by
  refine ⟨fun h1 => ?_, fun h1 h2 h3 h4 => ?_⟩
  · have h2 := (cls_svg h.ctx he).mpr (.ancestry (.name h1))
    exact ⟨h2, fun hf cls inh => by rw [child_ns h he, ite_eq_right hf, h2]; rfl⟩
  · rcases (isSvg_iff he).mp ((cls_svg h.ctx he).mp h4) with h5 | ⟨h5, _⟩
    · cases h5 with
      | name h5 => exact h1 h5
      | parent h5 => exact h5.elim h2 h3
    · exact h2 h5

/-- **An `a` or `title` element is classified by its nearest enclosing regular element** (ns.svg-a-title), found through
    blocks, snippet blocks, components and special elements: it is an SVG element if that element is one by
    IsSvgElementByAncestry. For `title` this is the only rule. -/
theorem svg_a_title (h : Frag co rc comps P name tmpl up g q c) {e : Element} (he : e.form = .regular) :
    (e.name = "a" ∨ e.name = "title" → ∀ {p : Element} {rest : List Node}, Nearest up p rest →
      SvgByAncestry rest p.name → clsU g.cls e.name e.children = .svg) ∧
      (e.name = "title" → (clsU g.cls e.name e.children = .svg ↔
        ∃ p rest, Nearest up p rest ∧ SvgByAncestry rest p.name)) := by
  refine ⟨fun h1 p rest h2 h3 => (cls_svg h.ctx he).mpr (.ancestry (.parent h1 h2 h3)), fun h1 => ⟨fun h2 => ?_, ?_⟩⟩
  · rcases (isSvg_iff he).mp ((cls_svg h.ctx he).mp h2) with h5 | ⟨h5, _⟩
    · cases h5 with
      | name h5 => rw [h1] at h5; exact absurd h5 names_disjoint.2.2.1
      | parent _ h3 h4 => exact ⟨_, _, h3, h4⟩
    · rw [h1] at h5; exact absurd h5 (by decide)
  · rintro ⟨p, rest, h2, h3⟩
    exact (cls_svg h.ctx he).mpr (.ancestry (.parent (.inr h1) h2 h3))

/-- **An `a` element without a nearest enclosing regular element in the sense of sec-content-restrictions is classified by
    its children** (ns.svg-a-children): it is an SVG element exactly if one of its child regular elements other than `svg` is
    an SVG element, or if the element that encloses it, beyond a snippet block, a component or a special element, is one by
    ancestry (ns.svg-a-title). With such an enclosing element the children do not count. -/
theorem svg_a_children (h : Frag co rc comps P name tmpl up g q c) {e : Element} (he : e.form = .regular)
    (ha : e.name = "a") : clsU g.cls e.name e.children = .svg ↔
      (∃ p rest, Nearest up p rest ∧ SvgByAncestry rest p.name) ∨
        (¬ Restricted up ∧ ∃ k, .element k ∈ e.children ∧ k.form = .regular ∧ k.name ≠ "svg" ∧
          IsSvgElement (.element e :: up) k) := by
  rw [cls_svg h.ctx he]
  constructor
  · intro h1
    cases h1 with
    | ancestry h1 =>
      cases h1 with
      | name h1 => rw [ha] at h1; exact absurd h1 names_disjoint.2.1
      | parent _ h2 h3 => exact .inl ⟨_, _, h2, h3⟩
    | child _ h2 h3 h4 h5 h6 => exact .inr ⟨h2, _, h3, h4, h5, h6⟩
  · rintro (⟨p, rest, h1, h2⟩ | ⟨h1, k, h2, h3, h4, h5⟩)
    · exact .ancestry (.parent (.inl ha) h1 h2)
    · exact .child ha h1 h2 h3 h4 h5

/-- **An element whose tag name is a MathML element name is classified as a MathML element** (ns.mathml-names), and no other
    element is; its content is then in the MathML namespace. -/
theorem mathml_names (h : Frag co rc comps P name tmpl up g q c) {e : Element} (he : e.form = .regular) :
    (clsU g.cls e.name e.children = .mathml ↔ e.name ∈ Markup.mathNames) ∧
      (e.name ∈ Markup.mathNames → ∀ cls inh, fragNs cls inh (contentParent g e) e.children = .mathml) := by
  refine ⟨cls_mathml h.ctx he, fun h1 cls inh => ?_⟩
  rw [child_ns h he, (cls_mathml h.ctx he).mpr h1, ite_eq_right]
  · rfl
  · intro h2; rw [h2] at h1; exact absurd h1 (by decide)

/-! ## The requirements on the inference -/

/-- The elements of a fragment of the namespace of `k`, all of which are classified as `k`, are created in it. -/
theorem all_in (h : Frag co rc comps P name tmpl up g q c) {k : Markup.Cls} (hk : k ≠ .html)
    (hn : fragNs g.cls g.inh q c = ofM (nsOfCls k))
    (ha : ∀ e, .element e ∈ c → e.form = .regular → clsU g.cls e.name e.children = k) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) : Creates (comps.map (·.1)) rc P name g q c e (ofM (nsOfCls k)) := by
  refine creates_ns h hm he ?_
  have h1 := ha e hm he
  have hnh : ofM (nsOfCls k) ≠ .html := by cases k <;> first | exact absurd rfl hk | (intro h; cases h)
  rw [hn]
  by_cases h2 : e.name = "svg" ∧ ¬ Enclosed up
  · have h3 : clsU g.cls e.name e.children = .svg := (svg_names h he).1 (by rw [h2.1]; decide) |>.1
    rw [h3] at h1; subst h1; exact .svg (.inr h2.2) h2.1
  · by_cases h4 : e.name = "math" ∧ ¬ Enclosed up
    · have h3 : clsU g.cls e.name e.children = .mathml := (mathml_names h he).1.mpr (by rw [h4.1]; decide)
      rw [h3] at h1; subst h1; exact .math (.inr h4.2) h4.1
    · by_cases h7 : InAnnotation up ∧ e.name = "svg"
      · have h3 : clsU g.cls e.name e.children = .svg := (svg_names h he).1 (by rw [h7.2]; decide) |>.1
        rw [h3] at h1; subst h1; exact .annotation h7.1 h7.2
      refine .other ?_ h7
      rintro ⟨h5 | h5, h6 | h6⟩
      · exact hnh h5
      · exact hnh h5
      · exact h2 ⟨h6, h5⟩
      · exact h4 ⟨h6, h5⟩

/-- In a fragment of the HTML namespace every element but `svg` and `math` is an HTML element (sec-elementnamespace). -/
theorem all_html (h : Frag co rc comps P name tmpl up g q c) (hn : fragNs g.cls g.inh q c = .html) {e : Element}
    (hm : .element e ∈ c) (he : e.form = .regular) (h1 : e.name ≠ "svg") (h2 : e.name ≠ "math") :
    Creates (comps.map (·.1)) rc P name g q c e .html := by
  refine creates_ns h hm he ?_
  rw [hn]; exact .other (by rintro ⟨_, h | h⟩ <;> contradiction) (fun h => h1 h.2)

/-- **The namespace of a component root, of the content of a component and of a snippet body is inferred from its elements**
    (ns.root-inferred), whatever the `namespace` option is. `Counts` says what an element counts as: a regular element by its
    classification, a `svelte:element` by its static namespace. The walk goes into blocks (`reachL`).

    * When an element that is neither SVG nor MathML is among the elements that the walk reaches, the fragment is in the
      HTML namespace.
    * When all elements that the walk reaches are SVG elements (all MathML elements), and one of them is a regular element of
      the fragment itself, or no text of the fragment has a code point that is not white space, the fragment is in the SVG
      (MathML) namespace, and so is every regular element of it. -/
theorem root_inferred (h : Frag co rc comps P name tmpl up g .rootLike c) :
    ((∃ n ∈ reachL c, Counts (Rows.resolveRun co tmpl).ns up n .html) →
      fragNs g.cls g.inh .rootLike c = .html ∧
      ∀ {e : Element}, .element e ∈ c → e.form = .regular → e.name ≠ "svg" → e.name ≠ "math" →
        Creates (comps.map (·.1)) rc P name g .rootLike c e .html) ∧
    ∀ {k : Markup.Cls}, k ≠ .html →
      (∀ n ∈ reachL c, ∀ k', Counts (Rows.resolveRun co tmpl).ns up n k' → k' = k) →
      (∃ e, .element e ∈ c ∧ e.form = .regular) ∨
        ((∃ n ∈ reachL c, Counts (Rows.resolveRun co tmpl).ns up n k) ∧ ∀ n ∈ reachL c, ¬ SolidText n) →
      fragNs g.cls g.inh .rootLike c = ofM (nsOfCls k) ∧
      ∀ {e : Element}, .element e ∈ c → e.form = .regular →
        Creates (comps.map (·.1)) rc P name g .rootLike c e (ofM (nsOfCls k)) := by
  have hr := fragNs_root g.cls g.inh h.size
  have hx := h.ctx
  refine ⟨fun ⟨n, h1, h2⟩ => ?_, fun {k} hk h1 h2 => ?_⟩
  · have hn := hr.1 (List.mem_map.mpr ⟨n, h1, (leaf_counts hx n _).mpr h2⟩)
    exact ⟨hn, fun hm he h3 h4 => all_html h hn hm he h3 h4⟩
  · have h3 : Leaf.elem .html ∉ (reachL c).map (leafOf g.cls) := by
      intro h3
      obtain ⟨n, h4, h5⟩ := List.mem_map.mp h3
      exact hk (h1 n h4 _ ((leaf_counts hx n _).mp h5)).symm
    have hcls : ∀ e, .element e ∈ c → e.form = .regular → clsU g.cls e.name e.children = k := fun e hm he =>
      h1 _ (reach_node hm) _ ((counts_regular hx he _).mp rfl)
    have hn : fragNs g.cls g.inh .rootLike c = ofM (nsOfCls k) := by
      by_cases h4 : ∃ x ∈ (reachL c).map (leafOf g.cls), Solid x
      · have h5 := top_ns ((hr.2 h3).1 (.inl h4))
        rw [ofM_toM] at h5
        obtain ⟨e, h6, h7⟩ : ∃ e, .element e ∈ c ∧ e.form = .regular := by
          rcases h2 with h2 | ⟨_, h2⟩
          · exact h2
          · obtain ⟨x, hx1, hx2⟩ := h4
            obtain ⟨n, h6, rfl⟩ := List.mem_map.mp hx1
            exact absurd ((leaf_solid _ n).mp hx2) (h2 n h6)
        refine h5.2.1 k (fun h8 => classes_nil.mp h8 e h6 h7) (fun k' hk' => ?_)
        obtain ⟨e', h8, h9, rfl⟩ := classes_mem.mp hk'
        exact hcls e' h8 h9
      · have h5 : ∃ k', Leaf.elem k' ∈ (reachL c).map (leafOf g.cls) := by
          rcases h2 with ⟨e, h6, h7⟩ | ⟨⟨n, h6, h7⟩, _⟩
          · exact ⟨_, List.mem_map.mpr ⟨_, reach_node h6, (leaf_counts hx _ _).mpr ((counts_regular hx h7 _).mp rfl)⟩⟩
          · exact ⟨k, List.mem_map.mpr ⟨n, h6, (leaf_counts hx n _).mpr h7⟩⟩
        cases h6 : firstElem ((reachL c).map (leafOf g.cls)) with
        | none => obtain ⟨k', h7⟩ := h5; exact absurd h7 (firstElem_none.mp h6 k')
        | some k' =>
          obtain ⟨n, h7, h8⟩ := List.mem_map.mp (firstElem_mem h6)
          rw [(hr.2 h3).2 k' (fun x hx hs => h4 ⟨x, hx, hs⟩) h6, h1 n h7 _ ((leaf_counts hx n _).mp h8)]
    exact ⟨hn, fun hm he => all_in h hk hn hcls hm he⟩

/-- **The namespace of a block branch is inferred from its elements** (ns.root-inferred), the elements that are nodes of the
    branch (sec-inferfragmentnamespace steps 3 to 5): HTML when one of its regular elements is neither SVG nor MathML, and
    SVG (MathML) when there is one and all are SVG (MathML) elements, whatever encloses the block. -/
theorem branch_inferred (h : Frag co rc comps P name tmpl up g .block c) :
    ((∃ e, .element e ∈ c ∧ e.form = .regular ∧ ¬ IsSvgElement up e ∧ ¬ IsMathMLElement e) →
      fragNs g.cls g.inh .block c = .html ∧
      ∀ {e : Element}, .element e ∈ c → e.form = .regular → e.name ≠ "svg" → e.name ≠ "math" →
        Creates (comps.map (·.1)) rc P name g .block c e .html) ∧
    ∀ {k : Markup.Cls}, k ≠ .html →
      (∀ e, .element e ∈ c → e.form = .regular → Counts (Rows.resolveRun co tmpl).ns up (.element e) k) →
      (∃ e, .element e ∈ c ∧ e.form = .regular) →
      fragNs g.cls g.inh .block c = ofM (nsOfCls k) ∧
      ∀ {e : Element}, .element e ∈ c → e.form = .regular →
        Creates (comps.map (·.1)) rc P name g .block c e (ofM (nsOfCls k)) := by
  have hx := h.ctx
  have ht := top_ns (fragNs_block g.cls g.inh c)
  rw [ofM_toM] at ht
  refine ⟨fun ⟨e, h1, h2, h3, h4⟩ => ?_, fun {k} hk h1 ⟨e, h2, h3⟩ => ?_⟩
  · have hn := ht.2.2 (classes_mem.mpr ⟨e, h1, h2, (cls_html hx h2).mpr ⟨h3, h4⟩⟩)
    exact ⟨hn, fun hm he h3 h4 => all_html h hn hm he h3 h4⟩
  · have hcls : ∀ e, .element e ∈ c → e.form = .regular → clsU g.cls e.name e.children = k := fun e hm he =>
      (counts_regular hx he _).mpr (h1 e hm he)
    have hn := ht.2.1 k (fun h4 => classes_nil.mp h4 e h2 h3) (fun k' hk' => by
      obtain ⟨e', h8, h9, rfl⟩ := classes_mem.mp hk'
      exact hcls e' h8 h9)
    exact ⟨hn, fun hm he => all_in h hk hn hcls hm he⟩

/-- InferFragmentNamespace finds no element that decides the namespace of a component root, component content or snippet body
    (sec-inferfragmentnamespace): no regular element is a node of the fragment, the walk reaches no element that is neither SVG
    nor MathML, and it reaches a text with a code point that is not white space, or no element. -/
def Undecided (o : Ns) (up c : List Node) : Prop :=
  (∀ e, .element e ∈ c → e.form ≠ .regular) ∧ (∀ n ∈ reachL c, ¬ Counts o up n .html) ∧
    ((∃ n ∈ reachL c, SolidText n) ∨ ∀ n ∈ reachL c, ∀ k, ¬ Counts o up n k)

theorem undecided_inherits (h : Frag co rc comps P name tmpl up g .rootLike c)
    (hu : Undecided (Rows.resolveRun co tmpl).ns up c) (inh : Ns) : fragNs g.cls inh .rootLike c = inh := by
  have hx := h.ctx
  have hr := fragNs_root g.cls inh h.size
  have h3 : Leaf.elem .html ∉ (reachL c).map (leafOf g.cls) := by
    intro h3
    obtain ⟨n, h4, h5⟩ := List.mem_map.mp h3
    exact hu.2.1 n h4 ((leaf_counts hx n _).mp h5)
  have h4 := top_ns ((hr.2 h3).1 (by
    rcases hu.2.2 with ⟨n, h4, h5⟩ | h4
    · exact .inl ⟨_, List.mem_map.mpr ⟨n, h4, rfl⟩, (leaf_solid _ n).mpr h5⟩
    · refine .inr (firstElem_none.mpr (fun k hk => ?_))
      obtain ⟨n, h5, h6⟩ := List.mem_map.mp hk
      exact h4 n h5 k ((leaf_counts hx n _).mp h6)))
  rw [ofM_toM] at h4
  exact h4.1 (classes_nil.mpr hu.1)

/-- **The `namespace` option is the namespace of the root fragment when no element decides it** (ns.option), and only then.
    `co` has the compile option and `<svelte:options namespace>` is in the template; `resolveRun` combines them.

    * An undecided root fragment has the namespace of the option.
    * For a root fragment that is not undecided the option has no effect as the inherited namespace.

    `block_inherits`: the branches of the blocks of the fragment that have no regular element have it too. The namespace of a
    fragment is an input of its lowering (`Frag.place`), which decides on it which white space is removed
    (markup.whitespace.removable). -/
theorem ns_option (h : Frag co rc comps P name tmpl [] g .rootLike tmpl) :
    (Undecided (Rows.resolveRun co tmpl).ns [] tmpl → fragNs g.cls g.inh .rootLike tmpl = (Rows.resolveRun co tmpl).ns) ∧
      (¬ Undecided (Rows.resolveRun co tmpl).ns [] tmpl → ∀ inh,
        fragNs g.cls inh .rootLike tmpl = fragNs g.cls g.inh .rootLike tmpl) := by
  have hg : g.inh = (Rows.resolveRun co tmpl).ns := by
    have key : ∀ {up : List Node} {g : FCtx} {q : PKind} {c : List Node},
        Inside (Rows.rootCtxCo co tmpl) .rootLike tmpl up g q c → up = [] → g.inh = (Rows.resolveRun co tmpl).ns := by
      intro up g q c hi hup
      cases hi with
      | root => rfl
      | step _ _ hs => cases hs <;> cases hup
    exact key h.inside rfl
  refine ⟨fun hu => by rw [undecided_inherits h hu, hg], fun hu inh => ?_⟩
  have hx := h.ctx
  have hr := fun i => fragNs_root g.cls i h.size
  by_cases h3 : Leaf.elem .html ∈ (reachL tmpl).map (leafOf g.cls)
  · rw [(hr inh).1 h3, (hr g.inh).1 h3]
  · by_cases h4 : (∃ x ∈ (reachL tmpl).map (leafOf g.cls), Solid x) ∨
        firstElem ((reachL tmpl).map (leafOf g.cls)) = none
    · -- a regular element of the fragment decides
      have h5 : classes g.cls tmpl ≠ [] := by
        intro h5
        refine hu ⟨classes_nil.mp h5, fun n h6 h7 => h3 (List.mem_map.mpr ⟨n, h6, (leaf_counts hx n _).mpr h7⟩), ?_⟩
        rcases h4 with ⟨x, h4, h6⟩ | h4
        · obtain ⟨n, h7, rfl⟩ := List.mem_map.mp h4
          exact .inl ⟨n, h7, (leaf_solid _ n).mp h6⟩
        · exact .inr fun n h7 k h8 =>
            firstElem_none.mp h4 k (List.mem_map.mpr ⟨n, h7, (leaf_counts hx n _).mpr h8⟩)
      have t1 := ((hr inh).2 h3).1 h4
      have t2 := ((hr g.inh).2 h3).1 h4
      have : toM (fragNs g.cls inh .rootLike tmpl) = toM (fragNs g.cls g.inh .rootLike tmpl) := by
        generalize toM (fragNs g.cls inh .rootLike tmpl) = a at t1 ⊢
        generalize toM (fragNs g.cls g.inh .rootLike tmpl) = b at t2 ⊢
        cases t1 with
        | none h => exact absurd h h5
        | @all k1 _ h6 =>
          obtain ⟨x, xs, h7⟩ := List.exists_cons_of_ne_nil h5
          have hxm : x ∈ classes g.cls tmpl := by rw [h7]; exact List.mem_cons_self ..
          cases t2 with
          | none h => exact absurd h h5
          | @all k2 _ h8 => rw [← h6 x hxm, ← h8 x hxm]
          | mixed h8 h9 h10 => exact absurd ((h6 _ h8).trans (h6 _ h9).symm) h10
        | mixed h8 h9 h10 =>
          cases t2 with
          | none h => exact absurd h h5
          | all _ h6 => exact absurd ((h6 _ h8).trans (h6 _ h9).symm) h10
          | mixed => rfl
      have := congrArg ofM this
      rwa [ofM_toM, ofM_toM] at this
    · cases h6 : firstElem ((reachL tmpl).map (leafOf g.cls)) with
      | none => exact absurd (.inr h6) h4
      | some k =>
        have h7 : ∀ x ∈ (reachL tmpl).map (leafOf g.cls), ¬ Solid x := fun x hx hs => h4 (.inl ⟨x, hx, hs⟩)
        rw [((hr inh).2 h3).2 k h7 h6, ((hr g.inh).2 h3).2 k h7 h6]

/-- **A block branch without a regular element has the namespace of the fragment that contains the block**
    (sec-inferfragmentnamespace steps 3 to 5; ns.option for the blocks of an undecided root). -/
theorem block_inherits {f : FCtx} {fns : Ns} {m : Node} {ms : List Node} {g' : FCtx} {c' : List Node}
    (hs : Step f fns m ms g' .block c') (hn : ∀ e, .element e ∈ c' → e.form ≠ .regular) :
    fragNs g'.cls g'.inh .block c' = fns := by
  have hi : g'.inh = fns := by cases hs with | node h _ => cases h <;> rfl
  have h1 := top_ns (fragNs_block g'.cls g'.inh c')
  rw [ofM_toM] at h1
  rw [h1.1 (classes_nil.mpr hn), hi]

end

end SvelteRender.Pkg02Markup13
