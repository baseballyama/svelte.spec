/-
  Annex D.6 (SvelteRender), package 02-markup-13: InferFragmentNamespace (sec-inferfragmentnamespace) as a relation on the
  source text, and ns.element with it.

  `element_ns` gives the namespace of an element from `fragNs`, the namespace that the lowering computes for its fragment.
  Here `InferNs` states all steps of InferFragmentNamespace on the nodes of the template, without the contexts and the
  functions of the lowering, and `infer_ns` proves that the lowering computes it, for every fragment at any depth;
  `infer_unique` that it gives at most one namespace. `element_created` is ns.element with this relation.

  InferFragmentNamespace has two inputs besides the nodes: the namespace of the enclosing fragment, and for the content of a
  `svelte:element` its static namespace. `root_params` and `step_params` say what they are, from the root of a component
  down.

  The one fragment that is left out is the content of `svelte:head` when it has no regular element: the lowering takes its
  namespace as HTML, InferFragmentNamespace gives the inherited one. No element depends on it, only white space.

  Clause references: sec-fragment-namespace, sec-elementnamespace, sec-svelteelementnamespace.
-/
import SvelteRender.Pkg02Markup13Breakout

namespace SvelteRender.Pkg02Markup13

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower SvelteRender.BindEventsExt
open SvelteRender.Pkg02Markup12 (Child dynNs headCtx)
open Markup (Leaf)

/-! ## InferFragmentNamespace -/

/-- ChildNamespace (sec-childnamespace) of the regular element `p` that the nodes `up` enclose. -/
inductive ChildNs (up : List Node) (p : Element) : Ns → Prop
  | foreign : p.name = "foreignObject" → ChildNs up p .html
  | svg : p.name ≠ "foreignObject" → IsSvgElement up p → ChildNs up p .svg
  | mathml : p.name ≠ "foreignObject" → ¬ IsSvgElement up p → IsMathMLElement p → ChildNs up p .mathml
  | html : p.name ≠ "foreignObject" → ¬ IsSvgElement up p → ¬ IsMathMLElement p → ChildNs up p .html

/-- `e` is a regular element that is a node of the fragment `c` (sec-inferfragmentnamespace step 4). -/
def Own (c : List Node) (e : Element) : Prop := .element e ∈ c ∧ e.form = .regular

/-- Steps 3 to 5 of InferFragmentNamespace (sec-inferfragmentnamespace) for the fragment `c`, which the nodes `up` enclose,
    with the inherited namespace `inh`. -/
inductive Elems (inh : Ns) (up c : List Node) : Ns → Prop
  | none : (∀ e, ¬ Own c e) → Elems inh up c inh
  | svg {e : Element} : Own c e → (∀ e, Own c e → IsSvgElement up e) → Elems inh up c .svg
  | mathml {e : Element} : Own c e → (∀ e, Own c e → IsMathMLElement e) → Elems inh up c .mathml
  | mixed {a b : Element} : Own c a → IsSvgElement up a → Own c b → IsMathMLElement b → Elems inh up c .html
  | html {e : Element} : Own c e → ¬ IsSvgElement up e → ¬ IsMathMLElement e → Elems inh up c .html

/-- The namespace that step 2 of InferFragmentNamespace returns, if it returns one (sec-inferfragmentnamespace): HTML when
    the walk reaches an element that is neither SVG nor MathML; without such an element and without a text that has a code
    point that is not white space, the namespace of the first element that it reaches. -/
inductive Walked (o : Ns) (up c : List Node) : Ns → Prop
  | html {n : Node} : n ∈ reachL c → Counts o up n .html → Walked o up c .html
  | first {pre post : List Node} {m : Node} {k : Markup.Cls} : (∀ n ∈ reachL c, ¬ Counts o up n .html) →
      (∀ n ∈ reachL c, ¬ SolidText n) → reachL c = pre ++ m :: post → (∀ n ∈ pre, ∀ k, ¬ Counts o up n k) →
      Counts o up m k → Walked o up c (ofM (nsOfCls k))

/-- The parent of a fragment is the component root, a component or a snippet block (sec-inferfragmentnamespace step 2; the
    lowering rejects `svelte:component`, `svelte:fragment` and slot elements). -/
def RootLike : List Node → Prop
  | [] => True
  | .snippetBlock _ :: _ => True
  | .element e :: _ => e.form = .component
  | _ => False

/-- The parent of a fragment is a regular element or a `svelte:element` (sec-inferfragmentnamespace step 1). -/
def InElement : List Node → Prop
  | .element e :: _ => e.form = .regular ∨ e.form = .special .element
  | _ => False

/-- InferFragmentNamespace (sec-inferfragmentnamespace) of the fragment `c`, which the nodes `up` enclose, innermost first:
    `o` is the namespace of the `namespace` option, `inh` the inherited namespace and `s` the static namespace of the
    `svelte:element` whose content `c` is. -/
inductive InferNs (o s inh : Ns) : List Node → List Node → Ns → Prop
  | child {p : Element} {up c : List Node} {n : Ns} : p.form = .regular → ChildNs up p n →
      InferNs o s inh (.element p :: up) c n
  | dynamic {e : Element} {up c : List Node} : e.form = .special .element → InferNs o s inh (.element e :: up) c s
  | walked {up c : List Node} {n : Ns} : RootLike up → Walked o up c n → InferNs o s inh up c n
  | undecided {up c : List Node} {n : Ns} : RootLike up → (∀ n, ¬ Walked o up c n) → Elems inh up c n →
      InferNs o s inh up c n
  | other {up c : List Node} {n : Ns} : ¬ RootLike up → ¬ InElement up → Elems inh up c n → InferNs o s inh up c n

/-! ## It gives one namespace -/

theorem counts_unique {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {n : Node} {k k' : Markup.Cls}
    (h : Counts o up n k) (h' : Counts o up n k') : k = k' := by
  have h1 := (leaf_counts hc n k).mpr h
  have h2 := (leaf_counts hc n k').mpr h'
  rw [h1] at h2; cases h2; rfl

theorem childNs_unique {up : List Node} {p : Element} {n n' : Ns} (h : ChildNs up p n) (h' : ChildNs up p n') : n = n' := by
  cases h <;> cases h' <;> first | rfl | contradiction

theorem elems_unique {inh : Ns} {up c : List Node} {n n' : Ns} (h : Elems inh up c n) (h' : Elems inh up c n') : n = n' := by
  have dis : ∀ {e : Element}, Own c e → IsSvgElement up e → ¬ IsMathMLElement e := fun he h => svg_not_math h he.2
  cases h with
  | none h => cases h' with
    | none => rfl
    | svg h1 => exact absurd h1 (h _)
    | mathml h1 => exact absurd h1 (h _)
    | mixed h1 => exact absurd h1 (h _)
    | html h1 => exact absurd h1 (h _)
  | svg h h2 => cases h' with
    | none h1 => exact absurd h (h1 _)
    | svg => rfl
    | mathml h1 h3 => exact absurd (h3 _ h1) (dis h1 (h2 _ h1))
    | mixed _ _ h1 h3 => exact absurd h3 (dis h1 (h2 _ h1))
    | html h1 h3 => exact absurd (h2 _ h1) h3
  | mathml h h2 => cases h' with
    | none h1 => exact absurd h (h1 _)
    | svg h1 h3 => exact absurd (h2 _ h1) (dis h1 (h3 _ h1))
    | mathml => rfl
    | mixed h1 h3 => exact absurd (h2 _ h1) (dis h1 h3)
    | html h1 _ h3 => exact absurd (h2 _ h1) h3
  | mixed h h2 h3 h4 => cases h' with
    | none h1 => exact absurd h (h1 _)
    | svg _ h1 => exact absurd h4 (dis h3 (h1 _ h3))
    | mathml _ h1 => exact absurd (h1 _ h) (dis h h2)
    | mixed => rfl
    | html => rfl
  | html h h2 h3 => cases h' with
    | none h1 => exact absurd h (h1 _)
    | svg _ h1 => exact absurd (h1 _ h) h2
    | mathml _ h1 => exact absurd (h1 _ h) h3
    | mixed => rfl
    | html => rfl

theorem first_unique {α : Type} {Q : α → Prop} : ∀ {pre pre' post post' : List α} {m m' : α},
    pre ++ m :: post = pre' ++ m' :: post' → (∀ n ∈ pre, ¬ Q n) → (∀ n ∈ pre', ¬ Q n) → Q m → Q m' → m = m'
  | [], [], _, _, _, _, h, _, _, _, _ => by cases h; rfl
  | [], x :: _, _, _, _, _, h, _, h2, h3, _ => by cases h; exact absurd h3 (h2 _ (List.mem_cons_self ..))
  | x :: _, [], _, _, _, _, h, h1, _, _, h4 => by cases h; exact absurd h4 (h1 _ (List.mem_cons_self ..))
  | _ :: _, _ :: _, _, _, _, _, h, h1, h2, h3, h4 =>
    first_unique (List.cons.inj h).2 (fun n hn => h1 n (List.mem_cons_of_mem _ hn))
      (fun n hn => h2 n (List.mem_cons_of_mem _ hn)) h3 h4

theorem walked_unique {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {c : List Node} {n n' : Ns}
    (h : Walked o up c n) (h' : Walked o up c n') : n = n' := by
  cases h with
  | html h h1 => cases h' with
    | html => rfl
    | first h2 => exact absurd h1 (h2 _ h)
  | first h h1 h2 h3 h4 => cases h' with
    | html h5 h6 => exact absurd h6 (h _ h5)
    | first h5 h6 h7 h8 h9 =>
      have := first_unique (Q := fun n => ∃ k, Counts o up n k) (h2.symm.trans h7) (fun n hn ⟨k, hk⟩ => h3 n hn k hk)
        (fun n hn ⟨k, hk⟩ => h8 n hn k hk) ⟨_, h4⟩ ⟨_, h9⟩
      subst this
      rw [counts_unique hc h4 h9]

theorem inElement_not_root {up : List Node} (h : InElement up) : ¬ RootLike up := by
  cases up with
  | nil => cases h
  | cons m up =>
    cases m with
    | element e =>
      intro h1
      have h1 : e.form = .component := h1
      rcases h with h | h <;> (rw [h1] at h; cases h)
    | _ => cases h

/-- **InferFragmentNamespace gives one namespace** (sec-inferfragmentnamespace). -/
theorem infer_unique {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {s inh : Ns} {c : List Node} {n n' : Ns}
    (h : InferNs o s inh up c n) (h' : InferNs o s inh up c n') : n = n' := by
  cases h with
  | child h h1 => cases h' with
    | child _ h2 => exact childNs_unique h1 h2
    | dynamic h2 => rw [h] at h2; cases h2
    | walked h2 => exact absurd h2 (inElement_not_root (.inl h))
    | undecided h2 => exact absurd h2 (inElement_not_root (.inl h))
    | other _ h2 => exact absurd (.inl h) h2
  | dynamic h => cases h' with
    | child h2 => rw [h] at h2; cases h2
    | dynamic => rfl
    | walked h2 => exact absurd h2 (inElement_not_root (.inr h))
    | undecided h2 => exact absurd h2 (inElement_not_root (.inr h))
    | other _ h2 => exact absurd (.inr h) h2
  | walked h h1 => cases h' with
    | child h2 => exact absurd h (inElement_not_root (.inl h2))
    | dynamic h2 => exact absurd h (inElement_not_root (.inr h2))
    | walked _ h2 => exact walked_unique hc h1 h2
    | undecided _ h2 => exact absurd h1 (h2 _)
    | other h2 => exact absurd h h2
  | undecided h h0 h1 => cases h' with
    | child h2 => exact absurd h (inElement_not_root (.inl h2))
    | dynamic h2 => exact absurd h (inElement_not_root (.inr h2))
    | walked _ h2 => exact absurd h2 (h0 _)
    | undecided _ _ h2 => exact elems_unique h1 h2
    | other h2 => exact absurd h h2
  | other h h0 h1 => cases h' with
    | child h2 => exact absurd (.inl h2) h0
    | dynamic h2 => exact absurd (.inr h2) h0
    | walked h2 => exact absurd h2 h
    | undecided h2 => exact absurd h2 h
    | other _ _ h2 => exact elems_unique h1 h2

/-! ## The lowering computes it -/

theorem firstElem_split {f : Node → Leaf} {k : Markup.Cls} : ∀ {l : List Node}, firstElem (l.map f) = some k →
    ∃ pre m post, l = pre ++ m :: post ∧ (∀ n ∈ pre, ∀ k, f n ≠ .elem k) ∧ f m = .elem k
  | [], h => by cases h
  | x :: l, h => by
    have next : (∀ k, f x ≠ .elem k) → firstElem (l.map f) = some k →
        ∃ pre m post, x :: l = pre ++ m :: post ∧ (∀ n ∈ pre, ∀ k, f n ≠ .elem k) ∧ f m = .elem k := by
      intro h1 h2
      obtain ⟨pre, m, post, rfl, h3, h4⟩ := firstElem_split h2
      refine ⟨x :: pre, m, post, rfl, fun n hn => ?_, h4⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact h1
      · exact h3 n hn
    rw [List.map_cons] at h
    cases hx : f x with
    | elem k' =>
      rw [hx] at h; cases h
      exact ⟨[], x, l, rfl, fun _ hn => (by cases hn), hx⟩
    | text t => rw [hx] at h; exact next (fun k h => by rw [hx] at h; cases h) h
    | other => rw [hx] at h; exact next (fun k h => by rw [hx] at h; cases h) h

/-- Steps 3 to 5 of the lowering are those of the relation (sec-inferfragmentnamespace). -/
theorem top_elems {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {inh : Ns} {c : List Node} {n : Ns}
    (h : Top (toM inh) (classes g.cls c) (toM n)) : Elems inh up c n := by
  have svg : ∀ {e : Element}, Own c e → clsU g.cls e.name e.children = .svg → IsSvgElement up e := fun he =>
    (cls_svg hc he.2).mp
  have math : ∀ {e : Element}, Own c e → clsU g.cls e.name e.children = .mathml → IsMathMLElement e := fun he =>
    (cls_mathml hc he.2).mp
  have html : ∀ {e : Element}, Own c e → clsU g.cls e.name e.children = .html → Elems inh up c .html := fun he h =>
    .html he ((cls_html hc he.2).mp h).1 ((cls_html hc he.2).mp h).2
  have own : ∀ {k}, k ∈ classes g.cls c → ∃ e, Own c e ∧ clsU g.cls e.name e.children = k := fun h =>
    let ⟨e, h1, h2, h3⟩ := classes_mem.mp h; ⟨e, ⟨h1, h2⟩, h3⟩
  have key : ∀ m : Markup.Ns, Top (toM inh) (classes g.cls c) m → Elems inh up c (ofM m) := by
    intro m h
    cases h with
    | none h =>
      rw [ofM_toM]; exact .none fun e he => classes_nil.mp h e he.1 he.2
    | @all k h1 h2 =>
      have h3 : ∀ e, Own c e → clsU g.cls e.name e.children = k := fun e he =>
        h2 _ (classes_mem.mpr ⟨e, he.1, he.2, rfl⟩)
      obtain ⟨x, xs, h4⟩ := List.exists_cons_of_ne_nil h1
      obtain ⟨e, he, _⟩ := own (h4 ▸ List.mem_cons_self .. : x ∈ classes g.cls c)
      cases k with
      | svg => exact .svg he fun e he => svg he (h3 e he)
      | mathml => exact .mathml he fun e he => math he (h3 e he)
      | html => exact html he (h3 e he)
    | @mixed a b h1 h2 h3 =>
      obtain ⟨x, hx, h4⟩ := own h1
      obtain ⟨y, hy, h5⟩ := own h2
      cases a with
      | html => exact html hx h4
      | svg => cases b with
        | html => exact html hy h5
        | svg => exact absurd rfl h3
        | mathml => exact .mixed hx (svg hx h4) hy (math hy h5)
      | mathml => cases b with
        | html => exact html hy h5
        | svg => exact .mixed hy (svg hy h5) hx (math hx h4)
        | mathml => exact absurd rfl h3
  have := key _ h
  rwa [ofM_toM] at this

/-- Steps 2 to 5 of the lowering are those of the relation (sec-inferfragmentnamespace). -/
theorem root_infer {o : Ns} {g : FCtx} {up : List Node} (hc : Ctx o g up) {c : List Node} (hs : sizeL c ≤ limit) :
    Walked o up c (fragNs g.cls g.inh .rootLike c) ∨
      ((∀ n, ¬ Walked o up c n) ∧ Elems g.inh up c (fragNs g.cls g.inh .rootLike c)) := by
  have hr := fragNs_root g.cls g.inh hs
  by_cases h3 : Leaf.elem .html ∈ (reachL c).map (leafOf g.cls)
  · obtain ⟨n, h4, h5⟩ := List.mem_map.mp h3
    rw [hr.1 h3]; exact .inl (.html h4 ((leaf_counts hc n _).mp h5))
  · have nh : ∀ n ∈ reachL c, ¬ Counts o up n .html := fun n hn h =>
      h3 (List.mem_map.mpr ⟨n, hn, (leaf_counts hc n _).mpr h⟩)
    by_cases h4 : ∃ x ∈ (reachL c).map (leafOf g.cls), Solid x
    · refine .inr ⟨fun n h => ?_, top_elems hc ((hr.2 h3).1 (.inl h4))⟩
      obtain ⟨x, h5, h6⟩ := h4
      obtain ⟨m, h7, rfl⟩ := List.mem_map.mp h5
      cases h with
      | html h8 h9 => exact nh _ h8 h9
      | first _ h8 => exact h8 m h7 ((leaf_solid _ m).mp h6)
    · have ns : ∀ n ∈ reachL c, ¬ SolidText n := fun n hn h =>
        h4 ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, (leaf_solid _ n).mpr h⟩
      cases h5 : firstElem ((reachL c).map (leafOf g.cls)) with
      | none =>
        refine .inr ⟨fun n h => ?_, top_elems hc ((hr.2 h3).1 (.inr h5))⟩
        cases h with
        | html h8 h9 => exact nh _ h8 h9
        | first _ _ h8 _ h9 =>
          refine firstElem_none.mp h5 _ (List.mem_map.mpr ⟨_, ?_, (leaf_counts hc _ _).mpr h9⟩)
          rw [h8]; exact List.mem_append_right _ (List.mem_cons_self ..)
      | some k =>
        obtain ⟨pre, m, post, h6, h7, h8⟩ := firstElem_split h5
        rw [(hr.2 h3).2 k (fun x hx hs => h4 ⟨x, hx, hs⟩) h5]
        exact .inl (.first nh ns h6 (fun n hn k h => h7 n hn k ((leaf_counts hc n k).mpr h)) ((leaf_counts hc m k).mp h8))

/-- The content of `svelte:head` is HTML by steps 3 to 5 when it has a regular element (`headOk`,
    sec-inferfragmentnamespace). -/
theorem head_elems {e : Element} (hf : e.form = .special .head) (hk : headOk e.children = true) {up : List Node}
    (inh : Ns) {k : Element} (hm : Own (e.children.filter fun c => !isTitleNode c) k) :
    Elems inh (.element e :: up) (e.children.filter fun c => !isTitleNode c) .html := by
  have hh : isHead (.element e) = true := by simp only [isHead, hf]; rfl
  unfold headOk at hk
  generalize e.children.filter (fun c => !isTitleNode c) = l at hk hm ⊢
  have name : ∀ n, n ∈ ownNames l ↔ ∃ x, Own l x ∧ x.name = n := by
    intro n
    simp only [ownNames, List.mem_filterMap]
    constructor
    · rintro ⟨nd, h1, h2⟩
      cases nd with
      | element x =>
        simp only at h2
        split at h2
        · rename_i h3; cases h2; exact ⟨x, ⟨h1, form_regular.mp h3⟩, rfl⟩
        · cases h2
      | _ => cases h2
    · rintro ⟨x, h1, h2⟩
      exact ⟨_, h1.1, by simp only [form_regular.mpr h1.2, ite_true, h2]⟩
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem,
    Bool.not_eq_true', bne_iff_ne] at hk
  rcases hk with (h1 | ⟨n, h1, ⟨h2, h3⟩, h4⟩) | ⟨⟨a, h1, h2⟩, b, h3, h4⟩
  · have := (name k.name).mpr ⟨k, hm, rfl⟩
    rw [h1] at this; cases this
  · obtain ⟨x, hx, rfl⟩ := (name n).mp h1
    refine .html hx ?_ (fun h => ?_)
    · intro h
      rcases (isSvg_iff hx.2).mp h with h | ⟨h, _⟩
      · cases h with
        | name h => rw [List.contains_iff_mem.mpr h] at h2; cases h2
        | parent _ h => exact nearest_head hh h
      · exact h4 h
    · rw [List.contains_iff_mem.mpr h] at h3; cases h3
  · obtain ⟨x, hx, rfl⟩ := (name a).mp h1
    obtain ⟨y, hy, rfl⟩ := (name b).mp h3
    exact .mixed hx (.ancestry (.name h2)) hy h4

theorem passes_not {m : Node} {up : List Node} (h : passes m = true) : ¬ RootLike (m :: up) ∧ ¬ InElement (m :: up) := by
  cases m with
  | element e =>
    have h : e.form = .special .boundary := by
      simp only [passes] at h
      cases hf : e.form with
      | special k => rw [hf] at h; cases k <;> first | rfl | cases h
      | _ => rw [hf] at h; cases h
    constructor
    · intro h1; have h1 : e.form = .component := h1; rw [h] at h1; cases h1
    · rintro (h1 | h1) <;> (rw [h] at h1; cases h1)
  | _ => first | exact ⟨id, id⟩ | cases h

section
variable {co : Rows.CompileRun} {rc : Js → Option (String × List Js × Bool)} {comps : Comps} {P : Prog} {name : String}
  {tmpl up : List Node} {g : FCtx} {q : PKind} {c : List Node}

/-- **The lowering computes InferFragmentNamespace** (sec-inferfragmentnamespace, all steps), for every fragment at any
    depth, except for content of `svelte:head` without a regular element. `root_params` and `step_params` say what the
    inputs `g.seNs` and `g.inh` are. -/
theorem infer_ns (h : Frag co rc comps P name tmpl up g q c)
    (hx : (∀ e rest, up = .element e :: rest → e.form ≠ .special .head) ∨ ∃ e, Own c e) :
    InferNs (Rows.resolveRun co tmpl).ns g.seNs g.inh up c (fragNs g.cls g.inh q c) := by
  have hc := h.ctx
  have root : ∀ {up g c}, Ctx (Rows.resolveRun co tmpl).ns g up → sizeL c ≤ limit → RootLike up →
      InferNs (Rows.resolveRun co tmpl).ns g.seNs g.inh up c (fragNs g.cls g.inh .rootLike c) := by
    intro up g c hc hs hr
    rcases root_infer hc hs with h1 | ⟨h1, h2⟩
    · exact .walked hr h1
    · exact .undecided hr h1 h2
  have block : ∀ {m up g c}, Ctx (Rows.resolveRun co tmpl).ns g (m :: up) → passes m = true →
      InferNs (Rows.resolveRun co tmpl).ns g.seNs g.inh (m :: up) c (fragNs g.cls g.inh .block c) := fun hc hp =>
    .other (passes_not hp).1 (passes_not hp).2 (top_elems hc (fragNs_block _ _ _))
  have hsz := h.size
  cases h.inside with
  | root => exact root hc hsz trivial
  | @step up ms f _ p _ l _ m hi hm hs =>
    have hf : Frag co rc comps P name tmpl up f p l := ⟨h.prog, h.mem, hi⟩
    cases hs with
    | snippet he hk hb => exact root hc hsz trivial
    | node hs hq =>
      cases hs with
      | regular e he =>
        refine .child he ?_
        rw [child_ns hf he]
        split
        · exact .foreign ‹_›
        · rename_i h1
          cases hk : clsU f.cls e.name e.children with
          | svg => exact .svg h1 ((cls_svg hf.ctx he).mp hk)
          | mathml =>
            refine .mathml h1 (fun h2 => ?_) ((cls_mathml hf.ctx he).mp hk)
            rw [(cls_svg hf.ctx he).mpr h2] at hk; cases hk
          | html => exact .html h1 ((cls_html hf.ctx he).mp hk).1 ((cls_html hf.ctx he).mp hk).2
      | snippet b => exact root hc hsz trivial
      | component e he => exact root hc hsz he
      | dynamic e s he hd => exact .dynamic he
      | boundary e he => exact block hc (by simp only [passes, he]; rfl)
      | snippetOf e b he hb =>
        rcases hq with hq | ⟨_, hq⟩ | ⟨_, hq, he'⟩
        · exact absurd rfl hq
        · cases hq
        · cases hq; exact root hc hsz he'
      | head e he =>
        rcases hx with hx | ⟨k, hk⟩
        · exact absurd he (hx e _ rfl)
        · have hok := ok_head (okL_mem.mp hf.ok _ hm) he
          refine .other ?_ ?_ (head_elems he hok _ hk)
          · intro h1; have h1 : e.form = .component := h1; rw [he] at h1; cases h1
          · rintro (h1 | h1) <;> (rw [he] at h1; cases h1)
      | _ => exact block hc rfl

/-- **A regular element is created in the namespace ElementNamespace(element, the namespace of the fragment that contains
    it)** (ns.element): `InferNs` is the namespace of the fragment by InferFragmentNamespace and `ElementNs` the
    ElementNamespace of the element, both relations on the source text with one result (`infer_unique`), and `Creates` says
    that the DOM element has it in every instance, after the mount and after every update. -/
theorem element_created (h : Frag co rc comps P name tmpl up g q c) {e : Element} (hm : .element e ∈ c)
    (he : e.form = .regular) :
    ∃ fns n, InferNs (Rows.resolveRun co tmpl).ns g.seNs g.inh up c fns ∧ ElementNs up e.name fns n ∧
      Creates (comps.map (·.1)) rc P name g q c e n :=
  let ⟨n, h1, h2⟩ := element_ns h hm he
  ⟨_, n, infer_ns h (.inr ⟨e, hm, he⟩), h1, h2⟩

/-! ## The inputs of InferFragmentNamespace -/

/-- The namespace of a text value of `xmlns` (sec-svelteelementnamespace step 1). -/
def nsOfUri (t : String) : Ns :=
  if t == "http://www.w3.org/2000/svg" then .svg else if t == "http://www.w3.org/1998/Math/MathML" then .mathml else .html

/-- The static namespace of the `svelte:element` `e` (sec-svelteelementnamespace): that of its text `xmlns` attribute, else
    the one that step 2 gives at its place, `s`. The lowering rejects an expression as value of `xmlns`. -/
inductive StaticNs (s : Ns) (e : Element) : Ns → Prop
  | text {v : AttrValue} {t : String} : xmlnsOf e = some v → avalOf v = .text t → StaticNs s e (nsOfUri t)
  | place : xmlnsOf e = none → StaticNs s e s

/-- The inherited namespace `inh'` and the static namespace `s'` that step 2 of SvelteElementNamespace gives, in a fragment
    directly below a node of a fragment with the namespace `fns` that the nodes `up` enclose, where step 2 gives `s`
    (sec-inferfragmentnamespace, sec-svelteelementnamespace); the nodes `ms` are between the two fragments and `o` is the
    namespace of the option. In elements the inherited namespace is not used. -/
inductive Params (o : Ns) (up : List Node) (fns s : Ns) : List Node → Ns → Ns → Prop
  | block {m : Node} : passes m = true → Params o up fns s [m] fns s
  | reset {ms : List Node} : ms ≠ [] → RootLike ms → Params o up fns s ms fns o
  | regular {e : Element} {n inh' : Ns} : e.form = .regular → ElementNs up e.name fns n →
      Params o up fns s [.element e] inh' (if e.name = "foreignObject" then .html else n)
  | dynamic {e : Element} {s' inh' : Ns} : e.form = .special .element → StaticNs s e s' →
      Params o up fns s [.element e] inh' s'
  | head {e : Element} {inh' : Ns} : e.form = .special .head → Params o up fns s [.element e] inh' o

/-- The inputs at the root of a component are the namespace of the option (sec-inferfragmentnamespace, ns.option). -/
theorem root_params (h : Frag co rc comps P name tmpl [] g q c) :
    c = tmpl ∧ g.inh = (Rows.resolveRun co tmpl).ns ∧ g.seNs = (Rows.resolveRun co tmpl).ns := by
  have key : ∀ {up : List Node} {g : FCtx} {q : PKind} {c : List Node},
      Inside (Rows.rootCtxCo co tmpl) .rootLike tmpl up g q c → up = [] →
        c = tmpl ∧ g.inh = (Rows.resolveRun co tmpl).ns ∧ g.seNs = (Rows.resolveRun co tmpl).ns := by
    intro up g q c hi hup
    cases hi with
    | root => exact ⟨rfl, rfl, rfl⟩
    | step _ _ hs => cases hs <;> cases hup
  exact key h.inside rfl

/-- **The inputs of a fragment below another** (sec-inferfragmentnamespace, sec-svelteelementnamespace): the inherited
    namespace is the one of the enclosing fragment. -/
theorem step_params (h : Frag co rc comps P name tmpl up g q c) {m : Node} {ms : List Node} {g' : FCtx}
    {q' : PKind} {c' : List Node} (hs : Step g (fragNs g.cls g.inh q c) m ms g' q' c') :
    Params (Rows.resolveRun co tmpl).ns up (fragNs g.cls g.inh q c) g.seNs ms g'.inh g'.seNs := by
  have hc := h.ctx
  have hr : ∀ fns, (g.resetC fns).seNs = (Rows.resolveRun co tmpl).ns := fun _ => hc.opt
  cases hs with
  | snippet he hk hb => rw [hr]; exact .reset (by simp) trivial
  | node hs hq =>
    cases hs with
    | regular e he =>
      obtain ⟨n, h1⟩ := elementNs_total up e.name (fragNs g.cls g.inh q c)
      have h2 := Params.regular (o := (Rows.resolveRun co tmpl).ns) (s := g.seNs)
        (inh' := ofM (Markup.childNs e.name (clsU g.cls e.name e.children))) he h1
      simp only [FCtx.inside, elemNs_eq hc h1, beq_iff_eq]
      exact h2
    | snippet b => rw [hr]; exact .reset (by simp) trivial
    | component e he => rw [hr]; exact .reset (by simp) he
    | dynamic e s he hd =>
      refine .dynamic he ?_
      have h2 : dynNs g e = match xmlnsOf e with
          | none => some g.seNs
          | some v => match avalOf v with
            | .text t => some (nsOfUri t)
            | _ => none := rfl
      rw [h2] at hd
      cases hv : xmlnsOf e with
      | none => rw [hv] at hd; cases hd; exact .place hv
      | some v =>
        rw [hv] at hd
        cases ha : avalOf v with
        | text t => simp only [ha] at hd; cases hd; exact .text hv ha
        | _ => simp only [ha] at hd; cases hd
    | boundary e he => exact .block (by simp only [passes, he]; rfl)
    | snippetOf e b he hb =>
      rcases hq with hq | ⟨_, hq⟩ | ⟨_, hq, he'⟩
      · exact absurd rfl hq
      · cases hq
      · cases hq; rw [hr]; exact .reset (by simp) he'
    | head e he =>
      have : (headCtx g).seNs = (Rows.resolveRun co tmpl).ns := hc.opt
      rw [this]; exact .head he
    | _ => exact .block rfl

end

end SvelteRender.Pkg02Markup13
