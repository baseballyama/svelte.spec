/-
  Annex D.8 (SvelteStyle), work package 17-styling-10: the requirements on style sheets that reach the document
  (sec-css-output): css.output.external, css.injected.client, css.injected.per-component, css.injected.persist,
  css.injected.shadow-root, css.injected.detached, css.injected.other-document, css.injected.hydrate.

  The theorems are about `run`, which the command `css-inject` executes, for all components, pages and trees of instances.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling10Root

namespace SvelteStyle.Pkg17Styling10

open SvelteStyle SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07 SvelteStyle.Pkg17Styling08

variable {ns xs : List DN} {i a r t u v h : Nat} {cs : List Compiled} {s : St} {comps : List Comp}

/-- The node `u` has a `style` element with the style sheet `x` among its children. -/
def HasStyle (ns : List DN) (u : Nat) (x : Content) : Prop :=
  ∃ (i : Nat) (d : DN), ns[i]? = some d ∧ d.kind = .style x ∧ d.parent = some u

theorem mem_styles {x : Content} : x ∈ stylesIn ns u ↔ HasStyle ns u x := by
  unfold stylesIn HasStyle
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    refine ⟨i, d, hi, ?_⟩
    unfold styleIn at hx
    split at hx
    · rename_i hk
      split at hx
      · rename_i hp; cases hx; exact ⟨hk, hp⟩
      · simp at hx
    · simp at hx
  · rintro ⟨i, d, hi, hk, hp⟩
    exact ⟨d, List.mem_of_getElem? hi, by simp [styleIn, hk, hp]⟩

/-- The style sheets that the components `l` inject, in order. -/
def injectedSheets (cs : List Compiled) (l : List Nat) : List Content :=
  (l.filter (injects cs)).flatMap fun c => (cs[c]?.map (·.content)).toList

theorem mem_injected {l : List Nat} {x : Content} :
    x ∈ injectedSheets cs l ↔ ∃ c ∈ l, ∃ k, cs[c]? = some k ∧ k.injects = true ∧ k.content = x := by
  simp only [injectedSheets, List.mem_flatMap, List.mem_filter, Option.mem_toList, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, k, h3, h4⟩
    exact ⟨c, h1, k, h3, by simpa [injects, h3] using h2, h4⟩
  · rintro ⟨c, h1, k, h3, h2, h4⟩
    exact ⟨c, ⟨h1, by simp [injects, h3, h2]⟩, k, h3, h4⟩

/-- The target depends only on the root. -/
theorem target_root {a' : Nat} (h : RootIs ns a r) (h' : RootIs ns a' r) : targetOf ns a = targetOf ns a' := by
  unfold targetOf; rw [rootOf_eq h, rootOf_eq h']

theorem due_same {ps : List Pend} {o : Option Nat} (hp : ∀ q ∈ ps, targetOf ns q.anchor = o) (u : Nat) :
    due cs ns ps u = if o = some u then (ps.map (·.comp)).flatMap fun c => (cs[c]?.map (·.content)).toList else [] := by
  unfold due
  split
  · rename_i hu
    rw [List.flatMap_map, List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [hp q hq, ite_eq_left hu]
  · rename_i hu
    rw [List.flatMap_eq_nil_iff]
    intro q hq
    rw [hp q hq, ite_eq_right hu]

/-- **What mounting does** (sec-css-output-injected-client): after the first effects have run, the target of the node `t` has, besides
    its style elements before, the style sheets of all created instances with an injected style sheet, each once; every
    other node of the page has the style elements that it had. -/
theorem mount_styles (cs : List Compiled) (hp : s.pend = []) (hr : RootIs s.nodes t r) (c : Nat) (body : List Out) (u : Nat) :
    stylesIn (run cs s [.mount t c body, .flush]).nodes u =
      adds (stylesIn s.nodes u) (if targetOf s.nodes t = some u then injectedSheets cs (c :: instsL body) else []) := by
  obtain ⟨nodes, pend, mounts⟩ := s
  dsimp only at hp hr
  subst hp
  obtain ⟨xs, h1, h2⟩ := put_nodes cs (some mounts) (.inst c body) c t (nodes, [])
  obtain ⟨ps, h3, h4, h5⟩ := put_pend cs mounts (.inst c body) c t (nodes, []) hr
  simp only [run, List.foldl_cons, List.foldl_nil, step, h3, List.nil_append]
  have h5' : ∀ q ∈ ps, targetOf (nodes ++ xs) q.anchor = targetOf nodes t := by
    intro q hq
    have := (h5 q hq).2
    rw [h1] at this
    rw [target_root this (root_append xs hr), target_append hr (movable_noHead h2)]
  rw [h1, flush_styles ps _ (fun q hq => ⟨r, by have := (h5 q hq).2; rwa [h1] at this⟩),
    due_same h5', stylesIn_append, movable_styles h2, List.append_nil, h4]
  rfl

/-! ## Hydration -/

theorem climb_mapIdx {f : Nat → DN → DN} (hf : ∀ i d, (f i d).parent = d.parent) : ∀ n i, climb (ns.mapIdx f) n i = climb ns n i
  | 0, _ => rfl
  | n + 1, i => by
    simp only [climb, List.getElem?_mapIdx]
    cases ns[i]? with
    | none => rfl
    | some d =>
      simp only [Option.map_some, hf]
      cases d.parent with
      | none => rfl
      | some p => exact climb_mapIdx hf n p

theorem target_claim (f : Nat → DN → Bool) (m : Nat) (ns : List DN) (a : Nat) : targetOf (claim f m ns) a = targetOf ns a := by
  have h1 : ∀ i d, (if f i d then ({ d with owner := some m } : DN) else d).parent = d.parent := by intro i d; split <;> rfl
  have h2 : ∀ i d, (if f i d then ({ d with owner := some m } : DN) else d).kind = d.kind := by intro i d; split <;> rfl
  have h3 : ∀ i d, (if f i d then ({ d with owner := some m } : DN) else d).doc = d.doc := by intro i d; split <;> rfl
  have hh : ∀ u, headOf (claim f m ns) u = headOf ns u := fun u =>
    headOf_mapIdx u ns _ fun i d _ => by unfold isHeadOf; rw [h1, h2]
  have hr : rootOf (claim f m ns) a = rootOf ns a := by
    unfold rootOf claim; rw [List.length_mapIdx]; exact climb_mapIdx h1 _ _
  unfold targetOf
  rw [hr]
  have hg : (claim f m ns)[rootOf ns a]? = ns[rootOf ns a]?.map (fun d => if f (rootOf ns a) d then { d with owner := some m } else d) := by
    simp [claim]
  rw [hg]
  cases ns[rootOf ns a]? with
  | none => rfl
  | some d => simp only [Option.map_some, h2, h3, hh]

theorem steps_claim (f : Nat → DN → Bool) (m : Nat) : ∀ n i, Steps ns n i r → Steps (claim f m ns) n i r
  | 0, i, ⟨h1, d, h2, h3⟩ => ⟨h1, _, by simp only [claim, List.getElem?_mapIdx, h2, Option.map_some]; rfl, by split <;> exact h3⟩
  | n + 1, i, ⟨d, p, h1, h2, h3⟩ =>
    ⟨_, p, by simp only [claim, List.getElem?_mapIdx, h1, Option.map_some]; rfl, by split <;> exact h2, steps_claim f m n p h3⟩

/-- **What hydrating does** (sec-css-output-injected-client): the same as mounting, for the style elements that the page has already. -/
theorem hydrate_styles (cs : List Compiled) (hp : s.pend = []) (hr : RootIs s.nodes t r) (c : Nat) (body : List Out) (u : Nat) :
    stylesIn (run cs s [.hydrate t c body, .flush]).nodes u =
      adds (stylesIn s.nodes u) (if targetOf s.nodes t = some u then injectedSheets cs (c :: instsL body) else []) := by
  simp only [run, List.foldl_cons, List.foldl_nil, step, hp, List.nil_append]
  rw [flush_styles _ _ (fun q hq => ?_), due_same (o := targetOf s.nodes t) (fun q hq => ?_)]
  · congr 1
    · exact stylesIn_mapIdx u _ _ fun i d _ => by split <;> rfl
    · simp only [List.map_map, Function.comp_def, List.map_id', injectedSheets]
  · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hq
    exact target_claim _ _ _ _
  · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := hr
    exact ⟨r, n, steps_claim _ _ n t hn⟩

/-! ## Mounting: the requirements -/

theorem sheet_injected {l : List Nat} {c : Nat} {k : Comp} (hc : c ∈ l) (hk : comps[c]? = some k)
    (hi : k.injected = true ∨ k.customElement = true) : k.content ∈ injectedSheets (comps.map compile) l :=
  mem_injected.mpr ⟨c, hc, compile k, compiled_get hk, by simpa [compile, Compiled.injects] using hi, rfl⟩

/-- Where the style sheets of an instance mounted at `t` go when `v` is the target of `t`: `v` gets the style sheet of every
    created instance (the mounted component and those in it, at any depth) that has an injected one; no other node of
    the page gets or loses a style element; and what `v` had it keeps. -/
theorem mount_target (hp : s.pend = []) (hr : RootIs s.nodes t r) (hv : targetOf s.nodes t = some v) (c : Nat) (body : List Out) :
    (∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true ∨ k.customElement = true →
      HasStyle (run (comps.map compile) s [.mount t c body, .flush]).nodes v k.content) ∧
    ∀ u, u ≠ v → stylesIn (run (comps.map compile) s [.mount t c body, .flush]).nodes u = stylesIn s.nodes u := by
  refine ⟨fun c' k hc hk hi => ?_, fun u hu => ?_⟩
  · rw [← mem_styles, mount_styles _ hp hr, ite_eq_left hv]
    obtain ⟨_, _, _, _, h4⟩ := adds_ext (injectedSheets (comps.map compile) (c :: instsL body)) (stylesIn s.nodes v)
    exact h4 _ (sheet_injected hc hk hi)
  · rw [mount_styles _ hp hr, ite_eq_right (by rw [hv]; simpa using Ne.symm hu)]
    rfl

/-- The style sheets of a tree are those that its elements get their properties from (sec-scoped-styles): a rule of one of them that matches
    the element instance `w` on the page as the style sheet sees it gives `w` its properties, and there are no others. -/
theorem mem_propsFor (cs : List Compiled) (o : Opq Own) (l : List Content) (T : Tree Own) (w : Own) (prop : String) :
    prop ∈ propsFor cs o l T w ↔ ∃ x ∈ l, ∃ p ∈ treePos [] (view cs x.scope T), p.info.src = some w ∧
      ∃ R ∈ x.rules, applies o R p = true ∧ prop ∈ R.props := by
  simp only [propsFor, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, p, ⟨hp, hw⟩, R, ⟨hR, ha⟩, h⟩; exact ⟨x, hx, p, hp, hw, R, hR, ha, h⟩
  · rintro ⟨x, hx, p, hp, hw, R, hR, ha, h⟩; exact ⟨x, hx, p, ⟨hp, hw⟩, R, ⟨hR, ha⟩, h⟩

theorem sheets_doc {ns : List DN} {d : DN} (hf : ns[r]? = some d) (hk : d.kind = .doc) (hh : headOf ns r = some h)
    (ext : Nat → List Content) {x : Content} (hx : HasStyle ns h x) : x ∈ sheetsOf ns ext r := by
  unfold sheetsOf; rw [hf]; simp only [hk, hh, Option.map_some, Option.getD_some]
  exact List.mem_append_right _ (mem_styles.mpr hx)

/-- **css.injected.client.** Mounting a component compiled with `css: "injected"` at a node `t` of a document `r` with the head `h`: when the
    first effects have run, `h` has a `style` element with the effective style sheet of the component, and of each
    component with an injected style sheet that has an instance in it; these style sheets are among those that apply to the
    tree of the document, so (`mem_propsFor`) every rule of them that matches an element of the document gives it its
    properties. -/
theorem injected_client (hf : Free s.nodes) (hp : s.pend = []) (hr : RootIs s.nodes t r) {d : DN} (hd : s.nodes[r]? = some d) (hk : d.kind = .doc)
    (hh : headOf s.nodes r = some h) (c : Nat) (body : List Out) :
    ∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true ∨ k.customElement = true →
      let ns' := (run (comps.map compile) s [.mount t c body, .flush]).nodes
      HasStyle ns' h k.content ∧ headOf ns' r = some h ∧
      ∀ ext (o : Opq Own) (T : Tree Own) (R : FlatRule), R ∈ effectiveG k.sheet k.marks →
        ∀ p ∈ treePos [] (view (comps.map compile) k.scope T), ∀ w, p.info.src = some w → applies o R p = true →
          ∀ prop ∈ R.props, prop ∈ propsFor (comps.map compile) o (sheetsOf ns' ext r) T w := by
  intro c' k hc hk' hi
  have hs := (mount_target (comps := comps) hp hr (by rw [target_doc hr hd hk]; exact hh) c body).1 c' k hc hk' hi
  have hl := later_run (comps.map compile) [.mount t c body, .flush] s hf
  have hh' := (hl.head r).trans hh
  obtain ⟨d', h1, h2, _⟩ := hl.stays r d hd (by simp [movable, hk])
  refine ⟨hs, hh', fun ext o T R hR p hp w hw ha prop hprop => ?_⟩
  exact (mem_propsFor _ _ _ _ _ _).mpr ⟨k.content, sheets_doc h1 (h2.trans hk) hh' ext hs, p, hp, hw, R, hR, ha, hprop⟩

/-- **css.injected.shadow-root.** When the node `t` is in a shadow tree with the root `r`, the style elements are appended to `r`, and no other
    node gets one, in particular no `head` of any document. They apply to the elements of the shadow tree. -/
theorem injected_shadow (hf : Free s.nodes) (hp : s.pend = []) (hr : RootIs s.nodes t r) {d : DN} {host : Nat} (hd : s.nodes[r]? = some d)
    (hk : d.kind = .shadow host) (c : Nat) (body : List Out) :
    let ns' := (run (comps.map compile) s [.mount t c body, .flush]).nodes
    (∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true ∨ k.customElement = true →
      HasStyle ns' r k.content ∧ ∀ ext, k.content ∈ sheetsOf ns' ext r) ∧
    (∀ u, u ≠ r → stylesIn ns' u = stylesIn s.nodes u) ∧
    ∀ g h', headOf s.nodes g = some h' → headOf ns' g = some h' ∧ stylesIn ns' h' = stylesIn s.nodes h' := by
  have hv := target_shadow hr hd hk
  have hm := mount_target (comps := comps) hp hr hv c body
  have hl := later_run (comps.map compile) [.mount t c body, .flush] s hf
  refine ⟨fun c' k hc hk' hi => ⟨hm.1 c' k hc hk' hi, fun ext => ?_⟩, hm.2, fun g h' hg => ⟨(hl.head g).trans hg, hm.2 h' ?_⟩⟩
  · obtain ⟨d', h1, h2, _⟩ := hl.stays r d hd (by simp [movable, hk])
    unfold sheetsOf; rw [h1]; simp only [h2, hk]
    exact List.mem_append_right _ (mem_styles.mpr (hm.1 c' k hc hk' hi))
  · rintro rfl
    obtain ⟨d', h1, h2, _⟩ := headOf_node hg
    rw [hd] at h1; cases h1; rw [hk] at h2; cases h2

/-- **css.injected.detached.** When the root `r` of the node `t` is neither a Document nor a ShadowRoot (an element that is not connected, or a
    DocumentFragment), the style elements are appended to the `head` of the node document of `r`, whichever document it is,
    and no other node gets one: none in the tree of `t`. -/
theorem injected_detached (hp : s.pend = []) (hr : RootIs s.nodes t r) {d e : DN} (hd : s.nodes[r]? = some d) (hk : d.kind ≠ .doc)
    (hs : ∀ host, d.kind ≠ .shadow host) (he : s.nodes[d.doc]? = some e) (hek : e.kind = .doc ∧ e.parent = none)
    (hh : headOf s.nodes d.doc = some h) (c : Nat) (body : List Out) :
    let ns' := (run (comps.map compile) s [.mount t c body, .flush]).nodes
    (∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true ∨ k.customElement = true → HasStyle ns' h k.content) ∧
    (∀ u, u ≠ h → stylesIn ns' u = stylesIn s.nodes u) ∧
    ∀ u, RootIs s.nodes u r → stylesIn ns' u = stylesIn s.nodes u := by
  have hm := mount_target (comps := comps) hp hr ((target_other hr hd hk hs).trans hh) c body
  refine ⟨hm.1, hm.2, fun u hu => hm.2 u ?_⟩
  rintro rfl
  obtain ⟨e', h1, _, h3⟩ := headOf_node hh
  have : RootIs s.nodes u d.doc := ⟨1, e', d.doc, h1, h3, rfl, e, he, hek.2⟩
  have := root_unique hu this
  rw [← this, hd] at he
  cases he
  exact hk hek.1

/-- **css.injected.other-document.** When the node `t` is in the document `r`, the style elements are appended to the `head` of `r`; the head
    of every other document `g`, such as the global `document`, has the style elements that it had. -/
theorem injected_other_document (hp : s.pend = []) (hr : RootIs s.nodes t r) {d : DN} (hd : s.nodes[r]? = some d) (hk : d.kind = .doc)
    (hh : headOf s.nodes r = some h) (c : Nat) (body : List Out) :
    let ns' := (run (comps.map compile) s [.mount t c body, .flush]).nodes
    (∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true ∨ k.customElement = true → HasStyle ns' h k.content) ∧
    ∀ g h', g ≠ r → headOf s.nodes g = some h' → stylesIn ns' h' = stylesIn s.nodes h' := by
  have hm := mount_target (comps := comps) hp hr ((target_doc hr hd hk).trans hh) c body
  refine ⟨hm.1, fun g h' hg hh' => hm.2 h' ?_⟩
  rintro rfl
  obtain ⟨_, h1, _, h3⟩ := headOf_node hh
  obtain ⟨_, h1', _, h3'⟩ := headOf_node hh'
  rw [h1] at h1'; cases h1'; rw [h3] at h3'; cases h3'
  exact hg rfl

/-- The time at which the target is chosen (step 1 of sec-css-output-injected-client): for a first effect that has not run in
    any state, the root is that of the node at which the instance is inserted when the effects run, whatever moved
    since the mount. Nodes that are the target of no first effect get no style element. -/
theorem injected_at_flush (hroot : ∀ q ∈ s.pend, ∃ r, RootIs s.nodes q.anchor r) :
    (∀ q ∈ s.pend, ∀ u k, targetOf s.nodes q.anchor = some u → comps[q.comp]? = some k →
      HasStyle (step (comps.map compile) s .flush).nodes u k.content) ∧
    ∀ u, (∀ q ∈ s.pend, targetOf s.nodes q.anchor ≠ some u) → stylesIn (step (comps.map compile) s .flush).nodes u = stylesIn s.nodes u := by
  have hf := flush_styles (cs := comps.map compile) s.pend s.nodes hroot
  refine ⟨fun q hq u k hu hk => ?_, fun u hu => ?_⟩
  · rw [← mem_styles]
    simp only [step]
    rw [hf u]
    obtain ⟨_, _, _, _, h4⟩ := adds_ext (due (comps.map compile) s.nodes s.pend u) (stylesIn s.nodes u)
    refine h4 _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩)
    rw [ite_eq_left hu, compiled_get hk]
    simp [compile]
  · simp only [step]
    rw [hf u, show due (comps.map compile) s.nodes s.pend u = [] from
      List.flatMap_eq_nil_iff.mpr fun q hq => by rw [ite_eq_right (hu q hq)]]
    rfl

/-- **css.injected.per-component.** Every component with an injected style sheet that has an instance in the mounted one adds
    its own: the target has a `style` element with exactly the style sheet of that component, also when the style sheets
    of two components are the same text. Two of them with different `filename` options (and without `cssHash`) have different
    `style` elements. -/
theorem injected_per_component (hp : s.pend = []) (hr : RootIs s.nodes t r) (hv : targetOf s.nodes t = some v) (c : Nat) (body : List Out)
    {c1 c2 : Nat} {k1 k2 : Comp} (h1 : c1 ∈ c :: instsL body) (h2 : c2 ∈ c :: instsL body) (hk1 : comps[c1]? = some k1)
    (hk2 : comps[c2]? = some k2) (hi1 : k1.injected = true ∨ k1.customElement = true) (hi2 : k2.injected = true ∨ k2.customElement = true) :
    let ns' := (run (comps.map compile) s [.mount t c body, .flush]).nodes
    HasStyle ns' v k1.content ∧ HasStyle ns' v k2.content ∧
    (k1.cssHash = none → k2.cssHash = none → k1.filename ≠ k2.filename →
      ∃ (i1 i2 : Nat) (d1 d2 : DN), i1 ≠ i2 ∧ ns'[i1]? = some d1 ∧ ns'[i2]? = some d2 ∧ d1.parent = some v ∧ d2.parent = some v ∧
        d1.kind = .style k1.content ∧ d2.kind = .style k2.content) := by
  have hm := (mount_target (comps := comps) hp hr hv c body).1
  have a1 := hm c1 k1 h1 hk1 hi1
  have a2 := hm c2 k2 h2 hk2 hi2
  refine ⟨a1, a2, fun n1 n2 hn => ?_⟩
  obtain ⟨i1, d1, h3, h4, h5⟩ := a1
  obtain ⟨i2, d2, h6, h7, h8⟩ := a2
  refine ⟨i1, i2, d1, d2, ?_, h3, h6, h5, h8, h4, h7⟩
  rintro rfl
  rw [h3] at h6; cases h6
  rw [h4] at h7
  have : k1.content = k2.content := by injection h7
  exact scope_ne n1 n2 hn (congrArg Content.scope this)

/-- **css.injected.persist.** On every page and for every sequence of operations, among them the destruction of any mounts: a `style` element that
    a component added stays the same node at the same place, a document keeps its `head`, and the style
    sheets that applied to a tree still apply to it. In the model the destruction removes every node that belongs to the
    mount; `Free` says that the style elements belong to none, which AppendStyles keeps (`later_run`). -/
theorem injected_persist (cs : List Compiled) (s : St) (hf : Free s.nodes) (ops : List Op) :
    (∀ (i : Nat) (d : DN) x, s.nodes[i]? = some d → d.kind = .style x →
      ∃ d' : DN, (run cs s ops).nodes[i]? = some d' ∧ d'.kind = .style x ∧ d'.parent = d.parent) ∧
    (∀ u, headOf (run cs s ops).nodes u = headOf s.nodes u) ∧
    ∀ ext r x, x ∈ sheetsOf s.nodes ext r → x ∈ sheetsOf (run cs s ops).nodes ext r := by
  have hl := later_run cs ops s hf
  have hmem : ∀ u x, x ∈ stylesIn s.nodes u → x ∈ stylesIn (run cs s ops).nodes u := by
    intro u x hx
    obtain ⟨new, h1, _⟩ := hl.grows u
    rw [h1]; exact List.mem_append_left _ hx
  refine ⟨fun i d x hd hk => ?_, hl.head, fun ext r x hx => ?_⟩
  · obtain ⟨d', h1, h2, h3⟩ := hl.stays i d hd (by simp [movable, hk])
    exact ⟨d', h1, h2.trans hk, h3⟩
  · unfold sheetsOf at hx ⊢
    split at hx
    · simp at hx
    · rename_i d hd
      split at hx
      · rename_i host hk
        obtain ⟨d', h1, h2, _⟩ := hl.stays r d hd (by simp [movable, hk])
        rw [h1]; simp only [h2, hk]
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (hmem _ _ hx)
      · rename_i hk
        obtain ⟨d', h1, h2, _⟩ := hl.stays r d hd (by simp [movable, hk])
        rw [h1]; simp only [h2, hk, hl.head r]
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · refine List.mem_append_right _ ?_
          cases hh : headOf s.nodes r with
          | none => rw [hh] at hx; simp at hx
          | some h => rw [hh] at hx; exact hmem _ _ hx
      · simp at hx

/-- css.injected.persist for one component: after it was mounted and its first effects have run, its style element is at the target after any further operations, such as
    the destruction of this mount and of all others. -/
theorem injected_kept (hf : Free s.nodes) (hp : s.pend = []) (hr : RootIs s.nodes t r) (hv : targetOf s.nodes t = some v) (c : Nat) (body : List Out)
    {k : Comp} (hk : comps[c]? = some k) (hi : k.injected = true ∨ k.customElement = true) (ops : List Op) :
    HasStyle (run (comps.map compile) s ([.mount t c body, .flush] ++ ops)).nodes v k.content := by
  have h1 := (mount_target (comps := comps) hp hr hv c body).1 c k (by simp) hk hi
  have hl := later_run (comps.map compile) [.mount t c body, .flush] s hf
  obtain ⟨i, d, h2, h3, h4⟩ := h1
  obtain ⟨d', h5, h6, h7⟩ := (injected_persist (comps.map compile) _ hl.free ops).1 i d _ h2 h3
  exact ⟨i, d', by rw [run, List.foldl_append]; exact h5, h6, h7.trans h4⟩

/-! ## External style sheets -/

/-- The components of the instances that the operations create. -/
def created (ops : List Op) : List Nat := ops.flatMap fun
  | .mount _ c body | .hydrate _ c body => c :: instsL body
  | _ => []

mutual

theorem put_comps (cs : List Compiled) (m : Nat) : ∀ (y : Out) (c p : Nat) (x : List DN × List Pend),
    ∃ ps, (put cs (some m) c p y x).2 = x.2 ++ ps ∧ ∀ q ∈ ps, q.comp ∈ instsO y ∧ injects cs q.comp = true
  | .el tag attrs e kids, c, p, x => by
    simp only [put, instsO]
    exact putL_comps cs m kids c x.1.length _
  | .inst c' body, c, p, x => by
    simp only [put, instsO]
    obtain ⟨ps, h1, h2⟩ := putL_comps cs m body c' p (x.1 ++ [{ kind := .anchor, parent := some p, doc := docOf x.1 p, owner := some m }],
      if injects cs c' then x.2 ++ [⟨m, x.1.length, c'⟩] else x.2)
    rw [h1]
    cases hi : injects cs c' with
    | false => exact ⟨ps, by simp, fun q hq => ⟨List.mem_cons_of_mem _ (h2 q hq).1, (h2 q hq).2⟩⟩
    | true =>
      refine ⟨⟨m, x.1.length, c'⟩ :: ps, by simp, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨List.mem_cons_self .., hi⟩
      · exact ⟨List.mem_cons_of_mem _ (h2 q hq).1, (h2 q hq).2⟩
  | .snip c' body, c, p, x => by
    simp only [put, instsO]; exact putL_comps cs m body c' p x

theorem putL_comps (cs : List Compiled) (m : Nat) : ∀ (l : List Out) (c p : Nat) (x : List DN × List Pend),
    ∃ ps, (putL cs (some m) c p l x).2 = x.2 ++ ps ∧ ∀ q ∈ ps, q.comp ∈ instsL l ∧ injects cs q.comp = true
  | [], c, p, x => ⟨[], by simp [putL], by simp⟩
  | y :: ys, c, p, x => by
    obtain ⟨ps, h1, h2⟩ := put_comps cs m y c p x
    obtain ⟨ps', h3, h4⟩ := putL_comps cs m ys c p (put cs (some m) c p y x)
    refine ⟨ps ++ ps', by rw [putL, h3, h1, List.append_assoc], fun q hq => ?_⟩
    simp only [instsL, List.mem_append]
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨Or.inl (h2 q hq).1, (h2 q hq).2⟩
    · exact ⟨Or.inr (h4 q hq).1, (h4 q hq).2⟩

end

/-- The first effects that have not run after an operation: those before, and those of created instances with an injected
    style sheet. -/
theorem step_pend (cs : List Compiled) (s : St) (op : Op) : ∀ q ∈ (step cs s op).pend, q ∈ s.pend ∨ q.comp ∈ created [op] ∧ injects cs q.comp = true := by
  cases op with
  | mount t c body =>
    obtain ⟨ps, h1, h2⟩ := put_comps cs s.mounts (.inst c body) c t (s.nodes, s.pend)
    intro q hq
    simp only [step, h1, List.mem_append] at hq
    rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr (by simpa [created, instsO] using h2 q hq)
  | hydrate t c body =>
    intro q hq
    simp only [step, List.mem_append, List.mem_map, List.mem_filter] at hq
    rcases hq with hq | ⟨c', ⟨h1, h2⟩, rfl⟩
    · exact Or.inl hq
    · exact Or.inr ⟨by simpa [created] using h1, h2⟩
  | destroy m => intro q hq; simp only [step, List.mem_filter] at hq; exact Or.inl hq.1
  | move i p => intro q hq; simp only [step] at hq; split at hq <;> exact Or.inl hq
  | remove i => intro q hq; exact Or.inl hq
  | flush => intro q hq; simp [step] at hq

theorem flush_origin (cs : List Compiled) (u : Nat) (x : Content) : ∀ (ps : List Pend) (ns : List DN),
    x ∈ stylesIn (ps.foldl (fun ns q => appendTo cs ns q.anchor q.comp) ns) u →
    x ∈ stylesIn ns u ∨ ∃ q ∈ ps, ∃ k, cs[q.comp]? = some k ∧ k.content = x
  | [], _, h => Or.inl h
  | q :: ps, ns, h => by
    rcases flush_origin cs u x ps _ h with h | ⟨q', hq, k, h1⟩
    · dsimp only at h
      rw [appendTo_styles] at h
      obtain ⟨new, h1, _, h3, _⟩ := adds_ext (if targetOf ns q.anchor = some u then (cs[q.comp]?.map (·.content)).toList else []) (stylesIn ns u)
      rw [h1] at h
      rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · have := (h3 x h).2
        split at this
        · simp only [Option.mem_toList, Option.map_eq_some_iff] at this
          exact Or.inr ⟨q, List.mem_cons_self .., this⟩
        · simp at this
    · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq, k, h1⟩

theorem reparent_mem {f : Nat → DN → Bool} {x : Content} (h : x ∈ stylesIn (reparent f none ns) u) : x ∈ stylesIn ns u := by
  simp only [stylesIn, reparent, List.mem_filterMap, List.mem_mapIdx] at h ⊢
  obtain ⟨d, ⟨i, hi, rfl⟩, hx⟩ := h
  refine ⟨ns[i], List.getElem_mem hi, ?_⟩
  split at hx
  · unfold styleIn at hx; split at hx <;> simp at hx
  · exact hx

/-- Where a style element comes from: on any page and after any operations, each one was there before, or holds the style sheet of a component with an injected
    style sheet of which an instance was created. -/
theorem style_origin (cs : List Compiled) (u : Nat) (x : Content) : ∀ (ops : List Op) (s : St),
    x ∈ stylesIn (run cs s ops).nodes u → x ∈ stylesIn s.nodes u ∨
      ∃ c k, (c ∈ created ops ∧ injects cs c = true ∨ ∃ q ∈ s.pend, q.comp = c) ∧ cs[c]? = some k ∧ k.content = x
  | [], _, h => Or.inl h
  | op :: ops, s, h => by
    have hcr : created (op :: ops) = created [op] ++ created ops := by simp [created]
    rcases style_origin cs u x ops (step cs s op) h with h | ⟨c, k, hc, hk⟩
    · cases op with
      | flush =>
        rcases flush_origin cs u x s.pend s.nodes h with h | ⟨q, hq, k, hk⟩
        · exact Or.inl h
        · exact Or.inr ⟨q.comp, k, Or.inr ⟨q, hq, rfl⟩, hk⟩
      | mount t c body =>
        obtain ⟨xs, h1, h2⟩ := put_nodes cs (some s.mounts) (.inst c body) c t (s.nodes, s.pend)
        simp only [step, h1, stylesIn_append, movable_styles h2, List.append_nil] at h
        exact Or.inl h
      | hydrate t c body =>
        refine Or.inl ?_
        have := stylesIn_mapIdx u s.nodes (fun i d => if d.owner.isNone && movable d && under s.nodes t (s.nodes.length + 1) i && i != t
          then { d with owner := some s.mounts } else d) fun i d _ => by split <;> rfl
        rw [← this]; exact h
      | destroy m => exact Or.inl (reparent_mem h)
      | move i p =>
        simp only [step] at h
        split at h
        · exact Or.inl h
        · refine Or.inl ?_
          rw [← stylesIn_mapIdx u s.nodes (fun j d => if j == i && movable d then { d with parent := some p } else d) fun j d hd =>
            mild_styleIn (mild_reparent (f := fun j d => j == i && movable d) (some p) fun _ d _ hf => by simp at hf; exact hf.2) u j d hd]
          change x ∈ stylesIn (reparent (fun j d => j == i && movable d) (some p) s.nodes) u
          rw [← stylesIn_mapIdx u (reparent (fun j d => j == i && movable d) (some p) s.nodes)
            (fun j d => if under s.nodes i (s.nodes.length + 1) j then { d with doc := docOf s.nodes p } else d) fun i d _ => by split <;> rfl]
          exact h
      | remove i => exact Or.inl (reparent_mem h)
    · refine Or.inr ⟨c, k, ?_, hk⟩
      rw [hcr]
      rcases hc with hc | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨List.mem_append_right _ hc.1, hc.2⟩
      · rcases step_pend cs s op q hq with hq | hq
        · exact Or.inr ⟨q, hq, rfl⟩
        · exact Or.inl ⟨List.mem_append_left _ hq.1, hq.2⟩

/-- **css.output.external, on the client.** On every page and for every sequence of operations in which only components compiled with
    `css: "external"` (and not as custom elements) are instantiated, mounted or hydrated: no `style` element is added to any
    node, and none is removed. (`style_origin`: beside other components too, no style element comes from them.) -/
theorem external_client (hf : Free s.nodes) (hp : s.pend = []) (ops : List Op)
    (hx : ∀ c ∈ created ops, ∀ k, comps[c]? = some k → k.injected = false ∧ k.customElement = false) (u : Nat) :
    stylesIn (run (comps.map compile) s ops).nodes u = stylesIn s.nodes u := by
  obtain ⟨new, h1, _, h3⟩ := (later_run (comps.map compile) ops s hf).grows u
  cases new with
  | nil => simpa using h1
  | cons x xs =>
    refine absurd ?_ (h3 x (by simp))
    rcases style_origin (comps.map compile) u x ops s (by rw [h1]; simp) with h | ⟨c, k, hc, hk, _⟩
    · exact h
    · rw [hp] at hc
      rcases hc with ⟨hc, hi⟩ | ⟨q, hq, _⟩
      · rw [List.getElem?_map, Option.map_eq_some_iff] at hk
        obtain ⟨k', hk', rfl⟩ := hk
        simp [injects, hk', compile, Compiled.injects, hx c hc k' hk'] at hi
      · simp at hq

theorem mem_serverHead (content : List String) (l : List ServerComp) (c : Nat) :
    .inr c ∈ serverHead content l ↔ ∃ x ∈ l, x.comp = c ∧ x.injected = true ∧ x.customElement = false := by
  simp only [serverHead, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right,
    mem_firstOcc, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨x, ⟨h1, h2, h3⟩, h4⟩; exact ⟨x, h1, h4, h2, h3⟩
  · rintro ⟨x, h1, h4, h2, h3⟩; exact ⟨x, ⟨h1, h2, h3⟩, h4⟩

theorem mem_rendered {l : List Nat} {x : ServerComp} :
    x ∈ rendered cs l ↔ ∃ c ∈ l, ∃ k, cs[c]? = some k ∧ x = ⟨c, k.injected, k.customElement⟩ := by
  simp only [rendered, List.mem_filterMap, Option.map_eq_some_iff]
  exact exists_congr fun c => and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => eq_comm

/-- **css.output.external, on the server.** The `head` of server rendering has a style sheet of a component exactly if it was rendered,
    is compiled with `css: "injected"` and not as a custom element: none of a component compiled with `css: "external"`. -/
theorem external_server (content : List String) (l : List Nat) (c : Nat) {k : Comp} (hk : comps[c]? = some k) :
    .inr c ∈ serverHead content (rendered (comps.map compile) l) ↔ c ∈ l ∧ k.injected = true ∧ k.customElement = false := by
  rw [mem_serverHead]
  constructor
  · rintro ⟨x, hx, rfl, h1, h2⟩
    obtain ⟨c, hc, k', hk', rfl⟩ := mem_rendered.mp hx
    rw [compiled_get hk] at hk'; cases hk'
    exact ⟨hc, h1, h2⟩
  · rintro ⟨hc, h1, h2⟩
    exact ⟨_, mem_rendered.mpr ⟨c, hc, _, compiled_get hk, rfl⟩, rfl, h1, h2⟩

/-- **css.output.external, the returned CSS.** For a component compiled with `css: "external"` the compiler returns the effective style sheet, and
    when the application adds it to a tree (`ext r`: the document, or a shadow tree), the rules of the component apply there: a rule at any
    depth of the style sheet that is kept gives an element instance of the page its declarations if `elems` holds for one of
    its used selectors, that is, if the selector denotes the element as sec-scoped-styles says (package
    17-styling-07), the scope being that of this component among all on the page (`view`). For an injected style sheet
    nothing is returned. -/
theorem external_applies {k : Comp} :
    ((compile k).returned = none ↔ k.injected = true ∨ k.customElement = true) ∧
    (k.injected = false → k.customElement = false → (compile k).returned = some k.content ∧
      ∀ {rc : RCtx} {sel : List Cx} {block : List Item}, KeptAt k.marks.used [] k.sheet rc sel block → (usedOf k.marks.used sel).isEmpty = false →
        isLoneGlobal sel = false → ∃ Q', ∃ R ∈ k.content.rules, R.props = propsOf block ∧
          (∀ (o : Opq Own) p, applies o R p = true ↔
            ∃ c ∈ usedOf k.marks.used sel, elems o Q' (unusedArgs k.marks.used sel) k.marks.rels c p = true) ∧
          ∀ (cs : List Compiled) (ns : List DN) (ext : Nat → List Content) r d, ns[r]? = some d → (d.kind = .doc ∨ ∃ host, d.kind = .shadow host) →
            k.content ∈ ext r → ∀ (o : Opq Own) T, ∀ p ∈ treePos [] (view cs k.scope T), ∀ w, p.info.src = some w → applies o R p = true →
              ∀ prop ∈ propsOf block, prop ∈ propsFor cs o (sheetsOf ns ext r) T w) := by
  refine ⟨by cases h : k.injected <;> simp [Compiled.returned, Compiled.injects, compile, h], fun h1 h2 => ⟨by simp [Compiled.returned, Compiled.injects, compile, h1, h2], ?_⟩⟩
  intro rc sel block hkept hu hl
  obtain ⟨Q', _, R, hR, hprops, hiff⟩ := kept_applies (envOf k.sheet) hkept hu hl none false
  refine ⟨Q', R, hR, hprops, fun o p => hiff o p, ?_⟩
  intro cs ns ext r d hd hdk hext o T p hp w hw ha prop hprop
  refine (mem_propsFor _ _ _ _ _ _).mpr ⟨k.content, ?_, p, hp, hw, R, hR, ha, by rw [hprops]; exact hprop⟩
  unfold sheetsOf; rw [hd]
  rcases hdk with hdk | ⟨host, hdk⟩ <;> simp only [hdk] <;> exact List.mem_append_left _ hext

/-! ## Server-rendered pages -/

theorem headNodes_noHead (cs : List Compiled) (h d : Nat) (l : List (String ⊕ Nat)) : NoHead (headNodes cs h d l) := by
  intro x hx u
  obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hx
  cases y with
  | inl s => simp at hy; subst hy; rfl
  | inr c => simp only [Option.map_eq_some_iff] at hy; obtain ⟨k, _, rfl⟩ := hy; rfl

theorem mem_headNodes (cs : List Compiled) (h d : Nat) (l : List (String ⊕ Nat)) (x : Content) :
    x ∈ stylesIn (headNodes cs h d l) h ↔ ∃ c, .inr c ∈ l ∧ ∃ k, cs[c]? = some k ∧ k.content = x := by
  simp only [stylesIn, headNodes, List.mem_filterMap]
  constructor
  · rintro ⟨n, ⟨y, hy, h1⟩, h2⟩
    cases y with
    | inl s => simp at h1; subst h1; simp [styleIn] at h2
    | inr c =>
      simp only [Option.map_eq_some_iff] at h1; obtain ⟨k, hk, rfl⟩ := h1
      exact ⟨c, hy, k, hk, by simpa [styleIn] using h2⟩
  · rintro ⟨c, hc, k, hk, rfl⟩
    exact ⟨_, ⟨.inr c, hc, by simp [hk]; rfl⟩, by simp [styleIn]⟩

/-- **css.injected.hydrate, on any page.** Whatever happens on a page (hydration included), for each node `u` the number of style elements with a style
    sheet that `u` has already does not change: no second copy is added, and the first one stays. -/
theorem no_second_copy (cs : List Compiled) (s : St) (hf : Free s.nodes) (ops : List Op) (u : Nat) (x : Content) (hx : HasStyle s.nodes u x) :
    (stylesIn (run cs s ops).nodes u).count x = (stylesIn s.nodes u).count x := by
  obtain ⟨new, h1, _, h3⟩ := (later_run cs ops s hf).grows u
  rw [h1, List.count_append, List.count_eq_zero.mpr fun h => h3 x h (mem_styles.mpr hx), Nat.add_zero]

/-- **css.injected.hydrate, for the output of server rendering.** Let the page `serve` have the output of server rendering for a component and the instances
    in it: the nodes in the target `t` in the document `r`, and in the head of `r` the `head` of the result (`serverHead`,
    css.injected.server) with any other content. Hydrating it with the same instances adds no style element at all: every node has the style elements that
    the page came with, and the head has the style sheet of each component compiled with `css: "injected"`. (A component
    compiled as a custom element is not in the server head, ce.server.no-css, so its style sheet is added once.) -/
theorem hydrate_server (hp : s.pend = []) (hr : RootIs s.nodes t r) {d : DN} (hd : s.nodes[r]? = some d) (hk : d.kind = .doc)
    (hh : headOf s.nodes r = some h) (c : Nat) (body : List Out) (content : List String)
    (hce : ∀ c' ∈ c :: instsL body, ∀ k, comps[c']? = some k → k.customElement = false) :
    let page := serve (comps.map compile) s r h t c body content
    (∀ u, stylesIn (run (comps.map compile) page [.hydrate t c body, .flush]).nodes u = stylesIn page.nodes u) ∧
    ∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true → HasStyle page.nodes h k.content := by
  obtain ⟨xs, h1, h2⟩ := put_nodes (comps.map compile) none (.inst c body) c t (s.nodes, s.pend)
  have hn : (serve (comps.map compile) s r h t c body content).nodes =
      s.nodes ++ (xs ++ headNodes (comps.map compile) h r (serverHead content (rendered (comps.map compile) (c :: instsL body)))) := by
    simp only [serve, h1, List.append_assoc]
  have hno : NoHead (xs ++ headNodes (comps.map compile) h r (serverHead content (rendered (comps.map compile) (c :: instsL body)))) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact movable_noHead h2 x hx
    · exact headNodes_noHead _ _ _ _ x hx
  have hall : ∀ c' k, c' ∈ c :: instsL body → comps[c']? = some k → k.injected = true →
      k.content ∈ stylesIn (serve (comps.map compile) s r h t c body content).nodes h := by
    intro c' k hc hk' hi
    rw [hn, stylesIn_append, stylesIn_append]
    refine List.mem_append_right _ (List.mem_append_right _ ((mem_headNodes _ _ _ _ _).mpr ⟨c', ?_, compile k, compiled_get hk', rfl⟩))
    exact (external_server content _ c' hk').mpr ⟨hc, hi, hce c' hc k hk'⟩
  refine ⟨fun u => ?_, fun c' k hc hk' hi => mem_styles.mp (hall c' k hc hk' hi)⟩
  rw [hydrate_styles (r := r) (comps.map compile) (by exact hp) (by rw [hn]; exact root_append _ hr)]
  split
  · rename_i hu
    rw [hn, target_append hr hno, target_doc hr hd hk, hh] at hu
    cases hu
    refine adds_same _ _ fun x hx => ?_
    obtain ⟨c', hc, k', hk', hi, rfl⟩ := mem_injected.mp hx
    rw [List.getElem?_map, Option.map_eq_some_iff] at hk'
    obtain ⟨k, hk', rfl⟩ := hk'
    refine hall c' k hc hk' ?_
    simpa [compile, Compiled.injects, hce c' hc k hk'] using hi
  · rfl

end SvelteStyle.Pkg17Styling10
