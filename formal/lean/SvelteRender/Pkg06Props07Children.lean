/-
  Annex D.6 (SvelteRender), package 06-props-07: the prop `children` in the object that the identifier form of a props declaration, or a rest property that does not
  exclude it, binds (props.identifier.contents, props.rest.contents; sec-snippets-children). The definitions of the content of a component element are `contentEntries`
  with the names `contentNames` of package 15-components-05.
-/
import SvelteRender.Pkg15Components05Layers
import SvelteReactivity.Pkg06Props07Contents

namespace SvelteRender.Pkg06Props07

open SvelteCore SvelteReactivity.StateExt SvelteReactivity.Pkg15Components04 SvelteReactivity.Pkg06Props07
open SvelteRender.Pkg15Components05 (contentEntries contentNames content_wins snippet_wins snippetNames mem_blocksOf Counts HasAttr passesContent_iff)

variable {P : Type} [DecidableEq P]

/-- The name of a layer of one property is one of the keys that the layers list. -/
theorem keysOf_prop {E : Env P} {eq : Nat → SV P → SV P → Bool} {s : String} {d : PDef P} {L : List (SvelteReactivity.Pkg15Components04.Entry P)} {kss : List (List PKey)}
    {σ σ' : Nat → SV P} {h h' : H P} (hk : KeysOf E eq L kss σ h σ' h') (hm : .prop (keyOf s) d ∈ L) : keyOf s ∈ kss.flatten := by
  induction hk with
  | nil => cases hm
  | @cons l ls ks kss _ _ _ _ _ _ hl _ ih =>
    rw [List.flatten_cons, List.mem_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨rfl, _⟩ := SvelteReactivity.Pkg15Components04.To.pure_iff.mp hl
      exact .inl (by simp [keyOf_isStr])
    · exact .inr (ih hm)

/-- **The object includes `children` when the parent passed content** (props.identifier.contents, sec-snippets-children). Let a direct child of the component element count as content, and let the element have no attribute
  `children`. Then the object that the identifier form binds, and that of a rest property whose pattern does not name `children`, gives the snippet of the content for `children` at every read, has the key, and lists it among its own
  keys, whatever spread attributes and bindings the start tag has. -/
theorem children_exposed (E : Env P) (I : Host P) {eq : Nat → SV P → SV P → Bool} {val : String → XJ P} {items : List AttrItem} {children : List Node} {pw : Bool} {σ σ' : Nat → SV P} {h h' : H P}
    {L : List (SvelteReactivity.Pkg15Components04.Entry P)} (hc : ∃ nd ∈ children, Counts pw nd) (ha : ¬ HasAttr "children" items)
    (hr : SvelteReactivity.Pkg15Components04.To eq (createProps I items (contentEntries val (contentNames pw items children))) σ h L σ' h')
    (reserved : List String) (hres : ∀ n ∈ reserved, SvelteStatic.Pkg06Props03.reserved n = true) (t : Target) (ht : "children" ∉ excludedPropNames t) (dev : Bool) :
    (restOf (objOf E L) reserved t dev).get (keyOf "children") = M.pure (val "children") ∧
    (∀ σ1 h1 b σ2 h2, SvelteReactivity.Pkg15Components04.To eq ((restOf (objOf E L) reserved t dev).has (keyOf "children")) σ1 h1 b σ2 h2 → b = true) ∧
    ∀ σ1 h1 ks σ2 h2, SvelteReactivity.Pkg15Components04.To eq (restOf (objOf E L) reserved t dev).keys σ1 h1 ks σ2 h2 → keyOf "children" ∈ ks := by
  have hv : Visible reserved t (keyOf "children") := by
    refine visible_iff.mpr fun hm => ?_
    obtain ⟨n, hn, he⟩ := List.mem_map.mp hm
    have hn' := keyOf_injective he
    subst hn'
    rcases List.mem_append.mp hn with hn | hn
    · exact ht hn
    · exact absurd (hres _ hn) (by decide)
  have hx := rest_exposes (objOf E L) reserved t dev hv
  have hin : .prop (keyOf "children") ⟨M.pure (val "children"), none⟩ ∈ L := by
    obtain ⟨L0, rfl, _⟩ := created_layers I items _ L hr
    refine List.mem_append_right _ (List.mem_map.mpr ⟨"children", ?_, rfl⟩)
    unfold contentNames
    rw [(passesContent_iff _ _ _).mpr ⟨hc, ha⟩]
    simp
  refine ⟨hx.1.trans (content_wins E I hc ha hr), fun σ1 h1 b σ2 h2 hb => ?_, fun σ1 h1 ks σ2 h2 hk => ?_⟩
  · rw [hx.2.1] at hb
    exact propsHas_prop E _ hin hb
  · obtain ⟨all, hk', rfl⟩ := (rest_keys_iff _ reserved t dev ks).mp hk
    obtain ⟨kss, h3, h4⟩ := (keys_iff E eq L σ1 h1 all σ2 h2).mp hk'
    refine List.mem_filter.mpr ⟨?_, by simpa using hv⟩
    rw [h4.unique (addNew_firstOcc _), addNew_mem]
    simpa using keysOf_prop h3 hin

/-- **The object includes the snippet blocks of the content** (props.identifier.contents, sec-componentsnippetprops): `children` too, when the parent passes the content as a snippet block `children`. For every snippet block that is a direct child of the
  component element, and whose name is neither in the pattern nor starts with `$$`, the object gives the snippet of that name at every read, has the key, and lists it, whatever spread attributes, attributes and bindings the start tag has. (With
  white space that counts as content next to a snippet block `children`, `val "children"` is the snippet of the white space, snippet.props.children-override.) -/
theorem snippet_exposed (E : Env P) (I : Host P) {eq : Nat → SV P → SV P → Bool} {val : String → XJ P} {items : List AttrItem} {children : List Node} {pw : Bool} {σ σ' : Nat → SV P} {h h' : H P}
    {L : List (SvelteReactivity.Pkg15Components04.Entry P)} {b : SnippetBlock} (hb : .snippetBlock b ∈ children)
    (hr : SvelteReactivity.Pkg15Components04.To eq (createProps I items (contentEntries val (contentNames pw items children))) σ h L σ' h')
    (reserved : List String) (t : Target) (hv : Visible reserved t (keyOf b.name.name)) (dev : Bool) :
    (restOf (objOf E L) reserved t dev).get (keyOf b.name.name) = M.pure (val b.name.name) ∧
    (∀ σ1 h1 c σ2 h2, SvelteReactivity.Pkg15Components04.To eq ((restOf (objOf E L) reserved t dev).has (keyOf b.name.name)) σ1 h1 c σ2 h2 → c = true) ∧
    ∀ σ1 h1 ks σ2 h2, SvelteReactivity.Pkg15Components04.To eq (restOf (objOf E L) reserved t dev).keys σ1 h1 ks σ2 h2 → keyOf b.name.name ∈ ks := by
  have hx := rest_exposes (objOf E L) reserved t dev hv
  have hs : b.name.name ∈ snippetNames children := List.mem_map.mpr ⟨b, mem_blocksOf.mpr hb, rfl⟩
  have hin : .prop (keyOf b.name.name) ⟨M.pure (val b.name.name), none⟩ ∈ L := by
    obtain ⟨L0, rfl, _⟩ := created_layers I items _ L hr
    refine List.mem_append_right _ (List.mem_map.mpr ⟨b.name.name, ?_, rfl⟩)
    unfold contentNames
    split
    · by_cases hn : b.name.name = "children" <;> simp [hn, hs]
    · exact hs
  refine ⟨hx.1.trans (snippet_wins E I hb hr), fun σ1 h1 c σ2 h2 hc => ?_, fun σ1 h1 ks σ2 h2 hk => ?_⟩
  · rw [hx.2.1] at hc
    exact propsHas_prop E _ hin hc
  · obtain ⟨all, hk', rfl⟩ := (rest_keys_iff _ reserved t dev ks).mp hk
    obtain ⟨kss, h3, h4⟩ := (keys_iff E eq L σ1 h1 all σ2 h2).mp hk'
    refine List.mem_filter.mpr ⟨?_, by simpa using hv⟩
    rw [h4.unique (addNew_firstOcc _), addNew_mem]
    simpa using keysOf_prop h3 hin

/-- The hypotheses of `children_exposed` hold together for `<C {...o}>text</C>`, whatever the value of `o` is, and for `{ a, ...rest }`. -/
example (I : Host P) (val : String → XJ P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) :
    let items : List AttrItem := [.spread ⟨.expression, ⟨0, 1⟩, "o"⟩ ⟨0, 0⟩]
    let children : List Node := [.text ⟨"text", "text", ⟨0, 4⟩⟩]
    I.once ⟨.expression, ⟨0, 1⟩, "o"⟩ = false → (∃ nd ∈ children, Counts false nd) ∧ ¬ HasAttr "children" items ∧
    (∃ L, SvelteReactivity.Pkg15Components04.To eq (createProps I items (contentEntries val (contentNames false items children))) σ h L σ h) ∧ "children" ∉ excludedPropNames (.pattern [.name "a"]) := by
  intro items children e
  obtain ⟨h1, h2⟩ := (passesContent_iff false items children).mp (by decide +kernel)
  have hc := create_nothing I items (contentEntries val (contentNames false items children)) (by simp [items, onceOps, e]) h
  exact ⟨h1, h2, ⟨_, by rw [hc]; rfl, by rw [hc]; rfl⟩, by decide⟩

/-- The hypotheses of `snippet_exposed` hold together for a snippet block `children` and `{ a, ...rest }`. -/
example (I : Host P) (val : String → XJ P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (b : SnippetBlock) (hb : b.name.name = "children") :
    .snippetBlock b ∈ [Node.snippetBlock b] ∧ (∃ L, SvelteReactivity.Pkg15Components04.To eq (createProps I [] (contentEntries val (contentNames false [] [.snippetBlock b]))) σ h L σ h) ∧
    Visible ["$$slots"] (.pattern [.name "a"]) (keyOf b.name.name) :=
  ⟨List.mem_singleton.mpr rfl, ⟨_, ⟨rfl, rfl⟩⟩, by rw [hb]; exact (visible_name _ _ _).mpr (by decide)⟩

end SvelteRender.Pkg06Props07
