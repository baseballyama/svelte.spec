/-
  Annex D.6, package 15-components-05 (sec-annex-d-render-pkg-15-components-05): the props of the snippet
  blocks and of the content among the other props of a component element, with spread attributes and
  bindings.

  The lowering of the render model rejects spread attributes and directives of a component element, so
  the theorems of `Pkg15Components05Props` say nothing about them. The props object that such an
  element gives is `createProps` of package 15-components-04 (sec-createcomponentprops), whose
  argument `content` stands for the definitions of steps 4 and 5. Here this argument is
  `contentEntries`, with the names `contentNames`, which are the names that the lowering gives
  (`lowered_names`):

  * `content_wins`: content that counts is the prop `children`, whatever spread attributes and
    bindings the start tag has (component.props.children, component.props.children-preserve-whitespace);
  * `snippet_wins`: the same for a direct snippet block (component.props.snippets);
  * `children_only_from`: without content that counts and without a snippet block `children`, a read
    of `children` gives what a spread attribute gives, or undefined; without a spread attribute that
    has the key it is undefined and not a key (component.props.children-absent).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg15Components05Props
import SvelteReactivity.Pkg15Components04Element

namespace SvelteRender.Pkg15Components05

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.Lower
open SvelteReactivity.StateExt
open SvelteReactivity.Pkg15Components04 (Host createProps propsGet propsKeys keyOf keyOf_injective getR_skip
  propsGet_last created_layers MadeAll Made bindEntry binds_other NoBind get_iff Lacks prop_none)

/-- The names of the props that steps 4 and 5 of CreateComponentProps add (sec-createcomponentprops):
    the direct snippet blocks, and `children` for content that is passed, in place of a snippet block
    of this name. -/
def contentNames (preserve : Bool) (items : List AttrItem) (children : List Node) : List String :=
  if passesContent preserve items children then
    (snippetNames children).filter (· != "children") ++ ["children"]
  else snippetNames children

/-- The snippet props of the lowering have these names, in this order (component.props.snippets,
    component.props.children). -/
theorem lowered_names {comps : List String} {rc : Js → Option (String × List Js × Bool)}
    {T : List (Nat × SnipDef)} {e : Element} {f : FCtx} {group snips : List (String × Nat)}
    {props : List (String × AVal)} (h : CompProps comps rc T e f group props snips) :
    snips.map (·.1) = contentNames f.preserve e.attributes e.children := by
  unfold contentNames
  cases hp : passesContent f.preserve e.attributes e.children with
  | false => rw [h.noContent hp, h.names]; rfl
  | true =>
    obtain ⟨i, d, hs, _⟩ := h.content hp
    rw [hs, ← h.names, List.map_append, List.filter_map]
    rfl

section
variable {P : Type} [DecidableEq P]

/-- The definitions of steps 4 and 5: `val` gives the snippet of each name (sec-createcomponentprops). -/
def contentEntries (val : String → XJ P) (names : List String) : List (SvelteReactivity.Pkg15Components04.Entry P) :=
  names.map fun n => .prop (keyOf n) ⟨M.pure (val n), none⟩

variable (E : Env P) (I : Host P) {eq : Nat → SV P → SV P → Bool} {val : String → XJ P}
  {items : List AttrItem} {children : List Node} {pw : Bool}
  {σ σ' : Nat → SV P} {h h' : H P} {L : List (SvelteReactivity.Pkg15Components04.Entry P)}

/-- A definition of the content is the last layer of its name: reading the key gives it, without
    consulting the attributes, spread attributes and bindings of the start tag. -/
theorem content_last {names : List String} {n : String} (hn : n ∈ names)
    (hc : SvelteReactivity.Pkg15Components04.To eq (createProps I items (contentEntries val names)) σ h L σ' h') :
    propsGet E L (keyOf n) = M.pure (val n) := by
  obtain ⟨L0, rfl, _⟩ := created_layers I items _ L hc
  have key : ∀ (names : List String), n ∈ names → ∃ a b, names = a ++ n :: b ∧ n ∉ b := by
    intro names
    induction names with
    | nil => intro h; cases h
    | cons m names ih =>
      intro h
      by_cases hr : n ∈ names
      · obtain ⟨a, b, rfl, hb⟩ := ih hr
        exact ⟨m :: a, b, rfl, hb⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨[], names, rfl, hr⟩
        · exact absurd h hr
  obtain ⟨a, b, rfl, hb⟩ := key names hn
  simp only [contentEntries, List.map_append, List.map_cons]
  rw [← List.append_assoc]
  refine propsGet_last E _ _ _ _ fun l hl => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact ⟨_, _, rfl, fun h => hb (keyOf_injective h ▸ hm)⟩

/-- **component.props.children with spread attributes and bindings.** When a direct child of the element
    counts as content and there is no attribute `children`, reading the prop `children` gives the
    snippet of the content, whatever else the start tag has: a spread attribute whose object has the
    property `children` does not replace it, nor does a snippet block of this name
    (component.props.children-preserve-whitespace). -/
theorem content_wins (hc : ∃ nd ∈ children, Counts pw nd) (ha : ¬ HasAttr "children" items)
    (hr : SvelteReactivity.Pkg15Components04.To eq
      (createProps I items (contentEntries val (contentNames pw items children))) σ h L σ' h') :
    propsGet E L (keyOf "children") = M.pure (val "children") := by
  refine content_last E I ?_ hr
  unfold contentNames
  rw [(passesContent_iff _ _ _).mpr ⟨hc, ha⟩]
  simp

/-- **component.props.snippets with spread attributes and bindings.** Reading the prop of the name of a
    direct snippet block gives the snippet, whatever spread attributes the start tag has. -/
theorem snippet_wins {b : SnippetBlock} (hb : .snippetBlock b ∈ children)
    (hr : SvelteReactivity.Pkg15Components04.To eq
      (createProps I items (contentEntries val (contentNames pw items children))) σ h L σ' h') :
    propsGet E L (keyOf b.name.name) = M.pure (val b.name.name) := by
  refine content_last E I ?_ hr
  have hs : b.name.name ∈ snippetNames children := by
    rw [snippetNames, List.mem_map]
    exact ⟨b, mem_blocksOf.mpr hb, rfl⟩
  unfold contentNames
  split
  · by_cases hn : b.name.name = "children" <;> simp [hn, hs]
  · exact hs

omit [DecidableEq P] in
/-- The layers of the start tag that can have the key of a name that no attribute has are spread
    layers. -/
theorem made_other {n : String} (hn : ¬ HasAttr n items) (hm : MadeAll I eq items L) :
    ∀ l ∈ L, (∃ k d, l = .prop k d ∧ k ≠ keyOf n) ∨ ∃ e sp o, .spread e sp ∈ items ∧ l = .spread o ∧
      SvelteReactivity.Pkg15Components04.Computes eq (I.once e) (I.ev e) o := by
  induction hm with
  | nil => intro l hl; cases hl
  | @cons i is l0 L0 h1 _ ih =>
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · cases h1 with
      | custom a hc => cases hl
      | «attribute» a o hc ho =>
        obtain rfl := List.mem_singleton.mp hl
        exact .inl ⟨_, _, rfl, fun h => hn ⟨a, List.mem_cons_self, keyOf_injective h⟩⟩
      | spread e sp o ho =>
        obtain rfl := List.mem_singleton.mp hl
        exact .inr ⟨e, sp, o, List.mem_cons_self, rfl, ho⟩
      | attach e sp o ho =>
        obtain rfl := List.mem_singleton.mp hl
        exact .inl ⟨_, _, rfl, (SvelteReactivity.Pkg15Components04.keyOf_ne_sym _ _).symm⟩
      | directive d => cases hl
    · rcases ih (fun ⟨a, ha, h⟩ => hn ⟨a, List.mem_cons_of_mem _ ha, h⟩) l hl with h | ⟨e, sp, o, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨e, sp, o, List.mem_cons_of_mem _ h1, h2⟩

/-- **component.props.children-absent with spread attributes.** When no direct child of the element counts
    as content, no snippet block is named `children`, and no attribute or binding is, a read of the
    prop `children` that gives `v` found it in the object of a spread attribute, or `v` is undefined
    and no layer has the key. -/
theorem children_only_from (hc : ∀ nd ∈ children, ¬ Counts pw nd)
    (hb : ∀ b, .snippetBlock b ∈ children → b.name.name ≠ "children")
    (ha : ¬ HasAttr "children" items) (hd : ∀ i ∈ items, NoBind "children" i)
    (hr : SvelteReactivity.Pkg15Components04.To eq
      (createProps I items (contentEntries val (contentNames pw items children))) σ h L σ' h')
    {σ1 σ2 : Nat → SV P} {h1 h2 : H P} {v : XJ P}
    (hg : SvelteReactivity.Pkg15Components04.To eq (propsGet E L (keyOf "children")) σ1 h1 v σ2 h2) :
    (∃ e sp o σ3 h3, .spread e sp ∈ items ∧
      SvelteReactivity.Pkg15Components04.Computes eq (I.once e) (I.ev e) o ∧
      SvelteReactivity.Pkg15Components04.To eq
        (SvelteReactivity.Pkg15Components04.lookup E (.spread o) (keyOf "children")) σ3 h3 (some v) σ2 h2) ∨
    (v = .undef ∧ Lacks E eq (keyOf "children") L.reverse σ1 h1 σ2 h2) := by
  rcases (get_iff E eq L _ σ1 h1 v σ2 h2).mp hg with ⟨A, l, B, σ3, h3, rfl, _, hl⟩ | h
  · refine .inl ?_
    obtain ⟨L0, hL, hm⟩ := created_layers I items _ _ hr
    have hin : l ∈ L0 ++ items.filterMap (bindEntry I) ++ contentEntries val (contentNames pw items children) := by
      rw [← hL]; simp
    have hprop : ∀ {k d}, l = .prop k d → k ≠ keyOf "children" → False := by
      rintro k d rfl hk
      rw [prop_none E hk d] at hl
      exact nomatch (SvelteReactivity.Pkg15Components04.To.pure_iff.mp hl).1
    rcases List.mem_append.mp hin with hin | hin
    · rcases List.mem_append.mp hin with hin | hin
      · rcases made_other I ha hm l hin with ⟨k, d, he, hk⟩ | ⟨e, sp, o, h1, rfl, h2⟩
        · exact (hprop he hk).elim
        · exact ⟨e, sp, o, σ3, h3, h1, h2, hl⟩
      · obtain ⟨k, d, he, hk⟩ := binds_other I "children" items hd l hin
        exact (hprop he hk).elim
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hin
      refine (hprop rfl fun h => ?_).elim
      have h := keyOf_injective h
      subst h
      have hp : passesContent pw items children = false := by
        rw [← Bool.not_eq_true, passesContent_iff]
        exact fun ⟨⟨nd, h1, h2⟩, _⟩ => hc nd h1 h2
      unfold contentNames at hm
      rw [hp] at hm
      simp only [Bool.false_eq_true, ↓reduceIte, snippetNames, List.mem_map] at hm
      obtain ⟨b, h1, h2⟩ := hm
      exact hb b (mem_blocksOf.mp h1) h2
  · exact .inr h

/-- component.props.children-absent for an element without spread attributes: the prop is undefined. -/
theorem children_undefined (hc : ∀ nd ∈ children, ¬ Counts pw nd)
    (hb : ∀ b, .snippetBlock b ∈ children → b.name.name ≠ "children")
    (ha : ¬ HasAttr "children" items) (hd : ∀ i ∈ items, NoBind "children" i)
    (hs : ∀ e sp, .spread e sp ∉ items)
    (hr : SvelteReactivity.Pkg15Components04.To eq
      (createProps I items (contentEntries val (contentNames pw items children))) σ h L σ' h')
    {σ1 σ2 : Nat → SV P} {h1 h2 : H P} {v : XJ P}
    (hg : SvelteReactivity.Pkg15Components04.To eq (propsGet E L (keyOf "children")) σ1 h1 v σ2 h2) :
    v = .undef := by
  rcases children_only_from E I hc hb ha hd hr hg with ⟨e, sp, _, _, _, h, _⟩ | ⟨h, _⟩
  · exact absurd h (hs e sp)
  · exact h

end

end SvelteRender.Pkg15Components05
