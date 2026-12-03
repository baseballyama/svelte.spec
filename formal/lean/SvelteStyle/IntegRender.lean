/-
  Annex D.8 (SvelteStyle): possible renders of a template with what the earlier models left out
  (sec-css-analysis-template, sec-annex-d-style-simplifications):

  - the markup that a component renders around its children: its own elements, which are not
    element instances of the component (they have no source and do not bear its scope), before,
    after and around the place where it renders its children (`Around`), or instead of them;
  - `{@html ...}` tags, which render elements that are not element instances
    (css.analysis.html-tag), at their place in the fragment;
  - elements with a `slot` attribute in the children of a component, which the component passes
    to one of its slots (legacy.slot-attr.early.placement, step 2.a.i of
    sec-possibleelementsiblings): they are rendered nowhere, or inside an element of the
    component's own markup; an element with a `slot` attribute anywhere else is rendered in place
    like any other element.

  Components render their children at most once. The element instances of such a render still
  satisfy what AncestorElements relies on (`GoodI`, weaker than `Good` of `PruneProofs.lean`,
  which requires every element of the document below its root to be an element instance):
  every element of the document that bears the scope is an element instance, and the sources of
  the element instances among the ancestors of an element instance are the element ancestors of
  its source (`goodI_of_rendersI`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegAnalysis

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## Elements that are not element instances -/

/-- A tree of elements none of which is an element instance of the component, and none of which
    bears its scope: the markup of another component or the content of an `{@html ...}` tag
    (sec-css-analysis-template, css.analysis.child-component, css.analysis.html-tag). -/
inductive Foreign : Tree TRef → Prop where
  | mk {i : Info TRef} {kids : List (Tree TRef)} : i.src = none → i.bears = false →
      (∀ k ∈ kids, Foreign k) → Foreign (.mk i kids)

/-- The trees `G` that a component renders with the trees `ts` of its children at one place:
    `ts` itself, `G` with elements of the component's own markup before and after it, or `G`
    inside an element of the component's own markup (sec-css-analysis-template: the markup a
    component renders around its children). -/
inductive Around : List (Tree TRef) → List (Tree TRef) → Prop where
  | here {ts : List (Tree TRef)} : Around ts ts
  | pad {ts G P Q : List (Tree TRef)} : (∀ t ∈ P, Foreign t) → (∀ t ∈ Q, Foreign t) →
      Around ts G → Around ts (P ++ G ++ Q)
  | wrap {ts G : List (Tree TRef)} (w : Info TRef) : w.src = none → w.bears = false →
      Around ts G → Around ts [.mk w G]

/-! ## Possible renders -/

/-- The possible renders of a template in which every component renders its children at most
    once, with the markup of components, `{@html ...}` tags and `slot` attributes
    (sec-css-analysis-template, sec-possibleelementsiblings step 2.a.i,
    legacy.slot-attr.early.placement):

    - a regular element without a `slot` attribute, or with one outside the children of a
      component, renders one element instance in place, as in `Rend`;
    - an element with a `slot` attribute in the children of a component renders nothing in place:
      nothing at all, or one element instance inside an element `w` of the component's own markup
      (with any markup of the component around it inside `w`);
    - a component renders only its own markup, or its children once with its own markup around
      them (`Around`);
    - an `{@html ...}` tag renders any elements that are not element instances;
    - `svelte:element`, blocks, text and fragments as in `RendA` (`ExtZeroSiblings.lean`). -/
inductive RendI (O : AttrOracle) : RTarget → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      slotSkip c as = false → AttrsOK O as d → RendI O (.frag (.el id tag as k) 0 c 0 k) ts →
      RendI O (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | slotNone {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node} :
      slotSkip c as = true → RendI O (.node c (.el id tag as k)) []
  | slotIn {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts G : List (Tree TRef)} (b : Bool) (w : Info TRef) :
      slotSkip c as = true → w.src = none → w.bears = false → AttrsOK O as d →
      RendI O (.frag (.el id tag as k) 0 c 0 k) ts →
      Around [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts] G →
      RendI O (.node c (.el id tag as k)) [.mk w G]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      RendI O (.node c (.dyn id rt as k)) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → RendI O (.frag (.dyn id rt as k) 0 c 0 k) ts →
      RendI O (.node c (.dyn id rt as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → RendI O (.node c (.cond fs pk)) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → RendI O (.frag (.cond fs pk) i c 0 f) ts →
      RendI O (.node c (.cond fs pk)) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      RendI O (.node c (.each b none pk)) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      RendI O (.frag (.each b (some a) pk) 1 c 0 a) ts → RendI O (.node c (.each b (some a) pk)) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      RendI O (.iter c (.each b a pk) b) ts → RendI O (.node c (.each b a pk)) ts
  | compOwn {c : List TFrame} {k : List Node} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendI O (.node c (.comp k)) G
  | comp {c : List TFrame} {k : List Node} {ts G : List (Tree TRef)} :
      RendI O (.frag (.comp k) 0 c 0 k) ts → Around ts G → RendI O (.node c (.comp k)) G
  | html {c : List TFrame} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendI O (.node c .html) G
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      RendI O (.frag n 0 c 0 b) ts → RendI O (.iter c n b) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendI O (.frag n 0 c 0 b) ts → RendI O (.iter c n b) ts' → RendI O (.iter c n b) (ts ++ ts')
  | text {c : List TFrame} : RendI O (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : RendI O (.frag o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      RendI O (.node (⟨o, fi, j⟩ :: c) m) ts1 → RendI O (.frag o fi c (j + 1) ms) ts2 →
      RendI O (.frag o fi c j (m :: ms)) (ts1 ++ ts2)

/-- The possible renders of a template with the markup of components, `{@html ...}` tags and
    `slot` attributes (sec-css-analysis-template). -/
def RendersI (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) : Prop :=
  RendI O (.frag (.root t) 0 [] 0 t) F

/-- Every render of `RendA` in which no element with a `slot` attribute is a child of a
    component is a render of `RendI` (with no markup around the children of components). -/
theorem rendI_of_rendA {O : AttrOracle} {tgt : RTarget} {ts : List (Tree TRef)}
    (h : ZeroFix.RendA O tgt ts) : (∀ x ∈ elemsOf tgt, slotSkip x.ctx x.node.attrs = false) →
    RendI O tgt ts := by
  induction h with
  | @el c id tag as k d ts b hA _ ih =>
    intro hs
    exact .el b (hs ⟨.el id tag as k, c⟩ (by simp [elemsOf, nodeElems])) hA
      (ih fun x hx => hs x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
  | dynNone => intro _; exact .dynNone
  | @dyn c id rt as k d ts tag b hA _ ih =>
    intro hs
    exact .dyn tag b hA (ih fun x hx => hs x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
  | condNone h => intro _; exact .condNone h
  | @cond c fs pk i f ts hi _ ih =>
    intro hs
    exact .cond hi (ih fun x hx => hs x (by
      simp only [elemsOf, nodeElems]
      exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOf] using hx)))
  | eachNone => intro _; exact .eachNone
  | eachAlt _ ih =>
    intro hs
    exact .eachAlt (ih fun x hx => hs x (by
      simp only [elemsOf, nodeElems, optElems, List.mem_append]; exact Or.inr hx))
  | eachIter _ ih =>
    intro hs
    exact .eachIter (ih fun x hx => hs x (by
      simp only [elemsOf, nodeElems, List.mem_append]; exact Or.inl hx))
  | compNone => intro _; exact .compOwn (by simp)
  | comp _ ih =>
    intro hs
    exact .comp (ih fun x hx => hs x (by simpa [elemsOf, nodeElems] using hx)) .here
  | iterOne _ ih => intro hs; exact .iterOne (ih hs)
  | iterMore _ _ ih1 ih2 => intro hs; exact .iterMore (ih1 hs) (ih2 hs)
  | text => intro _; exact .text
  | nil => intro _; exact .nil
  | cons _ _ ih1 ih2 =>
    intro hs
    exact .cons
      (ih1 fun x hx => hs x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx))
      (ih2 fun x hx => hs x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx))

/-! ## Element instances and their ancestors -/

/-- The sources of the element instances among the elements of the levels `ctx`, nearest first
    (sec-ancestorelements). -/
def ancOf : List (Frame TRef) → List TRef
  | [] => []
  | f :: rest => match f.i.src with
    | some e => e :: ancOf rest
    | none => ancOf rest

/-- What the analysis relies on at a position of a document (sec-css-analysis-template,
    sec-ancestorelements): an element that bears the scope is an element instance; an element
    instance satisfies `Loc`; and the element ancestors of its source are the sources of the
    element instances among its ancestors, nearest first. -/
def GoodI (O : AttrOracle) (S : List TRef) (t : Tree TRef) (ctx : List (Frame TRef)) : Prop :=
  (t.info.bears = true → t.info.src.isSome = true) ∧ Loc O S t.info ∧
  ∀ e, t.info.src = some e → ancestorElements e.ctx false = ancOf ctx

/-- A tree whose elements satisfy `GoodI` when the sources of the element instances among the
    ancestors of its root are `anc` (sec-ancestorelements). -/
inductive TA (O : AttrOracle) (S : List TRef) : List TRef → Tree TRef → Prop where
  | mk {anc : List TRef} {i : Info TRef} {kids : List (Tree TRef)} :
      (i.bears = true → i.src.isSome = true) → Loc O S i →
      (∀ e, i.src = some e → ancestorElements e.ctx false = anc) →
      (∀ k ∈ kids, TA O S (match i.src with | some e => e :: anc | none => anc) k) →
      TA O S anc (.mk i kids)

theorem ta_treePos (O : AttrOracle) (S : List TRef) {anc : List TRef} {t : Tree TRef}
    (h : TA O S anc t) : ∀ ctx, ancOf ctx = anc → ∀ q ∈ treePos ctx t, GoodI O S q.t q.ctx := by
  induction h with
  | @mk anc i kids hb hl ha _ ih =>
    intro ctx hctx q hq
    rw [treePos, List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq
      exact ⟨hb, hl, fun e he => by rw [ha e he, hctx]⟩
    · have key : ∀ (ks before : List (Tree TRef)), before.reverse ++ ks = kids →
          q ∈ kidsPos i ctx before ks → GoodI O S q.t q.ctx := by
        intro ks
        induction ks with
        | nil => intro _ _ h; simp [kidsPos] at h
        | cons k ks ihk =>
          intro before hb' hq
          rw [kidsPos, List.mem_append] at hq
          have hk : k ∈ kids := by rw [← hb']; simp
          rcases hq with hq | hq
          · refine ih k hk _ ?_ q hq
            simp only [ancOf]
            rw [hctx]
          · exact ihk (k :: before) (by simp [← hb']) hq
      exact key kids [] (by simp) hq

theorem foreign_ta (O : AttrOracle) (S : List TRef) {t : Tree TRef} (h : Foreign t) :
    ∀ anc, TA O S anc t := by
  induction h with
  | @mk i kids hs hb _ ih =>
    intro anc
    refine TA.mk (fun h => by simp [hb] at h) (fun e he => by simp [hs] at he)
      (fun e he => by simp [hs] at he) (fun k hk => ?_)
    simp only [hs]
    exact ih k hk anc

theorem around_ta (O : AttrOracle) (S : List TRef) {ts G : List (Tree TRef)} (h : Around ts G)
    (anc : List TRef) (hts : ∀ t ∈ ts, TA O S anc t) : ∀ t ∈ G, TA O S anc t := by
  induction h with
  | here => exact hts
  | @pad G P Q hP hQ _ ih =>
    intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact foreign_ta O S (hP t ht) anc
    · exact ih t ht
    · exact foreign_ta O S (hQ t ht) anc
  | @wrap G w hs hb _ ih =>
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    refine TA.mk (fun h => by simp [hb] at h) (fun e he => by simp [hs] at he)
      (fun e he => by simp [hs] at he) (fun k hk => ?_)
    simp only [hs]
    exact ih k hk

/-- The element instance of an element `.el id tag as k` with the context `c`. -/
theorem inst_ta (O : AttrOracle) (S : List TRef) {c : List TFrame} {id : Nat} {tag : String}
    {as : List Attr} {k : List Node} {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool)
    (hmem : (⟨.el id tag as k, c⟩ : TRef) ∈ S) (hA : AttrsOK O as d)
    (hk : ∀ t ∈ ts, TA O S (ancestorElements (⟨.el id tag as k, 0, 0⟩ :: c) false) t) :
    TA O S (ancestorElements c false)
      (.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts) := by
  refine TA.mk (fun _ => rfl) ?_ (fun e he => by simp only [Option.some.injEq] at he; subst he; rfl)
    (fun t ht => ?_)
  · intro e he
    simp only [Option.some.injEq] at he
    subst he
    exact ⟨hmem, hA, Or.inl ⟨id, as, k, rfl⟩⟩
  · have := hk t ht
    simpa [ancestorElements, Node.isElement] using this

/-- **The element instances of a render and their ancestors** (sec-ancestorelements): every tree
    of a render of a target satisfies `TA` with the element ancestors of the target. -/
theorem rendI_ta (O : AttrOracle) (S : List TRef) {tgt : RTarget} {ts : List (Tree TRef)}
    (h : RendI O tgt ts) : (∀ x ∈ elemsOf tgt, x ∈ S) → ∀ t ∈ ts, TA O S (baseOf tgt false) t := by
  induction h with
  | @el c id tag as k d ts b _ hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact inst_ta O S b (hS _ (by simp [elemsOf, nodeElems])) hA
      (ih fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
  | slotNone => intro _ t ht; simp at ht
  | @slotIn c id tag as k d ts G b w _ hws hwb hA _ hG ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hi := inst_ta O S b (hS _ (by simp [elemsOf, nodeElems])) hA
      (ih fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hG' := around_ta O S hG _ (by simpa using hi)
    refine TA.mk (fun h => by simp [hwb] at h) (fun e he => by simp [hws] at he)
      (fun e he => by simp [hws] at he) (fun k hk => ?_)
    simp only [hws]
    exact hG' k hk
  | dynNone => intro _ t ht; simp at ht
  | @dyn c id rt as k d ts tag b hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hmem : (⟨.dyn id rt as k, c⟩ : TRef) ∈ S := hS _ (by simp [elemsOf, nodeElems])
    have hk := ih fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inr hx)
    refine TA.mk (fun _ => rfl) ?_ (fun e he => by simp only [Option.some.injEq] at he; subst he; rfl)
      (fun t ht => ?_)
    · intro e he
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨hmem, hA, Or.inr rfl⟩
    · have := hk t ht
      simpa [baseOf, ancestorElements, Node.isElement] using this
  | condNone => intro _ t ht; simp at ht
  | @cond c fs pk i f ts hi _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
        simp only [elemsOf, nodeElems]
        exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOf] using hx))) t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | eachNone => intro _ t ht; simp at ht
  | @eachAlt c b a pk ts _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
      simp [elemsOf, nodeElems, optElems] at hx ⊢; exact Or.inr hx)) t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | @eachIter c b a pk ts _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by simp [elemsOf, nodeElems] at hx ⊢; exact Or.inl hx)) t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | compOwn hG => intro _ t ht; exact foreign_ta O S (hG t ht) _
  | @comp c k ts G _ hG ih =>
    intro hS
    have hts := ih (fun x hx => hS x (by simpa [elemsOf, nodeElems] using hx))
    refine around_ta O S hG _ (fun t ht => ?_)
    have := hts t ht
    simpa [baseOf, ancestorElements, Node.isElement] using this
  | html hG => intro _ t ht; exact foreign_ta O S (hG t ht) _
  | iterOne _ ih => intro hS t ht; exact ih hS t ht
  | iterMore _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 hS t ht
    · exact ih2 hS t ht
  | text => intro _ t ht; simp at ht
  | nil => intro _ t ht; simp at ht
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 (fun x hx => hS x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inl hx)) t ht
    · have := ih2 (fun x hx => hS x (by simp only [elemsOf, fragElems, List.mem_append]; exact Or.inr hx)) t ht
      simp only [baseOf] at this ⊢
      rwa [ancestorElements_frame o fi (j + 1) fi j c false] at this

/-- **The document of a render satisfies `GoodI` at every position**
    (sec-css-analysis-template, sec-ancestorelements). -/
theorem goodI_of_rendersI (O : AttrOracle) (t : List Node) (F : List (Tree TRef))
    (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    ∀ p ∈ treePos [] (.mk top F), GoodI O (elements t) p.t p.ctx := by
  have hS : ∀ x ∈ elemsOf (.frag (.root t) 0 [] 0 t), x ∈ elements t := fun x hx => by
    simpa [elemsOf, elements, nodeElems] using hx
  have hR := rendI_ta O (elements t) hF hS
  have hta : TA O (elements t) [] (.mk top F) := by
    refine TA.mk (fun h => by simp [htopb] at h) (fun e he => by simp [htop] at he)
      (fun e he => by simp [htop] at he) (fun k hk => ?_)
    simp only [htop]
    have := hR k hk
    simpa [baseOf, ancestorElements, Node.isElement] using this
  exact ta_treePos O _ hta [] rfl

end SvelteStyle.Integ
