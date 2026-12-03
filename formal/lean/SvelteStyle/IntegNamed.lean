/-
  Annex D.8 (SvelteStyle): possible renders in which a component places the content of its named
  slots anywhere in its own markup (legacy.slot.named, legacy.slot.attribute,
  legacy.slot-attr.early.placement, sec-css-analysis-template). `RendI` renders an element with a
  `slot` attribute in the children of a component nowhere, or inside an element of the
  component's markup at the source position of the element; `RendN` adds the renders in which the
  component renders, in its own markup and in any order, its default slot content (the children
  without the elements with a `slot` attribute) at most once and the element of each named slot
  content at most once: at the top level of the component, next to the default slot content, or
  inside elements of its markup (`Lay`).

  `RendN` contains `RendI` (`rendN_of_rendI`). It is not a render relation on which the
  specified search is sound: `IntegExamples.slotTop_counter` and
  `IntegExamples.slotAdjacent_counter` are renders of `RendN` for which `SibHypDoc` fails, and
  which are therefore not renders of `RendI`. It is the model in which those counterexamples are
  possible renders.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegRender

namespace SvelteStyle.Integ

open SvelteStyle

/-- The trees `G` that a component renders from the pieces `us`, each used once in the order of
    `us`: elements of the component's own markup (`Foreign`, css.analysis.child-component), the
    pieces themselves (the content of a slot, legacy.slot.default, legacy.slot.named), and
    elements of the component's markup with such trees inside (sec-css-analysis-template). -/
inductive Lay : List (List (Tree TRef)) → List (Tree TRef) → Prop where
  | nil : Lay [] []
  | foreign {us : List (List (Tree TRef))} {t : Tree TRef} {G : List (Tree TRef)} :
      Foreign t → Lay us G → Lay us (t :: G)
  | piece {us : List (List (Tree TRef))} {p G : List (Tree TRef)} :
      Lay us G → Lay (p :: us) (p ++ G)
  | wrap {us1 us2 : List (List (Tree TRef))} {w : Info TRef} {G1 G2 : List (Tree TRef)} :
      w.src = none → w.bears = false → Lay us1 G1 → Lay us2 G2 → Lay (us1 ++ us2) (.mk w G1 :: G2)

mutual

/-- The possible renders of a template in which a component places the content of its slots
    anywhere in its own markup (legacy.slot.named, legacy.slot.attribute,
    sec-css-analysis-template): the constructors of `RendI`, and `compNamed`, in which a
    component renders, in any order and anywhere in its markup (`Lay`), a selection of its
    default slot content `D` (the render of its children, in which the elements with a `slot`
    attribute render nothing in place) and of its named slot contents (`NamedN`), each at most
    once. -/
inductive RendN (O : AttrOracle) : RTarget → List (Tree TRef) → Prop where
  | el {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (b : Bool) :
      slotSkip c as = false → AttrsOK O as d → RendN O (.frag (.el id tag as k) 0 c 0 k) ts →
      RendN O (.node c (.el id tag as k))
        [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts]
  | slotNone {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node} :
      slotSkip c as = true → RendN O (.node c (.el id tag as k)) []
  | slotIn {c : List TFrame} {id : Nat} {tag : String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts G : List (Tree TRef)} (b : Bool) (w : Info TRef) :
      slotSkip c as = true → w.src = none → w.bears = false → AttrsOK O as d →
      RendN O (.frag (.el id tag as k) 0 c 0 k) ts →
      Around [.mk { tag, attrs := d, src := some ⟨.el id tag as k, c⟩, bears := b } ts] G →
      RendN O (.node c (.el id tag as k)) [.mk w G]
  | dynNone {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node} :
      RendN O (.node c (.dyn id rt as k)) []
  | dyn {c : List TFrame} {id : Nat} {rt : Option String} {as : List Attr} {k : List Node}
      {d : List (String × String)} {ts : List (Tree TRef)} (tag : String) (b : Bool) :
      AttrsOK O as d → RendN O (.frag (.dyn id rt as k) 0 c 0 k) ts →
      RendN O (.node c (.dyn id rt as k))
        [.mk { tag, attrs := d, src := some ⟨.dyn id rt as k, c⟩, bears := b } ts]
  | condNone {c : List TFrame} {fs : List (Option (List Node))} {pk : Nat} :
      none ∈ fs → RendN O (.node c (.cond fs pk)) []
  | cond {c : List TFrame} {fs : List (Option (List Node))} {pk i : Nat} {f : List Node}
      {ts : List (Tree TRef)} :
      fs[i]? = some (some f) → RendN O (.frag (.cond fs pk) i c 0 f) ts →
      RendN O (.node c (.cond fs pk)) ts
  | eachNone {c : List TFrame} {b : List Node} {pk : Nat} :
      RendN O (.node c (.each b none pk)) []
  | eachAlt {c : List TFrame} {b a : List Node} {pk : Nat} {ts : List (Tree TRef)} :
      RendN O (.frag (.each b (some a) pk) 1 c 0 a) ts → RendN O (.node c (.each b (some a) pk)) ts
  | eachIter {c : List TFrame} {b : List Node} {a : Option (List Node)} {pk : Nat}
      {ts : List (Tree TRef)} :
      RendN O (.iter c (.each b a pk) b) ts → RendN O (.node c (.each b a pk)) ts
  | compOwn {c : List TFrame} {k : List Node} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendN O (.node c (.comp k)) G
  | comp {c : List TFrame} {k : List Node} {ts G : List (Tree TRef)} :
      RendN O (.frag (.comp k) 0 c 0 k) ts → Around ts G → RendN O (.node c (.comp k)) G
  | compNamed {c : List TFrame} {k : List Node} {D G : List (Tree TRef)}
      {named sel us : List (List (Tree TRef))} :
      RendN O (.frag (.comp k) 0 c 0 k) D → NamedN O (.comp k) c 0 k named →
      sel.Sublist (D :: named) → us.Perm sel → Lay us G → RendN O (.node c (.comp k)) G
  | html {c : List TFrame} {G : List (Tree TRef)} :
      (∀ t ∈ G, Foreign t) → RendN O (.node c .html) G
  | iterOne {c : List TFrame} {n : Node} {b : List Node} {ts : List (Tree TRef)} :
      RendN O (.frag n 0 c 0 b) ts → RendN O (.iter c n b) ts
  | iterMore {c : List TFrame} {n : Node} {b : List Node} {ts ts' : List (Tree TRef)} :
      RendN O (.frag n 0 c 0 b) ts → RendN O (.iter c n b) ts' → RendN O (.iter c n b) (ts ++ ts')
  | text {c : List TFrame} : RendN O (.node c .text) []
  | nil {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} : RendN O (.frag o fi c j []) []
  | cons {o : Node} {fi : Nat} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ts1 ts2 : List (Tree TRef)} :
      RendN O (.node (⟨o, fi, j⟩ :: c) m) ts1 → RendN O (.frag o fi c (j + 1) ms) ts2 →
      RendN O (.frag o fi c j (m :: ms)) (ts1 ++ ts2)

/-- The named slot contents of the children `ms` of the component `o` from index `j`
    (legacy.slot.attribute, legacy.slot.named): for each element with a `slot` attribute, at most
    one piece, its element instance. -/
inductive NamedN (O : AttrOracle) : Node → List TFrame → Nat → List Node → List (List (Tree TRef)) → Prop where
  | nil {o : Node} {c : List TFrame} {j : Nat} : NamedN O o c j [] []
  | skip {o : Node} {c : List TFrame} {j : Nat} {m : Node} {ms : List Node}
      {ps : List (List (Tree TRef))} :
      NamedN O o c (j + 1) ms ps → NamedN O o c j (m :: ms) ps
  | inst {o : Node} {c : List TFrame} {j : Nat} {id : Nat} {tag : String} {as : List Attr}
      {kk : List Node} {ms : List Node} {d : List (String × String)} {ts : List (Tree TRef)}
      {ps : List (List (Tree TRef))} (b : Bool) :
      hasSlotAttr as = true → AttrsOK O as d →
      RendN O (.frag (.el id tag as kk) 0 (⟨o, 0, j⟩ :: c) 0 kk) ts →
      NamedN O o c (j + 1) ms ps →
      NamedN O o c j (.el id tag as kk :: ms)
        ([.mk { tag, attrs := d, src := some ⟨.el id tag as kk, ⟨o, 0, j⟩ :: c⟩, bears := b } ts] :: ps)

end

/-- The possible renders of a template in which components place the content of their named
    slots anywhere in their markup (legacy.slot.named, sec-css-analysis-template). -/
def RendersN (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) : Prop :=
  RendN O (.frag (.root t) 0 [] 0 t) F

/-- **Every render of `RendI` is a render of `RendN`** (sec-css-analysis-template). -/
theorem rendN_of_rendI {O : AttrOracle} {tgt : RTarget} {ts : List (Tree TRef)} (h : RendI O tgt ts) :
    RendN O tgt ts := by
  induction h with
  | el b hs hA _ ih => exact .el b hs hA ih
  | slotNone hs => exact .slotNone hs
  | slotIn b w hs hws hwb hA _ hG ih => exact .slotIn b w hs hws hwb hA ih hG
  | dynNone => exact .dynNone
  | dyn tag b hA _ ih => exact .dyn tag b hA ih
  | condNone h => exact .condNone h
  | cond hi _ ih => exact .cond hi ih
  | eachNone => exact .eachNone
  | eachAlt _ ih => exact .eachAlt ih
  | eachIter _ ih => exact .eachIter ih
  | compOwn hG => exact .compOwn hG
  | comp _ hG ih => exact .comp ih hG
  | html hG => exact .html hG
  | iterOne _ ih => exact .iterOne ih
  | iterMore _ _ ih1 ih2 => exact .iterMore ih1 ih2
  | text => exact .text
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- **Every render of `RendI` is a render of `RendN`**, for templates (sec-css-analysis-template). -/
theorem rendersN_of_rendersI {O : AttrOracle} {t : List Node} {F : List (Tree TRef)}
    (h : RendersI O t F) : RendersN O t F :=
  rendN_of_rendI h

end SvelteStyle.Integ
