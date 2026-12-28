/-
  Annex D.7 (SvelteSSR), work package 00-front-23: what the compiler does with a component before the machine runs it
  (conformance.runtime.client, conformance.profile.hydration).

  * `AppX.hoist` moves `<svelte:head>`, `<svelte:window>`, `<svelte:document>` and `<svelte:body>` before the other nodes of
    their component (sec-svelte-head-order);
  * `AppX.place` gives every element and every `{@html}` tag its namespace: InferFragmentNamespace, ElementNamespace and
    ChildNamespace (sec-namespaces, with the definitions of `SvelteRender/BindEventsExtMarkup.lean`) and
    SvelteElementNamespace (sec-svelteelementnamespace).

  `hoist_perm` and `place_plain` say that they change nothing else.
-/
import SvelteSSR.Pkg00Front19Writes
import SvelteRender.UnifyLower

namespace SvelteSSR.Pkg00Front23

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19
open SvelteRender.BindEventsExt (Markup.Cls Markup.Leaf Markup.NNode Markup.svgNames Markup.mathNames Markup.inferNs
  Markup.childNs Markup.elementNs)

set_option autoImplicit false

/-! ## Hoisting -/

/-- The node is a special element of the top level of a component. -/
def isSpecial : Sx → Bool
  | .el tag .. => special tag.name.toList
  | _ => false

/-- The special elements, then the others, both in their order. -/
def sorted (ts : List Sx) : List Sx := ts.filter isSpecial ++ ts.filter (fun t => !isSpecial t)

mutual
/-- A snippet or const tag contains the fragment that it is declared in. -/
def frontN : Sx → Sx
  | .snippet n body rest => .snippet n body (front rest)
  | .srec n body rest => .srec n body (front rest)
  | .const e rest => .const e (front rest)
  | t => t

/-- The fragment of a component with the special elements first, in their order (svelte-head.hoisted). -/
def front : List Sx → List Sx
  | [] => []
  | [t] => [frontN t]
  | t :: u :: ts => sorted (t :: u :: ts)
end

mutual
/-- `front` in every component of a node. -/
def hoistN : Sx → Sx
  | .el tag as click hooks kids => .el tag as click hooks (hoistL kids)
  | .dyn ns e as click hooks kids => .dyn ns e as click hooks (hoistL kids)
  | .ifb c a b => .ifb c (hoistL a) (hoistL b)
  | .each keyed e body => .each keyed e (hoistL body)
  | .key e body => .key e (hoistL body)
  | .const e rest => .const e (hoistL rest)
  | .snippet n body rest => .snippet n (hoistL body) (hoistL rest)
  | .srec n body rest => .srec n (hoistL body) (hoistL rest)
  | .boundary kids => .boundary (hoistL kids)
  | .comp props script body => .comp props script (front (hoistL body))
  | t => t

/-- `hoistN` of a fragment. -/
def hoistL : List Sx → List Sx
  | [] => []
  | t :: ts => hoistN t :: hoistL ts
end

/-- The component with the special elements of every component first. -/
def hoist (p : AppX) : AppX := { p with body := front (hoistL p.body) }

mutual
/-- `innerOf` of a fragment with one node. -/
def innerN : Sx → List Sx
  | .snippet _ _ rest | .srec _ _ rest | .const _ rest => innerOf rest
  | t => [t]

/-- The nodes of the fragment, without the snippets and const tags around them. -/
def innerOf : List Sx → List Sx
  | [] => []
  | [t] => innerN t
  | t :: u :: ts => t :: u :: ts
end

/-- `ys` has the nodes of `xs`: the special elements first, in the order of `xs`, then the others in the order of `xs`. -/
def Hoisted (ys xs : List Sx) : Prop := ys.Perm xs ∧ ys.filter isSpecial = xs.filter isSpecial ∧
  ys.filter (fun t => !isSpecial t) = xs.filter (fun t => !isSpecial t) ∧
  ∃ a b, ys = a ++ b ∧ (∀ t ∈ a, isSpecial t = true) ∧ ∀ t ∈ b, isSpecial t = false

theorem sorted_ok (ts : List Sx) : Hoisted (sorted ts) ts := by
  refine ⟨List.filter_append_perm _ _, ?_, ?_, _, _, rfl, fun t h => (List.mem_filter.mp h).2, fun t h => ?_⟩
  · simp [sorted, List.filter_append, List.filter_filter]
  · simp [sorted, List.filter_append, List.filter_filter]
  · simpa using (List.mem_filter.mp h).2

theorem hoisted_one (t : Sx) : Hoisted [t] [t] := by
  refine ⟨.refl _, rfl, rfl, ?_⟩
  cases h : isSpecial t with
  | true => exact ⟨[t], [], rfl, by simp [h], by simp⟩
  | false => exact ⟨[], [t], rfl, by simp, by simp [h]⟩

mutual
theorem hoist_permN : ∀ t : Sx, Hoisted (innerN (frontN t)) (innerN t)
  | .snippet _ _ rest | .srec _ _ rest | .const _ rest => by simp only [frontN, innerN]; exact hoist_perm rest
  | .text _ | .html .. | .el .. | .dyn .. | .ifb .. | .each .. | .key .. | .render .. | .boundary _ | .comp .. => by
    simp only [frontN, innerN]; exact hoisted_one _

/-- Hoisting only changes the order of the nodes of a component, puts all special elements before the others, and keeps the order
    of the special elements and that of the others (svelte-head.hoisted). -/
theorem hoist_perm : ∀ ts : List Sx, Hoisted (innerOf (front ts)) (innerOf ts)
  | [] => ⟨.refl _, rfl, rfl, [], [], rfl, by simp, by simp⟩
  | [t] => by simp only [front, innerOf]; exact hoist_permN t
  | t :: u :: ts => by
    have h := sorted_ok (t :: u :: ts)
    have hl := h.1.length_eq
    simp only [front]
    match hs : sorted (t :: u :: ts), hl with
    | x :: y :: xs, _ => simp only [innerOf]; rw [← hs]; exact h
end

/-! ## Namespaces -/

/-- The place of a node: the namespace of its fragment, the nearest enclosing regular element in the component, whether that one is
    an SVG element by ancestry, whether there is one in the sense of sec-content-restrictions, and the static namespace of a
    `svelte:element` here. -/
structure Spot where
  inh : Ns := .html
  enc : Option String := none
  anc : Option Bool := none
  cr : Bool := false
  dn : Ns := .html

/-- The static text of a text run. -/
def staticText : Exp → List Char
  | .lit (.str s) => s.toList
  | .cat a b => staticText a ++ staticText b
  | _ => []

/-- A regular element with an SVG element name other than `svg` (sec-issvgelement step 2). -/
def svgKid : Sx → Bool
  | .el tag .. => Markup.svgNames.contains tag.name && tag.name != "svg"
  | _ => false

/-- The classification of a regular element (sec-namespace-classification). -/
def clsAt (c : Spot) (name : String) (kids : List Sx) : Markup.Cls :=
  if Unify.svgByAnc c.anc name || (name == "a" && !c.cr && kids.any svgKid) then .svg
  else if Markup.mathNames.contains name then .mathml else .html

mutual
/-- The leaves of a node for step 2.b of InferFragmentNamespace. -/
def leavesX (c : Spot) : Sx → List Markup.Leaf
  | .text e => [.text (staticText e)]
  | .el tag _ _ _ kids => if special tag.name.toList then [.other] else [.elem (clsAt c tag.name kids)]
  | .dyn .. => [.elem (Unify.clsOfNs .html)]
  | .ifb _ a b => leavesXL c a ++ leavesXL c b
  | .each _ _ kids | .key _ kids | .const _ kids | .snippet _ _ kids | .srec _ _ kids => leavesXL c kids
  | _ => [.other]

/-- `leavesX` of a fragment. -/
def leavesXL (c : Spot) : List Sx → List Markup.Leaf
  | [] => []
  | t :: ts => leavesX c t ++ leavesXL c ts
end

/-- A node as InferFragmentNamespace sees it. -/
def nnode (c : Spot) : Sx → Markup.NNode
  | .text e => .text (staticText e)
  | .el tag _ _ _ kids => if special tag.name.toList then .other else .elem tag.name (clsAt c tag.name kids)
  | .html .. | .render .. | .boundary _ | .comp .. => .other
  | t => .block (leavesX c t)

/-- The namespace of a fragment (sec-inferfragmentnamespace). `root`: its parent is a component or a snippet block. -/
def fragAt (c : Spot) (root : Bool) (ts : List Sx) : Ns :=
  Unify.ofM (Markup.inferNs (Unify.toM c.inh) (if root then .rootLike else .block) ((innerOf ts).map (nnode c)))

/-- The namespace of a regular element (sec-elementnamespace). -/
def nsAt (c : Spot) (name : String) : Ns :=
  Unify.ofM (Markup.elementNs name (Unify.toM c.inh) c.enc.isSome (c.enc == some "annotation-xml"))

/-- The place of the content of a regular element (sec-childnamespace). -/
def Spot.inside (c : Spot) (name : String) (kids : List Sx) : Spot :=
  { inh := Unify.ofM (Markup.childNs name (clsAt c name kids)), enc := some name, anc := some (Unify.svgByAnc c.anc name), cr := true,
    dn := if name = "foreignObject" then .html else nsAt c name }

mutual
/-- A node with its namespaces. -/
def placeN (c : Spot) : Sx → Sx
  | .html _ e => .html c.inh e
  | .el tag as click hooks kids =>
    if special tag.name.toList then .el tag as click hooks (placeL { c with inh := fragAt { c with inh := .html } true kids } kids)
    else .el ⟨nsAt c tag.name, tag.name⟩ as click hooks (placeL (c.inside tag.name kids) kids)
  | .dyn _ e as click hooks kids => .dyn c.dn e as click hooks (placeL { c with inh := c.dn, cr := false } kids)
  | .ifb e a b => .ifb e (placeL { c with inh := fragAt c false a } a) (placeL { c with inh := fragAt c false b } b)
  | .each keyed e body => .each keyed e (placeL { c with inh := fragAt c false body } body)
  | .key e body => .key e (placeL { c with inh := fragAt c false body } body)
  | .const e rest => .const e (placeL c rest)
  | .snippet n body rest => .snippet n (placeL { c with inh := fragAt { c with cr := false } true body, cr := false, dn := .html } body) (placeL c rest)
  | .srec n body rest => .srec n (placeL { c with inh := fragAt { c with cr := false } true body, cr := false, dn := .html } body) (placeL c rest)
  | .boundary kids => .boundary (placeL { c with inh := fragAt c false kids } kids)
  | .comp props script body => .comp props script (placeL { inh := fragAt {} true body } body)
  | t => t

/-- `placeN` of a fragment. -/
def placeL (c : Spot) : List Sx → List Sx
  | [] => []
  | t :: ts => placeN c t :: placeL c ts
end

/-- The component with the namespaces of its elements. -/
def place (p : AppX) : AppX := { p with body := placeL { inh := fragAt {} true p.body } p.body }

mutual
/-- A node without its namespaces. -/
def plainN : Sx → Sx
  | .html _ e => .html .html e
  | .el tag as click hooks kids => .el tag.name as click hooks (plainL kids)
  | .dyn _ e as click hooks kids => .dyn .html e as click hooks (plainL kids)
  | .ifb e a b => .ifb e (plainL a) (plainL b)
  | .each keyed e body => .each keyed e (plainL body)
  | .key e body => .key e (plainL body)
  | .const e rest => .const e (plainL rest)
  | .snippet n body rest => .snippet n (plainL body) (plainL rest)
  | .srec n body rest => .srec n (plainL body) (plainL rest)
  | .boundary kids => .boundary (plainL kids)
  | .comp props script body => .comp props script (plainL body)
  | t => t

/-- `plainN` of a fragment. -/
def plainL : List Sx → List Sx
  | [] => []
  | t :: ts => plainN t :: plainL ts
end

mutual
/-- `place` changes nothing but the namespaces. -/
theorem place_plainN : ∀ (t : Sx) (c : Spot), plainN (placeN c t) = plainN t
  | .text _, _ | .html .., _ | .render .., _ => by simp only [placeN, plainN]
  | .el tag as click hooks kids, c => by
    simp only [placeN]; split <;> simp only [plainN, place_plain kids]
  | .dyn _ _ _ _ _ kids, c => by simp only [placeN, plainN, place_plain kids]
  | .ifb _ a b, c => by simp only [placeN, plainN, place_plain a, place_plain b]
  | .each _ _ kids, c | .key _ kids, c | .const _ kids, c | .boundary kids, c | .comp _ _ kids, c => by
    simp only [placeN, plainN, place_plain kids]
  | .snippet _ body rest, c | .srec _ body rest, c => by simp only [placeN, plainN, place_plain body, place_plain rest]

theorem place_plain : ∀ (ts : List Sx) (c : Spot), plainL (placeL c ts) = plainL ts
  | [], _ => by simp only [placeL]
  | t :: ts, c => by simp only [placeL, plainL, place_plainN t, place_plain ts]
end

/-- The component as the machine gets it. -/
def page (p : AppX) : AppX := place (hoist p)

/-! ## Where the order of creation matters -/

mutual
/-- The special elements of a node (those that only listen to events, if they have a handler), each with whether a block or a snippet is around it; those of the items of an each block and
    of a snippet twice, because there can be several. -/
def specials (blk : Bool) : Sx → List (String × Bool)
  | .el tag _ click _ kids =>
    (if tag.name = headTag || (special tag.name.toList && !click.isEmpty) then [(tag.name, blk)] else []) ++ specialsL blk kids
  | .dyn _ _ _ _ _ kids | .key _ kids => specialsL true kids
  | .ifb _ a b => specialsL true a ++ specialsL true b
  | .each _ _ kids => specialsL true kids ++ specialsL true kids
  | .snippet _ body rest | .srec _ body rest => specialsL true body ++ specialsL true body ++ specialsL blk rest
  | .const _ kids | .boundary kids | .comp _ _ kids => specialsL blk kids
  | _ => []

/-- `specials` of a fragment. -/
def specialsL (blk : Bool) : List Sx → List (String × Bool)
  | [] => []
  | t :: ts => specials blk t ++ specialsL blk ts
end

/-- The special elements of each kind are created in document order: none is in a block, or there is only one. The machine shows
    the contents of `document.head` and calls the handlers of the window in document order, not in the order of creation. -/
def inOrder (p : AppX) : Bool :=
  let xs := specialsL false p.body
  (headTag :: globalTags).all fun n =>
    let ys := xs.filter (·.1 == n)
    ys.length ≤ 1 || ys.all (!·.2)

end SvelteSSR.Pkg00Front23
