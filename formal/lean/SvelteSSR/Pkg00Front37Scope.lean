/-
  Annex D.7 (SvelteSSR), work package 00-front-37: the scope class of `<style>` in whole components (sec-css-scoped-elements, css.scope.mark, css.scope.mark-stable, conformance.runtime.client,
  conformance.profile.hydration).

  * `nodesL`: the template that the style analysis of package 17-styling-06 sees (sec-css-analysis-template), from the source of a component of the joined language;
  * `scopeL`, `AppZ.scoped`: every element that the analysis marks gets the scope class as an item of `class`: a `class:` directive that is `true` and comes before the others;
  * `scope_items`, `scope_frame`, `scoped_app`: exactly the marked elements get it, and nothing else of the source changes; `scoped_class`, `scoped_other`: the `class` attribute of an element is then that of ToClassAttribute with the
    scope class, and its other attributes are the same.
  The result is a component of the same language, so that all theorems about `mount`, `render` and `hydrate` hold for it. The components that it uses have style sheets of their own.
-/
import SvelteStyle.Pkg17Styling06Analysis
import SvelteSSR.Pkg00Front27Lang

namespace SvelteSSR.Pkg00Front37

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front11 (Env Store Exp Val)
open SvelteSSR.Pkg00Front25 (Part)
open SvelteSSR.Pkg00Front27 (Yz AppZ)
open SvelteStyle (Attr)
open SvelteStyle.Pkg17Styling06 (Node Callee)

set_option autoImplicit false

/-! ## The template of the analysis -/

/-- The form of an expression that the analysis inspects (sec-possibleattributevalues). `undefined` is an identifier. -/
def formOf : Exp → SvelteStyle.GExpr
  | .lit (.str s) => .lit s
  | .lit (.num n) => .lit (toString n)
  | .lit (.bool b) => .lit (if b then "true" else "false")
  | .cond _ a b => .cond (formOf a) (formOf b)
  | _ => .other

/-- The value of an attribute: a String is text or a literal, with the same meaning. -/
def valueOf : Exp → SvelteStyle.AVal
  | .lit (.str s) => .text s
  | e => .chunks [.expr (formOf e) ""]

mutual
/-- An item of a class value. -/
def formC : CItem → SvelteStyle.GExpr
  | .val e => formOf e
  | .key k _ => .obj (some [k])
  | .arr xs => .arr (formCs xs)

/-- `formC` of each item. -/
def formCs : List CItem → List SvelteStyle.GExpr
  | [] => []
  | x :: xs => formC x :: formCs xs
end

/-- The attribute that a binding is for. -/
def bindName : Pkg00Front25.Bind → String
  | .value | .number => "value"
  | .checked => "checked"
  | .radio _ | .box => "group"
  | .open => "open"
  | .muted => "muted"

/-- A part of a start tag for the analysis (sec-attributemightmatch). -/
def attrOf : Part → List Attr
  | .attr (.attr n e) => [.attr n (valueOf e)]
  | .attr (.cls xs) => [.attr "class" (.chunks [.expr (.arr (formCs xs)) ""])]
  | .clsVar _ _ => [.attr "class" (.chunks [.expr .other ""])]
  | .attr (.spread _) | .spreadVar _ _ | .spreadOn _ _ _ _ => [.spread []]
  | .attr (.classDir n _) => [.classDir n true]
  | .attr (.styleDir n _ _) => [.styleDir n]
  | .conv c _ => [.attr c.name (.chunks [.expr .other ""])]
  | .prop p _ => [.attr p.name (.chunks [.expr .other ""])]
  | .bind b _ _ => [.bind (bindName b)]
  | _ => []

/-- What the analysis knows of a place: the number of props of the component, which are its first variables, and the numbers of the snippets in the scope. -/
structure Sn where
  props : Nat
  ids : List Nat
deriving Repr, Inhabited

/-- One more snippet. -/
def Sn.add (sn : Sn) (k : Nat) : Sn := { sn with ids := sn.ids ++ [k] }

/-- The attribute of a component does not say which snippets the component gets (the unresolved components of sec-css-analysis-template): a binding, or an expression that is neither a literal nor a prop. -/
def hides (sn : Sn) (p : Exp × Bool) : Bool := p.2 || match p.1 with
  | .lit (.list _) | .lit (.prom _) => true
  | .lit _ => false
  | .var i => decide (sn.props ≤ i)
  | _ => true

mutual
/-- The nodes of a template node for the analysis, and the next number. A const tag and a snippet block are siblings of what follows them. -/
def nodeZ (sn : Sn) : Yz → Nat → List Node × Nat
  | .text _, k | .title _, k => ([.text], k)
  | .html _, k => ([.wrap k .html [] []], k + 1)
  | .el tag ps kids, k =>
    let r := nodesL sn kids (k + 1)
    if tag = headTag then ([.head r.1], r.2) else if special tag.toList then (r.1, r.2) else ([.el k tag (ps.flatMap attrOf) r.1], r.2)
  | .dyn _ ps kids, k => let r := nodesL sn kids (k + 1); ([.dyn k (ps.flatMap attrOf) r.1], r.2)
  | .ifb _ a b, k => let r := nodesL sn a (k + 1); let q := nodesL sn b r.2; ([.cond k [some r.1, if b.isEmpty then none else some q.1]], q.2)
  | .each _ _ body, k => let r := nodesL sn body (k + 1); ([.each k r.1 none], r.2)
  | .key _ body, k => let r := nodesL sn body (k + 1); ([.cond k [some r.1]], r.2)
  | .const _ rest, k | .latch _ rest, k => nodesL sn rest k
  | .snippet _ body rest, k =>
    let r := nodesL sn body (k + 1); let q := nodesL (sn.add k) rest r.2
    (.snippet k (toString k) r.1 :: q.1, q.2)
  | .srec _ body rest, k =>
    let r := nodesL (sn.add k) body (k + 1); let q := nodesL (sn.add k) rest r.2
    (.snippet k (toString k) r.1 :: q.1, q.2)
  | .render i _, k => ([.wrap k .render [] [match sn.ids[i]? with | some s => .snip s | none => .unknown]], k + 1)
  | .pick _ _ _ _, k | .renderTwo _ _ _ _, k => ([.wrap k .render [] [.unknown]], k + 1)
  | .two _ a b rest, k =>
    let r := nodesL (sn.add k) a (k + 1); let p := nodesL (sn.add k) b (r.2 + 1); let q := nodesL (sn.add k) rest p.2
    (.snippet k (toString k) r.1 :: .snippet r.2 (toString r.2) p.1 :: q.1, q.2)
  | .comp ps _ _, k => ([.wrap k .comp [] (if ps.any (hides sn) then [.unknown] else [])], k + 1)
  | .await _ p a b _, k => let r := nodesL sn p (k + 1); let q := nodesL sn a r.2; let s := nodesL sn b q.2; ([.cond k [some r.1, some q.1, some s.1]], s.2)
  | .boundary kids _ _ f _ p, k =>
    let r := nodesL sn kids (k + 3); let q := nodesL sn f r.2; let s := nodesL sn p q.2
    ([.wrap k .boundary (.snippet (k + 1) "failed" q.1 :: .snippet (k + 2) "pending" s.1 :: r.1) []], s.2)

/-- `nodeZ` of each node. -/
def nodesL (sn : Sn) : List Yz → Nat → List Node × Nat
  | [], k => ([], k)
  | t :: ts, k => let r := nodeZ sn t k; let q := nodesL sn ts r.2; (r.1 ++ q.1, q.2)
end

/-! ## The scope class -/

/-- The scope class as an item of `class`. -/
def scopeItem (h : String) : Part := .attr (.classDir h (.lit (.bool true)))

/-- The parts of a start tag with the scope class, which comes before the other `class:` directives. -/
def scopeAt (h : String) : List Part → List Part
  | [] => [scopeItem h]
  | .attr (.classDir n e) :: ps => scopeItem h :: .attr (.classDir n e) :: ps
  | p :: ps => p :: scopeAt h ps

/-- The parts of the element number `k`. -/
def scopeP (h : String) (m : Nat → Bool) (k : Nat) (ps : List Part) : List Part := if m k then scopeAt h ps else ps

mutual
/-- The node with the scope class `h` at the elements that `m` marks, with the numbers of `nodeZ`. The content of another component is left as it is. -/
def scopeN (h : String) (m : Nat → Bool) (sn : Sn) : Yz → Nat → Yz
  | .el tag ps kids, k => .el tag (if tag = headTag || special tag.toList then ps else scopeP h m k ps) (scopeL h m sn kids (k + 1))
  | .dyn e ps kids, k => .dyn e (scopeP h m k ps) (scopeL h m sn kids (k + 1))
  | .ifb c a b, k => .ifb c (scopeL h m sn a (k + 1)) (scopeL h m sn b (nodesL sn a (k + 1)).2)
  | .each kd e body, k => .each kd e (scopeL h m sn body (k + 1))
  | .key e body, k => .key e (scopeL h m sn body (k + 1))
  | .const e rest, k => .const e (scopeL h m sn rest k)
  | .latch e rest, k => .latch e (scopeL h m sn rest k)
  | .snippet n body rest, k => .snippet n (scopeL h m sn body (k + 1)) (scopeL h m (sn.add k) rest (nodesL sn body (k + 1)).2)
  | .srec n body rest, k => .srec n (scopeL h m (sn.add k) body (k + 1)) (scopeL h m (sn.add k) rest (nodesL (sn.add k) body (k + 1)).2)
  | .two n a b rest, k =>
    let r := (nodesL (sn.add k) a (k + 1)).2; let p := (nodesL (sn.add k) b (r + 1)).2
    .two n (scopeL h m (sn.add k) a (k + 1)) (scopeL h m (sn.add k) b (r + 1)) (scopeL h m (sn.add k) rest p)
  | .await e p a b has, k =>
    let r := (nodesL sn p (k + 1)).2; let q := (nodesL sn a r).2
    .await e (scopeL h m sn p (k + 1)) (scopeL h m sn a r) (scopeL h m sn b q) has
  | .boundary kids er hf f hp p, k =>
    let r := (nodesL sn kids (k + 3)).2; let q := (nodesL sn f r).2
    .boundary (scopeL h m sn kids (k + 3)) er hf (scopeL h m sn f r) hp (scopeL h m sn p q)
  | t, _ => t

/-- `scopeN` of each node. -/
def scopeL (h : String) (m : Nat → Bool) (sn : Sn) : List Yz → Nat → List Yz
  | [], _ => []
  | t :: ts, k => scopeN h m sn t k :: scopeL h m sn ts (nodeZ sn t k).2
end

/-- **A component with the style sheet `sheet`, whose scope class is `h`** (css.scope.mark): the elements that PruneStyleSheet marks have it. -/
def _root_.SvelteSSR.Pkg00Front27.AppZ.scoped (h : String) (sheet : List SvelteStyle.Item) (p : AppZ) : AppZ :=
  let ms := (SvelteStyle.Pkg17Styling06.prune sheet (nodesL ⟨p.props.length, []⟩ p.body 1).1).els
  { p with body := scopeL h (fun k => ms.contains k) ⟨p.props.length, []⟩ p.body 1 }

/-! ## What it does -/

mutual
/-- The start tags of a node with their numbers, those of the elements that the analysis can mark. -/
def tagsN (sn : Sn) : Yz → Nat → List (Nat × List Part)
  | .el tag ps kids, k => (if tag = headTag || special tag.toList then [] else [(k, ps)]) ++ tagsL sn kids (k + 1)
  | .dyn _ ps kids, k => (k, ps) :: tagsL sn kids (k + 1)
  | .ifb _ a b, k => tagsL sn a (k + 1) ++ tagsL sn b (nodesL sn a (k + 1)).2
  | .each _ _ body, k | .key _ body, k => tagsL sn body (k + 1)
  | .const _ rest, k | .latch _ rest, k => tagsL sn rest k
  | .snippet _ body rest, k => tagsL sn body (k + 1) ++ tagsL (sn.add k) rest (nodesL sn body (k + 1)).2
  | .srec _ body rest, k => tagsL (sn.add k) body (k + 1) ++ tagsL (sn.add k) rest (nodesL (sn.add k) body (k + 1)).2
  | .two _ a b rest, k =>
    let r := (nodesL (sn.add k) a (k + 1)).2; let p := (nodesL (sn.add k) b (r + 1)).2
    tagsL (sn.add k) a (k + 1) ++ (tagsL (sn.add k) b (r + 1) ++ tagsL (sn.add k) rest p)
  | .await _ p a b _, k => let r := (nodesL sn p (k + 1)).2; let q := (nodesL sn a r).2; tagsL sn p (k + 1) ++ (tagsL sn a r ++ tagsL sn b q)
  | .boundary kids _ _ f _ p, k => let r := (nodesL sn kids (k + 3)).2; let q := (nodesL sn f r).2; tagsL sn kids (k + 3) ++ (tagsL sn f r ++ tagsL sn p q)
  | _, _ => []

/-- `tagsN` of each node. -/
def tagsL (sn : Sn) : List Yz → Nat → List (Nat × List Part)
  | [], _ => []
  | t :: ts, k => tagsN sn t k ++ tagsL sn ts (nodeZ sn t k).2
end

theorem scope_empty (h : String) (m : Nat → Bool) (sn : Sn) (ts : List Yz) (k : Nat) : (scopeL h m sn ts k).isEmpty = ts.isEmpty := by cases ts <;> rfl

mutual
/-- The numbers stay. -/
theorem scope_next (h : String) (m : Nat → Bool) : ∀ (t : Yz) (sn : Sn) (k : Nat), (nodeZ sn (scopeN h m sn t k) k).2 = (nodeZ sn t k).2
  | .el tag ps kids, sn, k => by simp only [scopeN, nodeZ]; split <;> (try split) <;> exact scope_nextL h m kids sn (k + 1)
  | .dyn _ _ kids, sn, k => scope_nextL h m kids sn (k + 1)
  | .ifb _ a b, sn, k => by simp only [scopeN, nodeZ, scope_nextL h m a, scope_nextL h m b]
  | .each _ _ body, sn, k => scope_nextL h m body sn (k + 1)
  | .key _ body, sn, k => scope_nextL h m body sn (k + 1)
  | .const _ rest, sn, k => scope_nextL h m rest sn k
  | .latch _ rest, sn, k => scope_nextL h m rest sn k
  | .snippet _ body rest, sn, k => by simp only [scopeN, nodeZ, scope_nextL h m body, scope_nextL h m rest]
  | .srec _ body rest, sn, k => by simp only [scopeN, nodeZ, scope_nextL h m body, scope_nextL h m rest]
  | .two _ a b rest, sn, k => by simp only [scopeN, nodeZ, scope_nextL h m a, scope_nextL h m b, scope_nextL h m rest]
  | .await _ p a b _, sn, k => by simp only [scopeN, nodeZ, scope_nextL h m p, scope_nextL h m a, scope_nextL h m b]
  | .boundary kids _ _ f _ p, sn, k => by simp only [scopeN, nodeZ, scope_nextL h m kids, scope_nextL h m f, scope_nextL h m p]
  | .text _, _, _ | .html _, _, _ | .title _, _, _ | .render _ _, _, _ | .pick _ _ _ _, _, _ | .renderTwo _ _ _ _, _, _ | .comp _ _ _, _, _ => rfl

theorem scope_nextL (h : String) (m : Nat → Bool) : ∀ (ts : List Yz) (sn : Sn) (k : Nat), (nodesL sn (scopeL h m sn ts k) k).2 = (nodesL sn ts k).2
  | [], _, _ => rfl
  | t :: ts, sn, k => by simp only [scopeL, nodesL, scope_next h m t, scope_nextL h m ts]
end

mutual
/-- **Exactly the marked elements get the scope class** (css.scope.mark, sec-css-scoped-elements), and no other start tag changes. -/
theorem scope_items (h : String) (m : Nat → Bool) : ∀ (t : Yz) (sn : Sn) (k : Nat), tagsN sn (scopeN h m sn t k) k = (tagsN sn t k).map fun x => (x.1, scopeP h m x.1 x.2)
  | .el tag ps kids, sn, k => by
    simp only [scopeN, tagsN, scope_itemsL h m kids]
    split <;> simp
  | .dyn _ ps kids, sn, k => by simp only [scopeN, tagsN, scope_itemsL h m kids, List.map_cons]
  | .ifb _ a b, sn, k => by simp only [scopeN, tagsN, scope_nextL, scope_itemsL h m a, scope_itemsL h m b, List.map_append]
  | .each _ _ body, sn, k => scope_itemsL h m body sn (k + 1)
  | .key _ body, sn, k => scope_itemsL h m body sn (k + 1)
  | .const _ rest, sn, k => scope_itemsL h m rest sn k
  | .latch _ rest, sn, k => scope_itemsL h m rest sn k
  | .snippet _ body rest, sn, k => by simp only [scopeN, tagsN, scope_nextL, scope_itemsL h m body, scope_itemsL h m rest, List.map_append]
  | .srec _ body rest, sn, k => by simp only [scopeN, tagsN, scope_nextL, scope_itemsL h m body, scope_itemsL h m rest, List.map_append]
  | .two _ a b rest, sn, k => by simp only [scopeN, tagsN, scope_nextL, scope_itemsL h m a, scope_itemsL h m b, scope_itemsL h m rest, List.map_append]
  | .await _ p a b _, sn, k => by simp only [scopeN, tagsN, scope_nextL, scope_itemsL h m p, scope_itemsL h m a, scope_itemsL h m b, List.map_append]
  | .boundary kids _ _ f _ p, sn, k => by simp only [scopeN, tagsN, scope_nextL, scope_itemsL h m kids, scope_itemsL h m f, scope_itemsL h m p, List.map_append]
  | .text _, _, _ | .html _, _, _ | .title _, _, _ | .render _ _, _, _ | .pick _ _ _ _, _, _ | .renderTwo _ _ _ _, _, _ | .comp _ _ _, _, _ => rfl

theorem scope_itemsL (h : String) (m : Nat → Bool) : ∀ (ts : List Yz) (sn : Sn) (k : Nat), tagsL sn (scopeL h m sn ts k) k = (tagsL sn ts k).map fun x => (x.1, scopeP h m x.1 x.2)
  | [], _, _ => rfl
  | t :: ts, sn, k => by simp only [scopeL, tagsL, scope_next, scope_items h m t, scope_itemsL h m ts, List.map_append]
end

mutual
/-- A node without the start tags that the analysis can mark: what `tagsN` does not have. -/
def frameN : Yz → Yz
  | .el tag ps kids => .el tag (if tag = headTag || special tag.toList then ps else []) (frameL kids)
  | .dyn e _ kids => .dyn e [] (frameL kids)
  | .ifb c a b => .ifb c (frameL a) (frameL b)
  | .each kd e body => .each kd e (frameL body)
  | .key e body => .key e (frameL body)
  | .const e rest => .const e (frameL rest)
  | .latch e rest => .latch e (frameL rest)
  | .snippet n body rest => .snippet n (frameL body) (frameL rest)
  | .srec n body rest => .srec n (frameL body) (frameL rest)
  | .two n a b rest => .two n (frameL a) (frameL b) (frameL rest)
  | .await e p a b has => .await e (frameL p) (frameL a) (frameL b) has
  | .boundary kids er hf f hp p => .boundary (frameL kids) er hf (frameL f) hp (frameL p)
  | t => t

/-- `frameN` of each node. -/
def frameL : List Yz → List Yz
  | [] => []
  | t :: ts => frameN t :: frameL ts
end

mutual
/-- **Nothing but the start tags of `tagsN` changes**: not the nodes, their order, the expressions, the special elements, or the components that this one uses. -/
theorem scope_frame (h : String) (m : Nat → Bool) : ∀ (t : Yz) (sn : Sn) (k : Nat), frameN (scopeN h m sn t k) = frameN t
  | .el tag ps kids, sn, k => by simp only [scopeN, frameN, scope_frameL h m kids]; split <;> rfl
  | .dyn _ _ kids, sn, k => by simp only [scopeN, frameN, scope_frameL h m kids]
  | .ifb _ a b, sn, k => by simp only [scopeN, frameN, scope_frameL h m a, scope_frameL h m b]
  | .each _ _ body, sn, k => by simp only [scopeN, frameN, scope_frameL h m body]
  | .key _ body, sn, k => by simp only [scopeN, frameN, scope_frameL h m body]
  | .const _ rest, sn, k => by simp only [scopeN, frameN, scope_frameL h m rest]
  | .latch _ rest, sn, k => by simp only [scopeN, frameN, scope_frameL h m rest]
  | .snippet _ body rest, sn, k => by simp only [scopeN, frameN, scope_frameL h m body, scope_frameL h m rest]
  | .srec _ body rest, sn, k => by simp only [scopeN, frameN, scope_frameL h m body, scope_frameL h m rest]
  | .two _ a b rest, sn, k => by simp only [scopeN, frameN, scope_frameL h m a, scope_frameL h m b, scope_frameL h m rest]
  | .await _ p a b _, sn, k => by simp only [scopeN, frameN, scope_frameL h m p, scope_frameL h m a, scope_frameL h m b]
  | .boundary kids _ _ f _ p, sn, k => by simp only [scopeN, frameN, scope_frameL h m kids, scope_frameL h m f, scope_frameL h m p]
  | .text _, _, _ | .html _, _, _ | .title _, _, _ | .render _ _, _, _ | .pick _ _ _ _, _, _ | .renderTwo _ _ _ _, _, _ | .comp _ _ _, _, _ => rfl

theorem scope_frameL (h : String) (m : Nat → Bool) : ∀ (ts : List Yz) (sn : Sn) (k : Nat), frameL (scopeL h m sn ts k) = frameL ts
  | [], _, _ => rfl
  | t :: ts, sn, k => by simp only [scopeL, frameL, scope_frame h m t, scope_frameL h m ts]
end

/-- **What a style sheet does to a component** (css.scope.mark): the elements that PruneStyleSheet marks get the scope class; the other start tags, the other nodes, the script and the props stay. -/
theorem scoped_app (h : String) (sheet : List SvelteStyle.Item) (p : AppZ) :
    let sn : Sn := ⟨p.props.length, []⟩
    let ms := (SvelteStyle.Pkg17Styling06.prune sheet (nodesL sn p.body 1).1).els
    tagsL sn (p.scoped h sheet).body 1 = (tagsL sn p.body 1).map (fun x => (x.1, if ms.contains x.1 then scopeAt h x.2 else x.2)) ∧
      frameL (p.scoped h sheet).body = frameL p.body ∧ (p.scoped h sheet).props = p.props ∧ (p.scoped h sheet).script = p.script ∧ (p.scoped h sheet).fuel = p.fuel :=
  ⟨scope_itemsL h _ p.body _ 1, scope_frameL h _ p.body _ 1, rfl, rfl, rfl⟩

theorem scopeAt_split (h : String) : ∀ ps : List Part, ∃ a b, ps = a ++ b ∧ scopeAt h ps = a ++ scopeItem h :: b ∧ classDirs (a.flatMap Part.attrs) = []
  | [] => ⟨[], [], rfl, rfl, rfl⟩
  | p :: ps => by
    obtain ⟨a, b, h1, h2, h3⟩ := scopeAt_split h ps
    unfold scopeAt
    split
    · cases ‹_ = []›
    · exact ⟨[], _, rfl, by simp_all, rfl⟩
    · rename_i q qs hq he; cases he
      refine ⟨p :: a, b, by simp [h1], by simp [h2], ?_⟩
      have : classDirs p.attrs = [] := by
        cases p with
        | attr x => cases x with
          | classDir n e => exact absurd rfl (hq n e)
          | _ => rfl
        | _ => rfl
      simp only [classDirs, List.flatMap_cons, List.filterMap_append] at this h3 ⊢
      rw [this, h3]; rfl

/-- **The `class` attribute of an element with the scope class** (css.scope.mark-stable, sec-toclassattribute), in any scope and state: ToClassAttribute of the merged value of `class`, the scope class `h` and the
    directives. -/
theorem scoped_class (env : Env) (S : Store) (sp : Bool) (h : String) (ps : List Part) :
    attrVal env S sp ((scopeAt h ps).flatMap Part.attrs) "class" =
      SvelteRender.Pkg14ElementDirectives03.toClass (some (Val.classText (baseVal env S (ps.flatMap Part.attrs) "class"))) (some h)
        ((classDirs (ps.flatMap Part.attrs)).map fun d => (d.1, (at' env S d.2).truthy)) := by
  obtain ⟨a, b, h1, h2, h3⟩ := scopeAt_split h ps
  have hb : baseVal env S ((scopeAt h ps).flatMap Part.attrs) "class" = baseVal env S (ps.flatMap Part.attrs) "class" := by
    rw [h2, h1]; simp [baseVal, AttrX.val, scopeItem, Part.attrs]
  have hc : classDirs ((scopeAt h ps).flatMap Part.attrs) = (h, .lit (.bool true)) :: classDirs (ps.flatMap Part.attrs) := by
    rw [h2, h1]
    simp only [classDirs, List.flatMap_append, List.filterMap_append, List.flatMap_cons] at h3 ⊢
    rw [h3]; rfl
  have ht : (at' env S (.lit (.bool true))).truthy = true := rfl
  unfold attrVal
  simp only [ite_true, hb, hc, List.map_cons, ht]
  rfl

/-- The scope class changes no other attribute. -/
theorem scoped_other (env : Env) (S : Store) (sp : Bool) (h : String) (ps : List Part) {n : String} (hn : n ≠ "class") :
    attrVal env S sp ((scopeAt h ps).flatMap Part.attrs) n = attrVal env S sp (ps.flatMap Part.attrs) n := by
  obtain ⟨a, b, h1, h2, -⟩ := scopeAt_split h ps
  have hb : baseVal env S ((scopeAt h ps).flatMap Part.attrs) n = baseVal env S (ps.flatMap Part.attrs) n := by
    rw [h2, h1]; simp [baseVal, AttrX.val, scopeItem, Part.attrs]
  have hc : styleDirs ((scopeAt h ps).flatMap Part.attrs) = styleDirs (ps.flatMap Part.attrs) := by
    rw [h2, h1]; simp [styleDirs, scopeItem, Part.attrs]
  unfold attrVal
  simp only [hn, ite_false, hb, hc]

end SvelteSSR.Pkg00Front37
