/-
  Annex D.7 (SvelteSSR), work package 13-transitions-02: server rendering ignores transition and
  animate directives (transition.server).

  * `dropNodes` removes every `transition:`, `in:`, `out:` and `animate:` directive from the
    regular elements and `<svelte:element>` elements of a template, at any depth.
  * `lowerComponent_drop`: the program that the server runs for a template (`Lower.lowerComponent`,
    the first step of the command `ssr`) is the program for the template without these directives.
    So neither the function references nor the parameters expressions are in the program: there is
    nothing of them that an evaluation could reach, whatever the evaluation does.
  * `server_ignores`: the HTML of the body and of the head, or the exception, are those of the
    components without the directives; `server_any` says it for two inputs that differ only in
    their directives: other names, parameters, modifiers, or none at all.

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Exe

namespace SvelteSSR.Pkg13Transitions02

open SvelteCore SvelteRender SvelteRender.Lower

/-! ## The template without the directives -/

/-- Whether an item of a start tag is a transition directive or an animate directive. -/
def isMotion : AttrItem → Bool
  | .directive d => match d.kind with
    | .transition | .in_ | .out | .animate => true
    | _ => false
  | _ => false

/-- The items of a start tag without the transition and animate directives; those of an element
    that may not have them (transition.component) are kept. -/
def dropItems (form : ElementForm) (items : List AttrItem) : List AttrItem :=
  match form with
  | .regular | .special .element => items.filter (fun i => !isMotion i)
  | _ => items

mutual

/-- The nodes of a fragment without transition and animate directives. -/
def dropNodes : List Node → List Node
  | [] => []
  | n :: ns => dropNode n :: dropNodes ns

/-- A node without transition and animate directives, at any depth. -/
def dropNode : Node → Node
  | .element e => .element (dropElement e)
  | .ifBlock b => .ifBlock (dropIf b)
  | .eachBlock b => .eachBlock (dropEach b)
  | .awaitBlock b => .awaitBlock (dropAwait b)
  | .keyBlock b => .keyBlock (dropKey b)
  | .snippetBlock b => .snippetBlock (dropSnippet b)
  | n => n

/-- An element without transition and animate directives, on it and in its content. -/
def dropElement : Element → Element
  | ⟨form, name, nsp, attrs, children, ending, sp⟩ =>
    ⟨form, name, nsp, dropItems form attrs, dropNodes children, ending, sp⟩

/-- An if block. -/
def dropIf : IfBlock → IfBlock
  | ⟨branches, alternate, sp⟩ => ⟨dropBranches branches, dropOpt alternate, sp⟩

/-- The branches of an if block. -/
def dropBranches : List IfBranch → List IfBranch
  | [] => []
  | b :: bs => dropBranch b :: dropBranches bs

/-- A branch of an if block. -/
def dropBranch : IfBranch → IfBranch
  | ⟨test, body, sp⟩ => ⟨test, dropNodes body, sp⟩

/-- An optional fragment. -/
def dropOpt : Option (List Node) → Option (List Node)
  | none => none
  | some ns => some (dropNodes ns)

/-- An each block. -/
def dropEach : EachBlock → EachBlock
  | ⟨expr, ctx, idx, key, body, fallback, sp⟩ =>
    ⟨expr, ctx, idx, key, dropNodes body, dropOpt fallback, sp⟩

/-- An await block. -/
def dropAwait : AwaitBlock → AwaitBlock
  | ⟨expr, pending, th, ca, sp⟩ => ⟨expr, dropOpt pending, dropClause th, dropClause ca, sp⟩

/-- An optional clause of an await block. -/
def dropClause : Option AwaitClause → Option AwaitClause
  | none => none
  | some ⟨pat, body, inOpen, sp⟩ => some ⟨pat, dropNodes body, inOpen, sp⟩

/-- A key block. -/
def dropKey : KeyBlock → KeyBlock
  | ⟨expr, body, sp⟩ => ⟨expr, dropNodes body, sp⟩

/-- A snippet block. -/
def dropSnippet : SnippetBlock → SnippetBlock
  | ⟨name, tps, params, body, sp⟩ => ⟨name, tps, params, dropNodes body, sp⟩

end

theorem dropNodes_eq (ns : List Node) : dropNodes ns = ns.map dropNode := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [dropNodes, ih]

theorem dropBranches_eq (bs : List IfBranch) : dropBranches bs = bs.map dropBranch := by
  induction bs with
  | nil => rfl
  | cons n ns ih => simp [dropBranches, ih]

/-! ## The items of a start tag -/

theorem isMotion_kind {d : Directive} (h : isMotion (.directive d) = true) :
    d.kind = .transition ∨ d.kind = .in_ ∨ d.kind = .out ∨ d.kind = .animate := by
  unfold isMotion at h
  cases hk : d.kind <;> simp_all

theorem isMotion_dir {i : AttrItem} (h : isMotion i = true) : ∃ d, i = .directive d := by
  cases i with
  | directive d => exact ⟨d, rfl⟩
  | _ => cases h

/-- The lowering of a start tag skips the directives (transition.server). -/
theorem lowerAttrs_drop (items : List AttrItem) :
    lowerAttrs (items.filter (fun i => !isMotion i)) = lowerAttrs items := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    cases hm : isMotion i with
    | false => rw [List.filter_cons_of_pos (by simp [hm]), lowerAttrs, lowerAttrs, ih]
    | true =>
      obtain ⟨d, rfl⟩ := isMotion_dir hm
      rw [List.filter_cons_of_neg (by simp [hm]), ih]
      conv => rhs; rw [lowerAttrs]
      rcases isMotion_kind hm with h | h | h | h <;> simp only [h, bind_pure]

theorem drop_findSome {β : Type} {f : AttrItem → Option β}
    (h : ∀ d, isMotion (.directive d) = true → f (.directive d) = none) (items : List AttrItem) :
    (items.filter (fun i => !isMotion i)).findSome? f = items.findSome? f := by
  induction items with
  | nil => rfl
  | cons i items ih =>
    cases hm : isMotion i with
    | false => rw [List.filter_cons_of_pos (by simp [hm]), List.findSome?_cons, List.findSome?_cons, ih]
    | true =>
      obtain ⟨d, rfl⟩ := isMotion_dir hm
      rw [List.filter_cons_of_neg (by simp [hm]), List.findSome?_cons, h d hm, ih]

theorem staticType_drop (items : List AttrItem) :
    staticType (items.filter (fun i => !isMotion i)) = staticType items :=
  drop_findSome (fun _ _ => rfl) items

theorem checkBindings_drop (el : String) (items : List AttrItem) :
    checkBindings el (items.filter (fun i => !isMotion i)) = checkBindings el items := by
  unfold checkBindings
  rw [staticType_drop, List.forM_eq_forM]
  generalize staticType items = st
  induction items with
  | nil => rfl
  | cons i items ih =>
    cases hm : isMotion i with
    | false => rw [List.filter_cons_of_pos (by simp [hm]), List.forM_cons, List.forM_cons, ih]
    | true =>
      obtain ⟨d, rfl⟩ := isMotion_dir hm
      rw [List.filter_cons_of_neg (by simp [hm]), ih, List.forM_cons]
      have hb : (d.kind == .bind) = false := by
        rcases isMotion_kind hm with h | h | h | h <;> rw [h] <;> rfl
      simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-! ## White space processing -/

/-- What white space processing reads of a node is the same without the directives. -/
theorem inPlace_drop (n : Node) : rendersInPlace (dropNode n) = rendersInPlace n := by
  cases n with
  | element e => cases e; rfl
  | _ => rfl

theorem allText_drop (n : Node) :
    (match dropNode n with | Node.text t => allWs t.data | _ => false) =
    (match n with | Node.text t => allWs t.data | _ => false) := by cases n <;> rfl

theorem exprTag_drop (o : Option Node) : isExprTag (o.map dropNode) = isExprTag o := by
  rcases o with _ | n
  · rfl
  · cases n <;> rfl

/-- A text node of white space only. -/
def blank : Node → Bool
  | .text t => allWs t.data
  | _ => false

/-- Drop the leading blank text nodes and trim the text node after them with `f`
    (sec-cleanfragmentnodes step 3). -/
def trimHead (f : String → String) (ns : List Node) : List Node :=
  match ns.dropWhile blank with
  | .text t :: rest => .text { t with data := f t.data } :: rest
  | l => l

/-- The text `s` with the white space at its start collapsed, after the neighbour `prev`
    (sec-cleanfragmentnodes step 5). -/
def collapse (prev : Option Node) (s : String) : String :=
  match prev with
  | some (.text p) => if endsWs p.data then trimStartWs s else " " ++ trimStartWs s
  | _ => " " ++ trimStartWs s

/-- Step 5 of CleanFragmentNodes (sec-cleanfragmentnodes) for a node with its neighbours. -/
def cleanOne (r : Bool) (prev next : Option Node) : Node → Option Node
  | .text t =>
    let s := if !isExprTag prev && startsWs t.data then collapse prev t.data else t.data
    let s := if !isExprTag next && endsWs s then trimEndWs s ++ " " else s
    if s = "" || (s = " " && r) then none else some (withText (.text t) s)
  | n => some n

theorem cleanWs_eq (r : Bool) (ns : List Node) : cleanWs r ns =
    (let l := (trimHead trimEndWs (trimHead trimStartWs ns).reverse).reverse
     (List.range l.toArray.size).filterMap fun i =>
      cleanOne r (if i = 0 then none else some l.toArray[i - 1]!)
        (if i + 1 < l.toArray.size then some l.toArray[i + 1]! else none) l.toArray[i]!) := by
  unfold cleanWs
  dsimp only
  have h1 : ∀ f ns, (match ns.dropWhile
      (fun n => match n with | Node.text t => allWs t.data | _ => false) with
      | Node.text t :: rest => Node.text { t with data := f t.data } :: rest
      | l => l) = trimHead f ns := by
    intro f ns
    have : (fun n => match n with | Node.text t => allWs t.data | _ => false) = blank := by
      funext n; cases n <;> rfl
    unfold trimHead
    rw [this]
  rfl

theorem blank_drop (n : Node) : blank (dropNode n) = blank n := by cases n <;> rfl

theorem trimHead_drop (f : String → String) (ns : List Node) :
    trimHead f (ns.map dropNode) = (trimHead f ns).map dropNode := by
  unfold trimHead
  rw [List.dropWhile_map, show blank ∘ dropNode = blank from funext blank_drop]
  cases ns.dropWhile blank with
  | nil => rfl
  | cons n l => cases n <;> rfl

theorem collapse_drop (p : Option Node) (s : String) :
    collapse (p.map dropNode) s = collapse p s := by
  rcases p with _ | n
  · rfl
  · cases n <;> rfl

theorem cleanOne_drop (r : Bool) (p q : Option Node) (n : Node) :
    cleanOne r (p.map dropNode) (q.map dropNode) (dropNode n) = (cleanOne r p q n).map dropNode := by
  cases n with
  | text t =>
    simp only [dropNode, cleanOne, exprTag_drop, collapse_drop]
    generalize (if (_ && _) = true then trimEndWs _ ++ " " else _) = s
    split <;> rfl
  | _ => rfl

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ (is : List α),
    (∀ i ∈ is, f i = g i) → is.filterMap f = is.filterMap g
  | [], _ => rfl
  | i :: is, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h i (List.mem_cons_self ..),
      filterMap_congr' is (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-- Steps 3 to 5 of CleanFragmentNodes (sec-cleanfragmentnodes) commute with dropping the
    directives. -/
theorem cleanWs_drop (r : Bool) (ns : List Node) :
    cleanWs r (ns.map dropNode) = (cleanWs r ns).map dropNode := by
  rw [cleanWs_eq, cleanWs_eq]
  dsimp only
  rw [trimHead_drop, ← List.map_reverse, trimHead_drop, ← List.map_reverse]
  generalize (List.reverse _) = l
  have hsize : (l.map dropNode).toArray.size = l.toArray.size := by simp
  rw [hsize, List.map_filterMap]
  have hget : ∀ i, i < l.toArray.size → (l.map dropNode).toArray[i]! = dropNode l.toArray[i]! := by
    intro i hi
    have hi' : i < l.length := by simpa using hi
    simp [hi']
  refine filterMap_congr' _ (fun i hi => ?_)
  have hi := List.mem_range.mp hi
  rw [← cleanOne_drop, hget i hi]
  congr 1
  · split
    · rfl
    · rw [hget _ (by omega)]; rfl
  · split
    · rename_i h; rw [hget _ h]; rfl
    · rfl

/-! ## Fragments -/

theorem dropElement_form (e : Element) : (dropElement e).form = e.form := by cases e; rfl
theorem dropElement_children (e : Element) : (dropElement e).children = dropNodes e.children := by
  cases e; rfl

theorem dropSnippet_name (b : SnippetBlock) : (dropSnippet b).name = b.name := by cases b; rfl

/-- The snippet block of a node, if it is one. -/
def snipOf : Node → Option SnippetBlock
  | .snippetBlock b => some b
  | _ => none

/-- Whether a node belongs to a text run (sec-expression-tag-runtime). -/
def inRun : Node → Bool
  | .text _ | .expressionTag _ => true
  | _ => false

/-- The part of a text run that a node is. -/
def partOf : Node → Option TPart
  | .text t => some (.text t.data)
  | .expressionTag t => some (.expr t.expr)
  | _ => none

/-- The ids of the snippet blocks of a fragment (snippet.scope.hoisting). -/
def groupOf (snips : List SnippetBlock) : LM (List (String × Nat)) :=
  forIn snips [] fun b g => do
    let sid ← alloc
    pure (ForInStep.yield (g ++ [(b.name.name, sid)]))

theorem snips_drop (ns : List Node) :
    (ns.map dropNode).filterMap snipOf = (ns.filterMap snipOf).map dropSnippet := by
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext n
  cases n <;> rfl

theorem groupOf_drop (bs : List SnippetBlock) : groupOf (bs.map dropSnippet) = groupOf bs := by
  unfold groupOf
  rw [List.forIn_map]
  simp only [dropSnippet_name]

theorem filter_drop {p : Node → Bool} (h : ∀ n, p (dropNode n) = p n) (ns : List Node) :
    (ns.map dropNode).filter p = (ns.filter p).map dropNode := by
  rw [List.filter_map]
  congr 2
  funext n; exact h n

/-- Not a snippet block. -/
def notSnip : Node → Bool
  | .snippetBlock _ => false
  | _ => true
/-- Not a blank text node. -/
def notBlank : Node → Bool
  | .text t => !allWs t.data
  | _ => true
/-- Not a snippet block that is a prop of a boundary (svelte-boundary.snippet-props). -/
def notProp : Node → Bool
  | .snippetBlock b => b.name.name != "failed" && b.name.name != "pending"
  | _ => true

theorem notSnip_drop (n : Node) : notSnip (dropNode n) = notSnip n := by cases n <;> rfl
theorem notBlank_drop (n : Node) : notBlank (dropNode n) = notBlank n := by cases n <;> rfl
theorem notProp_drop (n : Node) : notProp (dropNode n) = notProp n := by
  cases n with
  | snippetBlock b => cases b; rfl
  | _ => rfl

section
variable (comps : List String) (rc : Js → Option (String × List Js × Bool))

/-- The five functions of the lowering give the same result for a template and for the template
    without its transition and animate directives, with `n` as the bound. -/
structure Same (n : Nat) : Prop where
  frag : ∀ ns p r nodes, lowerFrag comps rc n ns p r (dropNodes nodes) = lowerFrag comps rc n ns p r nodes
  specials : ∀ nodes, lowerSpecials comps rc n (nodes.map dropNode) = lowerSpecials comps rc n nodes
  decls : ∀ ns g nodes, lowerDecls comps rc n ns g (nodes.map dropNode) = lowerDecls comps rc n ns g nodes
  runs : ∀ ns p nodes, lowerRuns comps rc n ns p (nodes.map dropNode) = lowerRuns comps rc n ns p nodes
  node : ∀ ns p nd, lowerNode comps rc n ns p (dropNode nd) = lowerNode comps rc n ns p nd

theorem frag_succ (n : Nat) (ns : Ns) (p r : Bool) (nodes : List Node) :
    lowerFrag comps rc (n + 1) ns p r nodes = (do
      let group ← groupOf (nodes.filterMap snipOf)
      let decls ← lowerDecls comps rc n ns group nodes
      let specials ← lowerSpecials comps rc n nodes
      let body ← lowerRuns comps rc n ns p
        (if p then nodes.filter rendersInPlace else cleanWs r (nodes.filter rendersInPlace))
      pure (decls ++ specials ++ body)) := by
  rw [lowerFrag]; rfl

theorem runs_text (n : Nat) (ns : Ns) (p : Bool) (nd : Node) (rest : List Node) (h : inRun nd = true) :
    lowerRuns comps rc (n + 1) ns p (nd :: rest) = (do
      let tail ← lowerRuns comps rc n ns p
        ((nd :: rest).drop ((nd :: rest).takeWhile inRun).length)
      pure (RNode.text (((nd :: rest).takeWhile inRun).filterMap partOf) :: tail)) := by
  cases nd <;> first | (cases h; done) | (rw [lowerRuns]; rfl)

theorem runs_node (n : Nat) (ns : Ns) (p : Bool) (nd : Node) (rest : List Node) (h : inRun nd = false) :
    lowerRuns comps rc (n + 1) ns p (nd :: rest) = (do
      let r ← lowerNode comps rc n ns p nd
      let tail ← lowerRuns comps rc n ns p rest
      pure (r ++ tail)) := by
  cases nd <;> first | (cases h; done) | (rw [lowerRuns] <;> (intro x hx; cases hx))

variable {comps rc}

theorem frag_step {n : Nat} (ih : Same comps rc n) (ns : Ns) (p r : Bool) (nodes : List Node) :
    lowerFrag comps rc (n + 1) ns p r (dropNodes nodes) = lowerFrag comps rc (n + 1) ns p r nodes := by
  rw [dropNodes_eq, frag_succ, frag_succ, snips_drop, groupOf_drop, filter_drop inPlace_drop, cleanWs_drop]
  simp only [ih.decls, ih.specials]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, ih.runs]

theorem specials_step {n : Nat} (ih : Same comps rc n) (nodes : List Node) :
    lowerSpecials comps rc (n + 1) (nodes.map dropNode) = lowerSpecials comps rc (n + 1) nodes := by
  cases nodes with
  | nil => rfl
  | cons nd rest =>
    rw [List.map_cons]
    unfold lowerSpecials
    rw [ih.specials]
    congr 1
    funext tail
    cases nd with
    | element e =>
      obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
      cases form with
      | special k => cases k <;> simp only [dropNode, dropElement, dropItems, ih.frag]
      | _ => rfl
    | _ => rfl

theorem decls_step {n : Nat} (ih : Same comps rc n) (ns : Ns) (g : List (String × Nat))
    (nodes : List Node) :
    lowerDecls comps rc (n + 1) ns g (nodes.map dropNode) = lowerDecls comps rc (n + 1) ns g nodes := by
  cases nodes with
  | nil => rfl
  | cons nd rest =>
    rw [List.map_cons]
    unfold lowerDecls
    rw [ih.decls]
    congr 1
    funext tail
    cases nd with
    | snippetBlock b => cases b; simp only [dropNode, dropSnippet, ih.frag]
    | _ => rfl

theorem inRun_drop (n : Node) : inRun (dropNode n) = inRun n := by cases n <;> rfl
theorem partOf_drop (n : Node) : partOf (dropNode n) = partOf n := by cases n <;> rfl

theorem runs_step {n : Nat} (ih : Same comps rc n) (ns : Ns) (p : Bool) (nodes : List Node) :
    lowerRuns comps rc (n + 1) ns p (nodes.map dropNode) = lowerRuns comps rc (n + 1) ns p nodes := by
  cases nodes with
  | nil => rfl
  | cons nd rest =>
    rw [List.map_cons]
    cases h : inRun nd with
    | true =>
      rw [runs_text comps rc n ns p nd rest h,
        runs_text comps rc n ns p (dropNode nd) (rest.map dropNode) (by rw [inRun_drop, h]),
        ← List.map_cons, List.takeWhile_map, show inRun ∘ dropNode = inRun from funext inRun_drop,
        List.length_map, ← List.map_drop, ih.runs, List.filterMap_map,
        show partOf ∘ dropNode = partOf from funext partOf_drop]
    | false =>
      rw [runs_node comps rc n ns p nd rest h,
        runs_node comps rc n ns p (dropNode nd) (rest.map dropNode) (by rw [inRun_drop, h]),
        ih.node, ih.runs]

/-- The props of a component element (sec-component-props). -/
def propsOf (attrs : List AttrItem) : LM (List (String × AVal)) :=
  attrs.filterMapM fun a => match a with
    | .attribute a => pure (some (a.name, avalOf a.value))
    | .directive d => throw s!"unsupported: directive {d.name} on a component"
    | .attach _ _ => pure none
    | .spread _ _ => throw "unsupported: spread props"

/-- What `lowerNode` does with a component element. -/
theorem node_component (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (ns : Ns) (p : Bool) (name : String) (nsp : Span) (attrs : List AttrItem) (children : List Node)
    (ending : ElementEnd) (sp : Span) :
    lowerNode comps rc (n + 1) ns p (.element ⟨.component, name, nsp, attrs, children, ending, sp⟩) = (do
      if !comps.contains name then throw s!"unknown component {name}"
      let props ← propsOf attrs
      let group ← groupOf (children.filterMap snipOf)
      let _ ← lowerDecls comps rc n ns group children
      let kids ← if (((children.filter notSnip).filter rendersInPlace).filter notBlank).isEmpty
        then pure group else do
          let sid ← alloc
          let body ← lowerFrag comps rc n ns p false (children.filter notSnip)
          register sid { params := none, body := body, group := group }
          pure (group ++ [("children", sid)])
      pure [RNode.comp name props kids]) := by
  rw [lowerNode]; rfl

/-- What `lowerNode` does with a boundary. -/
theorem node_boundary (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (ns : Ns) (p : Bool) (name : String) (nsp : Span) (attrs : List AttrItem) (children : List Node)
    (ending : ElementEnd) (sp : Span) :
    lowerNode comps rc (n + 1) ns p
      (.element ⟨.special .boundary, name, nsp, attrs, children, ending, sp⟩) = (do
      if !attrs.isEmpty then throw "unsupported: attributes of svelte:boundary"
      let group ← groupOf (children.filterMap snipOf)
      let _ ← lowerDecls comps rc n ns group children
      let kids ← lowerFrag comps rc n ns p false (children.filter notProp)
      pure [RNode.boundary (group.lookup "failed") kids]) := by
  rw [lowerNode]; rfl

/-- Not the `this` attribute of `<svelte:element>`. -/
def notThis : AttrItem → Bool
  | .attribute a => a.name != "this"
  | _ => true
/-- The tag expression of `<svelte:element>` in an item. -/
def tagExpr : AttrItem → Option Js
  | .attribute a => if a.name == "this" then a.value.singleExpression? else none
  | _ => none
/-- The value of an `xmlns` attribute in an item. -/
def xmlnsOf : AttrItem → Option AttrValue
  | .attribute a => if a.name == "xmlns" then some a.value else none
  | _ => none

/-- What `lowerNode` does with `<svelte:element>`. -/
theorem node_dynamic (comps : List String) (rc : Js → Option (String × List Js × Bool)) (n : Nat)
    (ns : Ns) (p : Bool) (name : String) (nsp : Span) (attrs : List AttrItem) (children : List Node)
    (ending : ElementEnd) (sp : Span) :
    lowerNode comps rc (n + 1) ns p
      (.element ⟨.special .element, name, nsp, attrs, children, ending, sp⟩) = (do
      let tagE ← match attrs.findSome? tagExpr with
        | some t => pure t
        | none => throw "svelte:element: the tag must be an expression"
      let sns ← match attrs.findSome? xmlnsOf with
        | none => pure ns
        | some v => match avalOf v with
          | .text t => pure (if t == "http://www.w3.org/2000/svg" then Ns.svg
              else if t == "http://www.w3.org/1998/Math/MathML" then Ns.mathml else Ns.html)
          | _ => throw "unsupported: an xmlns expression on svelte:element"
      checkBindings "svelte:element" attrs
      let as ← lowerAttrs (attrs.filter notThis)
      let kids ← lowerFrag comps rc n sns p false children
      pure [RNode.dynamic sns tagE as kids]) := by
  rw [lowerNode]; rfl

theorem dynAttrs_drop (attrs : List AttrItem) :
    lowerAttrs ((attrs.filter (fun i => !isMotion i)).filter notThis) =
      lowerAttrs (attrs.filter notThis) := by
  have h : (attrs.filter (fun i => !isMotion i)).filter notThis =
      (attrs.filter notThis).filter (fun i => !isMotion i) := by
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext i
    rw [Bool.and_comm]
  rw [h, lowerAttrs_drop]

theorem node_step {n : Nat} (ih : Same comps rc n) (ns : Ns) (p : Bool) (nd : Node) :
    lowerNode comps rc (n + 1) ns p (dropNode nd) = lowerNode comps rc (n + 1) ns p nd := by
  have frag' : ∀ ns p r nodes, lowerFrag comps rc n ns p r (nodes.map dropNode) =
      lowerFrag comps rc n ns p r nodes := fun ns p r nodes => dropNodes_eq nodes ▸ ih.frag ns p r nodes
  cases nd with
  | ifBlock b =>
    obtain ⟨bs, alt, sp⟩ := b
    simp only [dropNode, dropIf, dropBranches_eq]
    unfold lowerNode
    have hb : ∀ br : IfBranch, (dropBranch br).test = br.test ∧ (dropBranch br).body = dropNodes br.body := by
      intro br; cases br; exact ⟨rfl, rfl⟩
    cases alt <;> simp only [dropOpt, List.foldrM_map, (hb _).1, (hb _).2, ih.frag]
  | eachBlock b =>
    obtain ⟨ex, ctx, idx, key, body, fb, sp⟩ := b
    simp only [dropNode, dropEach]
    unfold lowerNode
    cases fb <;> simp only [dropOpt, ih.frag]
  | keyBlock b =>
    obtain ⟨ex, body, sp⟩ := b
    simp only [dropNode, dropKey]
    unfold lowerNode
    simp only [ih.frag]
  | awaitBlock b =>
    obtain ⟨ex, pend, th, ca, sp⟩ := b
    simp only [dropNode, dropAwait]
    unfold lowerNode
    rcases th with _ | ⟨_, _, _, _⟩ <;> rcases ca with _ | ⟨_, _, _, _⟩ <;> cases pend <;>
      simp only [dropOpt, dropClause, ih.frag]
  | element e =>
    obtain ⟨form, name, nsp, attrs, children, ending, sp⟩ := e
    cases form with
    | regular =>
      simp only [dropNode, dropElement, dropItems]
      unfold lowerNode
      simp only [checkBindings_drop, lowerAttrs_drop, ih.frag]
    | component =>
      simp only [dropNode, dropElement, dropItems]
      rw [node_component, node_component, dropNodes_eq, snips_drop, groupOf_drop,
        filter_drop notSnip_drop, filter_drop inPlace_drop, filter_drop notBlank_drop]
      simp only [ih.decls, frag', List.isEmpty_map]
    | special k =>
      cases k with
      | element =>
        simp only [dropNode, dropElement, dropItems]
        rw [node_dynamic, node_dynamic, drop_findSome (fun _ _ => rfl), drop_findSome (fun _ _ => rfl),
          dynAttrs_drop, checkBindings_drop]
        simp only [ih.frag]
      | boundary =>
        simp only [dropNode, dropElement, dropItems]
        rw [node_boundary, node_boundary, dropNodes_eq, snips_drop, groupOf_drop, filter_drop notProp_drop]
        simp only [ih.decls, frag']
      | _ =>
        simp only [dropNode, dropElement, dropItems]
        unfold lowerNode
        rfl
    | options =>
      simp only [dropNode, dropElement, dropItems]
      unfold lowerNode
      rfl
  | _ => rfl

theorem same (n : Nat) : Same comps rc n := by
  induction n with
  | zero =>
    constructor
    · intros; unfold lowerFrag; rfl
    · intros; unfold lowerSpecials; rfl
    · intros; unfold lowerDecls; rfl
    · intros; unfold lowerRuns; rfl
    · intros; unfold lowerNode; rfl
  | succ n ih => exact ⟨frag_step ih, specials_step ih, decls_step ih, runs_step ih, node_step ih⟩

end

/-! ## Server rendering (transition.server) -/

/-- **transition.server, the program**: the first step of server rendering gives the same program,
    or the same error, for the template of a component and for the template without its transition
    and animate directives. The program is all that the server evaluates, so neither a function
    reference nor a parameters expression is evaluated and no function of a directive is called. -/
theorem lowerComponent_drop (comps : List String) (rc : Js → Option (String × List Js × Bool))
    (fragment : List Node) :
    lowerComponent comps rc (dropNodes fragment) = lowerComponent comps rc fragment :=
  (same 100000).frag _ _ _ _

/-- The lowering of the components of an input of `ssr`, after reading the JSON
    (sec-annex-d-ssr-executable). -/
def lowerIn (inp : Cmd.RenderIn) : Except String Cmd.Lowered := do
  let names := inp.components.map (·.name)
  let lowerAll : Lower.LM (List (String × CompDef)) := inp.components.mapM fun c => do
    let body ← Lower.lowerComponent names Tiny.renderCall c.fragment
    pure (c.name, { props := c.props.map (fun p => (p.name, p.default.map Cmd.mkJs)), body := body })
  let (comps, st) ← lowerAll.run {}
  let P : Prog := { snippets := st.snippets, comps := comps }
  let mainDef ← match P.comp inp.main with
    | some d => pure d
    | none => throw s!"unknown main component {inp.main}"
  let scopes ← inp.steps.mapM Cmd.stepScope
  pure { prog := P, body := mainDef.body, fuel := inp.fuel.getD 64, scopes := scopes }

/-- `lowerIn` is what the commands `ssr` and `hydrate` run. -/
theorem lowerInput_eq (j : Lean.Json) :
    Cmd.lowerInput j = (Lean.fromJson? j : Except String Cmd.RenderIn) >>= lowerIn := rfl

/-- The input without the transition and animate directives of its components. -/
def dropInput (inp : Cmd.RenderIn) : Cmd.RenderIn :=
  { inp with components := inp.components.map (fun c => { c with fragment := dropNodes c.fragment }) }

/-- **transition.server, the whole input**: the program of all components, the fuel and the scopes
    are the same without the directives. -/
theorem lowerIn_drop (inp : Cmd.RenderIn) : lowerIn (dropInput inp) = lowerIn inp := by
  unfold lowerIn dropInput
  simp only [List.map_map, List.mapM_map, Function.comp_def, lowerComponent_drop]

/-- **transition.server**: for every input, every scope and every evaluation `S` of the expressions
    (which may throw or have effects), rendering on the server the components with their
    transition and animate directives gives the body and the head, or the exception, of the
    components without them. The directives contribute nothing to the HTML. -/
theorem server_ignores (inp : Cmd.RenderIn) {V L : Type} (S : SCtx V) (M : Markers) (sc : Scope V) :
    (lowerIn (dropInput inp)).map (fun lw => ssrTree (L := L) lw.prog S M lw.fuel sc lw.body) =
      (lowerIn inp).map (fun lw => ssrTree (L := L) lw.prog S M lw.fuel sc lw.body) := by
  rw [lowerIn_drop]

/-- **transition.server, "not evaluated" and "not called"**: two inputs whose components differ only
    in their transition and animate directives (other function references, parameters or
    modifiers, or some of them absent) have the same program, so they have the same server
    output with every evaluation: also when evaluating the function references or the
    parameters of one of them would throw, log or suspend. -/
theorem server_any (inp inp' : Cmd.RenderIn) (h : dropInput inp = dropInput inp') :
    lowerIn inp = lowerIn inp' := by
  rw [← lowerIn_drop inp, ← lowerIn_drop inp', h]

/-- The same for the output of the command `ssr`, which prints the HTML. -/
theorem runSsr_any (j j' : Lean.Json) (inp inp' : Cmd.RenderIn)
    (hj : (Lean.fromJson? j : Except String Cmd.RenderIn) = .ok inp)
    (hj' : (Lean.fromJson? j' : Except String Cmd.RenderIn) = .ok inp')
    (h : dropInput inp = dropInput inp') : Cmd.runSsr j = Cmd.runSsr j' := by
  have : Cmd.lowerInput j = Cmd.lowerInput j' := by
    rw [lowerInput_eq, lowerInput_eq, hj, hj']
    exact server_any inp inp' h
  unfold Cmd.runSsr
  rw [this]

end SvelteSSR.Pkg13Transitions02
