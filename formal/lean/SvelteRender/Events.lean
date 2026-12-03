/-
  Annex D.6 (SvelteRender): special elements and events.

  * `svelte:window`, `svelte:document` and `svelte:body` are lowered to pseudo-elements named
    after them whose event attributes are their listeners, and `svelte:head` to a pseudo-element
    whose children are its content (`SvelteRender/Lower.lean`); so `render`, `mount` and `update`
    and their theorems cover them. They are not in place in the DOM of the fragment
    (sec-cleanfragmentnodes step 1): `stripL` removes them from a DOM forest, `headL` collects
    the content of `svelte:head` (svelte-head.client.insert), and `targetDataI` the listeners of
    `window`, `document` and `body` (svelte-window.event, svelte-document.event,
    svelte-body.event) in the order in which they were added (event.special.parent-first): the
    order in which the instance created their special elements, which the identities of the
    instance record and the DOM does not (`targetData` is the same listeners in document order,
    `targetDataI_perm`).
  * `dispatch` gives the handlers that one dispatch of a bubbling event runs, in order, along an
    event path given target first (`eventPath`): the handlers of each node in order, the nodes
    from the target outwards, then `body`, `document` and `window`, and nothing after a node one
    of whose handlers stops propagation (event.delegate.path-order, event.delegate.stop,
    event.special.after-delegated). Whether a handler stops propagation is the parameter `stops`.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-events.
-/
import SvelteRender.UpdateProofs

namespace SvelteRender

open SvelteCore

variable {V : Type}

/-! ## Special elements -/

/-- The names of the pseudo-elements of `svelte:window`, `svelte:document`, `svelte:body` and
    `svelte:head` (sec-svelte-window, sec-svelte-document, sec-svelte-body, sec-svelte-head). -/
def specialTags : List String := ["svelte:window", "svelte:document", "svelte:body", "svelte:head"]

/-- Whether a tag is that of a special element that is not in place (sec-cleanfragmentnodes
    step 1). -/
def isSpecialTag (t : String) : Bool := specialTags.contains t

mutual
/-- The DOM of a tree without the special elements (sec-cleanfragmentnodes step 1: they are not
    in place) (sec-svelte-window, sec-svelte-head). -/
def Tree.strip : Tree V → List (Tree V)
  | .elem ns t d cs => if isSpecialTag t then [] else [.elem ns t d (Tree.stripL cs)]
  | x => [x]
/-- `strip` for a forest (sec-cleanfragmentnodes step 1). -/
def Tree.stripL : List (Tree V) → List (Tree V)
  | [] => []
  | t :: ts => Tree.strip t ++ Tree.stripL ts
end

mutual
/-- The special elements of a tree, in document order, with their element data and children
    (sec-svelte-window, sec-svelte-document, sec-svelte-body, sec-svelte-head). -/
def Tree.specials : Tree V → List (String × EData V × List (Tree V))
  | .elem _ t d cs => (if isSpecialTag t then [(t, d, cs)] else []) ++ Tree.specialsL cs
  | _ => []
/-- `specials` for a forest (sec-svelte-window, sec-svelte-head). -/
def Tree.specialsL : List (Tree V) → List (String × EData V × List (Tree V))
  | [] => []
  | t :: ts => Tree.specials t ++ Tree.specialsL ts
end

/-- The content of the `svelte:head` elements of a forest, in document order
    (svelte-head.client.insert, svelte-head.client.order, svelte-head.client.reactive). -/
def headL (ts : List (Tree V)) : List (Tree V) :=
  ((Tree.specialsL ts).filter (fun x => x.1 == "svelte:head")).flatMap (fun x => Tree.stripL x.2.2)

/-- The element data of the target `tag` (`svelte:window`, `svelte:document` or `svelte:body`)
    of a forest: the listeners of all its special elements, in document order
    (svelte-window.event, svelte-document.event, svelte-body.event). The order in which the
    listeners run is the order in which they were added (event.special.parent-first), which a
    DOM forest does not record: see `targetDataI`. -/
def targetData (tag : String) (ts : List (Tree V)) : EData V :=
  { attrs := [], classes := none, style := none,
    listeners := ((Tree.specialsL ts).filter (fun x => x.1 == tag)).flatMap (fun x => x.2.1.listeners) }

/-! ## The order in which listeners were added -/

/-- Whether the node with identity `a` was created no later than the node with identity `b`
    (sec-annex-d-render-dom): an earlier generation (an earlier `mount` or `update`), or the same
    generation and a path that comes first in document order of the instance tree (an ancestor
    before its descendants, then by position), which is the order in which `mount` and `update`
    create nodes. -/
def idLe (a b : NodeId) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && decide (a.2.reverse ≤ b.2.reverse))

mutual
/-- The special elements of an instance, in document order, with their identities and element
    data (sec-svelte-window, sec-svelte-document, sec-svelte-body, sec-svelte-head). -/
def Inst.specials : Inst V → List (NodeId × String × EData V)
  | .elem id _ t d cs => (if isSpecialTag t then [(id, t, d)] else []) ++ Inst.specialsL cs
  | .ifb _ c | .item _ c | .key _ c | .await _ c | .call _ c | .comp c | .dyn _ c
  | .boundary _ c => Inst.specialsL c
  | .each items _ fb => Inst.specialsL items ++ Inst.specialsL fb
  | _ => []
/-- `specials` for a list of instances (sec-svelte-window). -/
def Inst.specialsL : List (Inst V) → List (NodeId × String × EData V)
  | [] => []
  | x :: xs => Inst.specials x ++ Inst.specialsL xs
end

/-- The element data of the target `tag` (`svelte:window`, `svelte:document` or `svelte:body`)
    of an instance: the listeners of all its special elements, in the order in which they were
    added (event.special.parent-first, svelte-window.event, svelte-document.event,
    svelte-body.event). The listeners of a component instance are added when the instance is
    initialized, which is when the instance creates its special element (lowering places it before
    the other nodes of the component's fragment), and are removed with it; so they are in the
    order of creation of the special elements (`idLe`, a stable sort), not in document order: a
    component created by a later update adds its listeners after those of components that
    already exist. -/
def targetDataI (tag : String) (is : List (Inst V)) : EData V :=
  { attrs := [], classes := none, style := none,
    listeners := (((Inst.specialsL is).filter (fun x => x.2.1 == tag)).mergeSort
      (fun a b => idLe a.1 b.1)).flatMap (fun x => x.2.2.listeners) }

/-! ## Event paths and dispatch -/

/-- The element data of the elements on the path `path` (child positions from the forest down
    to the target), target first, then its ancestors (sec-dispatchdelegated, the event path); none
    when the path does not lead to an element. -/
def pathData : List (Tree V) → List Nat → Option (List (EData V))
  | _, [] => none
  | ts, i :: rest => match ts[i]? with
    | some (.elem _ _ d cs) => match rest with
      | [] => some [d]
      | _ => (pathData cs rest).map (· ++ [d])
    | _ => none

/-- The event path of a bubbling event dispatched on the element at `path` of the DOM `ts` of a
    component (sec-dispatchdelegated, event.special.after-delegated): the elements from the
    target outwards, then `body`, `document` and `window`, whose element data `tgt` gives. -/
def eventPathWith (tgt : String → EData V) (ts : List (Tree V)) (path : List Nat) :
    Option (List (EData V)) :=
  (pathData (Tree.stripL ts) path).map (· ++ [tgt "svelte:body", tgt "svelte:document",
    tgt "svelte:window"])

/-- The event path of a bubbling event dispatched on the element at `path` of the DOM of the
    instance `is` (sec-dispatchdelegated, event.special.after-delegated): the elements from the
    target outwards, then `body`, `document` and `window` with the listeners of the special
    elements in the order in which they were added (`targetDataI`). -/
def eventPath (is : List (Inst V)) (path : List Nat) : Option (List (EData V)) :=
  eventPathWith (fun t => targetDataI t is) (Inst.viewL is) path

/-- The handlers of an event type on a node, in the order of its attributes
    (sec-event-attributes, sec-setdelegatedhandler). -/
def handlersOf (type : String) (d : EData V) : List V :=
  (d.listeners.filter (fun l => l.1 == type)).map Prod.snd

/-- The handlers that one dispatch of a bubbling event of type `type` runs along an event path
    (sec-dispatchdelegated): all the handlers of a node, then those of the next node outwards,
    unless a handler of the node stopped propagation (`stops`): the handlers of that node still
    run, those of nodes further out do not (event.delegate.path-order, event.delegate.stop). -/
def dispatch (stops : V → Bool) (type : String) : List (EData V) → List V
  | [] => []
  | d :: ds => handlersOf type d ++
      (if (handlersOf type d).any stops then [] else dispatch stops type ds)

/-- All the handlers of a path, nodes from the target outwards (event.delegate.path-order). -/
def allHandlers (type : String) (ds : List (EData V)) : List V := ds.flatMap (handlersOf type)

/-- **Handlers run in path order** (event.delegate.path-order): the handlers that a dispatch runs
    are a prefix of the handlers of the nodes of the path, from the target outwards, each in the
    order of its node: each runs at most once, and none runs before a handler of a node nearer
    to the target. -/
theorem dispatch_prefix (stops : V → Bool) (type : String) :
    ∀ ds : List (EData V), dispatch stops type ds <+: allHandlers type ds
  | [] => List.nil_prefix
  | d :: ds => by
    simp only [dispatch, allHandlers, List.flatMap_cons]
    split
    · simp only [List.append_nil]; exact List.prefix_append _ _
    · exact (List.prefix_append_right_inj _).mpr (dispatch_prefix stops type ds)

/-- **The handlers of the target run first** (event.delegate.path-order): a dispatch starts with
    all the handlers of the target. -/
theorem dispatch_target_first (stops : V → Bool) (type : String) (d : EData V)
    (ds : List (EData V)) : handlersOf type d <+: dispatch stops type (d :: ds) := by
  simp only [dispatch]; exact List.prefix_append _ _

/-- **Without stopPropagation every handler runs** (event.delegate.path-order): when no handler of
    the path stops propagation, the dispatch runs all the handlers of the path. -/
theorem dispatch_all (stops : V → Bool) (type : String) :
    ∀ ds : List (EData V), (∀ h ∈ allHandlers type ds, stops h = false) →
      dispatch stops type ds = allHandlers type ds
  | [] => fun _ => rfl
  | d :: ds => by
    intro h
    simp only [allHandlers, List.flatMap_cons, List.mem_append] at h
    have hd : (handlersOf type d).any stops = false := by
      rw [List.any_eq_false]; intro x hx; simp [h x (.inl hx)]
    simp only [dispatch, hd, Bool.false_eq_true, ite_false, allHandlers, List.flatMap_cons]
    rw [dispatch_all stops type ds (fun x hx => h x (.inr hx))]
    rfl

/-- **A path in two parts** (event.special.after-delegated): the dispatch along `a ++ b` runs the
    handlers of `a` first, and those of `b` only when no handler of `a` stops propagation. -/
theorem dispatch_append (stops : V → Bool) (type : String) :
    ∀ a b : List (EData V), dispatch stops type (a ++ b) =
      dispatch stops type a ++
        (if (allHandlers type a).any stops then [] else dispatch stops type b)
  | [], b => by simp [dispatch, allHandlers]
  | d :: a, b => by
    simp only [List.cons_append, dispatch, allHandlers, List.flatMap_cons, List.any_append]
    cases hd : (handlersOf type d).any stops
    · simp only [Bool.false_eq_true, ite_false, Bool.false_or, List.append_assoc]
      rw [dispatch_append stops type a b]
      rfl
    · simp

/-- **stopPropagation stops at the node** (event.delegate.stop): when no handler of the nodes
    `pre` (from the target outwards) stops propagation and a handler of the next node `d` does,
    the dispatch runs the handlers of `pre` and all those of `d`, and nothing further out. -/
theorem dispatch_stop (stops : V → Bool) (type : String) (pre : List (EData V)) (d : EData V)
    (post : List (EData V)) (hpre : ∀ h ∈ allHandlers type pre, stops h = false)
    (hd : (handlersOf type d).any stops = true) :
    dispatch stops type (pre ++ d :: post) = allHandlers type pre ++ handlersOf type d := by
  have hnone : (allHandlers type pre).any stops = false := by
    rw [List.any_eq_false]; intro x hx; simp [hpre x hx]
  rw [dispatch_append, dispatch_all stops type pre hpre, hnone]
  simp [dispatch, hd]

/-- **Special targets run after the elements** (event.special.after-delegated,
    svelte-window.event, svelte-document.event, svelte-body.event, event.delegate.stop): along the
    event path of an element, the handlers of the elements run first, from the target outwards;
    then, unless one of them stopped propagation, those of `svelte:body`, `svelte:document` and
    `svelte:window`, in that order. -/
theorem dispatch_eventPath (stops : V → Bool) (type : String) (tgt : String → EData V)
    (ts : List (Tree V)) (path : List Nat) (els : List (EData V))
    (h : pathData (Tree.stripL ts) path = some els) :
    (eventPathWith tgt ts path).map (dispatch stops type) =
      some (dispatch stops type els ++
        (if (allHandlers type els).any stops then []
         else dispatch stops type [tgt "svelte:body", tgt "svelte:document",
           tgt "svelte:window"])) := by
  simp only [eventPathWith, h, Option.map_some, dispatch_append]

/-- **Events reach the rendered elements** (sec-event-attributes, event.delegate.path-order):
    for a well-formed instance with no failed boundary, the elements of the event paths of the
    DOM after an update in a scope, with their listeners, are those of the DOM that `render`
    gives for that scope (`update_view`). The special targets at the end of a path are not a
    function of the rendered DOM: their listeners are in the order in which they were added
    (`targetDataI`), and `targetDataI_perm` relates them to the rendered DOM. -/
theorem eventPath_update (P : Prog) (C : RCtx V) (g n : Nat) (p : List Nat) (sc : Scope V)
    (ns : List RNode) (is : List (Inst V)) (hw : WFs P ns is) (hh : Inst.healthyL is = true)
    (path : List Nat) :
    (update P C g n p sc ns is).map (fun is' => pathData (Tree.stripL (Inst.viewL is')) path) =
      (render P C n sc ns).map (fun ts => pathData (Tree.stripL ts) path) := by
  rw [← update_view P C g n p sc ns is hw hh]
  cases update P C g n p sc ns is <;> rfl

theorem specialsL_append (a b : List (Tree V)) :
    Tree.specialsL (a ++ b) = Tree.specialsL a ++ Tree.specialsL b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [Tree.specialsL, ih, List.append_assoc]

mutual
/-- The special elements of the DOM of an instance are those of the instance, without their
    identities (sec-annex-d-render-dom). -/
theorem specials_view : ∀ x : Inst V,
    (Tree.specialsL (Inst.view x)).map (fun y => (y.1, y.2.1)) =
      (Inst.specials x).map (fun y => (y.2.1, y.2.2))
  | .text _ _ => rfl
  | .raw _ _ _ => rfl
  | .elem id ns t d cs => by
    simp only [Inst.view, Inst.specials, Tree.specialsL, Tree.specials, List.append_nil,
      List.map_append]
    rw [specialsL_view cs]
    split <;> rfl
  | .none => rfl
  | .ifb _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .each items _ fb => by
    simp only [Inst.view, Inst.specials, specialsL_append, List.map_append]
    rw [specialsL_view items, specialsL_view fb]
  | .item _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .key _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .await _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .call _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .comp c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .dyn _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c
  | .boundary _ c => by simp only [Inst.view, Inst.specials]; exact specialsL_view c

theorem specialsL_view : ∀ xs : List (Inst V),
    (Tree.specialsL (Inst.viewL xs)).map (fun y => (y.1, y.2.1)) =
      (Inst.specialsL xs).map (fun y => (y.2.1, y.2.2))
  | [] => rfl
  | x :: xs => by
    simp only [Inst.viewL, Inst.specialsL, specialsL_append, List.map_append]
    rw [specials_view x, specialsL_view xs]
end

/-- **The listeners of a special target are those of the rendered DOM, reordered**
    (event.special.parent-first, svelte-window.event, svelte-document.event, svelte-body.event):
    the listeners that `targetDataI` gives for an instance, in the order in which they were added,
    are a permutation of the listeners of the special elements of its DOM in document order
    (`targetData`); so for a well-formed instance with no failed boundary, after an update they
    are a permutation of those of the DOM that `render` gives (`update_view`). -/
theorem targetDataI_perm (tag : String) (is : List (Inst V)) :
    (targetDataI tag is).listeners.Perm (targetData tag (Inst.viewL is)).listeners := by
  simp only [targetDataI, targetData]
  have h1 := (List.mergeSort_perm ((Inst.specialsL is).filter (fun x => x.2.1 == tag))
    (fun a b => idLe a.1 b.1)).flatMap_right (fun x => x.2.2.listeners)
  refine h1.trans (List.Perm.of_eq ?_)
  have key : ∀ {α γ β : Type} (f : α → γ) (q : γ → Bool) (k : γ → List β) (l : List α),
      (l.filter (fun x => q (f x))).flatMap (fun x => k (f x)) =
        ((l.map f).filter q).flatMap k := by
    intro α γ β f q k l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons]
      split <;> simp [ih]
  rw [key (fun y : NodeId × String × EData V => (y.2.1, y.2.2)) (fun y => y.1 == tag)
      (fun y => y.2.listeners) (Inst.specialsL is),
    key (fun y : String × EData V × List (Tree V) => (y.1, y.2.1)) (fun y => y.1 == tag)
      (fun y => y.2.listeners) (Tree.specialsL (Inst.viewL is)), specialsL_view]

end SvelteRender
