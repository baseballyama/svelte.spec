/-
  Annex D.7 (SvelteSSR), work package 12-events-07: event attributes and event handler properties do not
  show in the server output.

  `esrv_same`: two treatments of start tags that give the same start tags give the same `body` and `head`
  or the same exception, and the same calls, for the whole program. With it

  * `server_omitted`, `server_removed` (event.server.omitted): the handler expressions can be replaced by
    any others, or the event attributes removed;
  * `spread_server`, `spread_server_removed` (event.spread.server): the properties of spread objects whose
    names are event handler names can have any other values, or none.
-/
import SvelteSSR.Pkg12Events07

namespace SvelteSSR.Pkg12Events07

open SvelteCore SvelteRender SvelteSSR SvelteSSR.Pkg11Bindings04
open SvelteRender.Pkg12Events02 (startsWithOn)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Two treatments of the start tags of a program -/

/-- The host with other properties of the objects. -/
def withProps (S : BCtx V) (p : V → R V (List (String × V))) : BCtx V := { S with props := p }

/-- The treatments `f` and `g` give the same start tags, `g` with the properties `p`. -/
structure Same (S : BCtx V) (p : V → R V (List (String × V))) (f g : Low) : Prop where
  element : ∀ ns tag is sc, startTag (withProps S p) ns tag false (g (some tag) is) sc =
    startTag S ns tag false (f (some tag) is) sc
  dynamic : ∀ ns tag is sc, startTag (withProps S p) ns tag true (g none is) sc =
    startTag S ns tag true (f none is) sc

theorem lowerL_isEmpty (f : Low) (ns : List ENode) : (lowerL f ns).isEmpty = ns.isEmpty := by
  cases ns <;> rfl

theorem lowerL_decl (f g : Low) : ∀ ns : List ENode, (lowerL g ns).map declOf = (lowerL f ns).map declOf
  | [] => rfl
  | n :: ns => by
    simp only [lowerL, List.map_cons, lowerL_decl f g ns]
    cases n <;> rfl

theorem scope_low (S : BCtx V) (p : V → R V (List (String × V))) (f g : Low) (sc : Scope V) (ns : List ENode) :
    bFragScope (withProps S p) sc (lowerL g ns) = bFragScope S sc (lowerL f ns) := by
  simp only [bFragScope, lowerL_decl f g]; rfl

theorem optionVal_low (S : BCtx V) (p : V → R V (List (String × V))) (f g : Low) (sc : Scope V)
    (l : List (Entry V)) (cs : List ENode) :
    optionVal (withProps S p) sc l (lowerL g cs) = optionVal S sc l (lowerL f cs) := by
  match cs with
  | [] => rfl
  | [n] => cases n <;> rfl
  | a :: b :: cs => cases a <;> simp [lowerL, lowerN, optionVal]

theorem optionOn_low (S : BCtx V) (p : V → R V (List (String × V))) (f g : Low) (sc : Scope V)
    (sel : Option (Sel V)) (t : Start V) (cs : List ENode) :
    optionOn (withProps S p) sc sel t (lowerL g cs) = optionOn S sc sel t (lowerL f cs) := by
  simp only [optionOn, optionVal_low S p f g]; rfl

theorem snips_low (f : Low) (P : EProg) (sid : Nat) : (lowerP f P).snippets.lookup sid =
    (P.snippets.lookup sid).map fun s => ⟨s.params, lowerL f s.body, s.group⟩ := by
  simp only [lowerP]
  induction P.snippets with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.lookup]
    cases sid == x.1
    · exact ih
    · rfl

theorem comps_low (f : Low) (P : EProg) (n : String) : (lowerP f P).comps.lookup n =
    (P.comps.lookup n).map fun s => ⟨s.props, lowerL f s.body⟩ := by
  simp only [lowerP]
  induction P.comps with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.lookup]
    cases n == x.1
    · exact ih
    · rfl

theorem srv_props (S : BCtx V) (p : V → R V (List (String × V))) : (withProps S p).srv = S.srv := rfl
theorem childSel_props (S : BCtx V) (p : V → R V (List (String × V))) (tag : String) (t : Start V)
    (sel : Option (Sel V)) : childSel (withProps S p) tag t sel = childSel S tag t sel := rfl
theorem thenable_props (S : BCtx V) (p : V → R V (List (String × V))) :
    (withProps S p).isThenable = S.isThenable := rfl
theorem transform_props (S : BCtx V) (p : V → R V (List (String × V))) :
    (withProps S p).transformError = S.transformError := rfl
theorem noop_props (S : BCtx V) (p : V → R V (List (String × V))) : (withProps S p).noop = S.noop := rfl

section same
variable (P : EProg) (S : BCtx V) (p : V → R V (List (String × V))) (Mk : Markers) {L : Type} (f g : Low)
  (hs : Same S p f g)
  (call call' : Option (Sel V) → Scope V → List BNode → M V (List (DNode L)))
  (hc : ∀ sel sc ns, call' sel sc (lowerL g ns) = call sel sc (lowerL f ns))
include hs hc

mutual
theorem bNode_low : ∀ (n : ENode) (sel : Option (Sel V)) (sc : Scope V),
    bNode (lowerP g P) (withProps S p) Mk call' sel sc (lowerN g n) =
      bNode (lowerP f P) S Mk call sel sc (lowerN f n)
  | .text ps, _, _ => rfl
  | .html e, _, _ => rfl
  | .element ns tag is cs, sel, sc => by
    simp only [lowerN, bNode, hs.element, scope_low S p f g, optionOn_low S p f g, lowerL_isEmpty,
      childSel_props, bList_low cs]
  | .dynamic ns te is cs, sel, sc => by
    simp only [lowerN, bNode, srv_props, hs.dynamic, scope_low S p f g, optionOn_low S p f g, lowerL_isEmpty,
      bList_low cs]
  | .ifb t c a, sel, sc => by
    simp only [lowerN, bNode, srv_props, scope_low S p f g, bList_low c, bList_low a]
  | .each e x i b fb, sel, sc => by
    simp only [lowerN, bNode, srv_props, scope_low S p f g, bList_low b, bList_low fb]
  | .key b, sel, sc => by simp only [lowerN, bNode, scope_low S p f g, bList_low b]
  | .await e q tp t, sel, sc => by
    simp only [lowerN, bNode, srv_props, thenable_props, scope_low S p f g, bList_low q, bList_low t]
  | .snippet n s, _, _ => rfl
  | .constTag q i, _, _ => rfl
  | .render c as o, sel, sc => by
    simp only [lowerN, bNode, srv_props, snips_low]
    cases sc.lookup c with
    | none => rfl
    | some x =>
      cases x with
      | val v => rfl
      | snip sid clo => cases hd : P.snippets.lookup sid <;> simp only [hd, Option.map_none, Option.map_some, hc]
  | .comp n ps ss th, sel, sc => by
    simp only [lowerN, bNode, srv_props, comps_low]
    cases P.comps.lookup n <;> simp only [Option.map_none, Option.map_some, hc]
  | .boundary fl cs, sel, sc => by
    simp only [lowerN, bNode, srv_props, transform_props, noop_props, scope_low S p f g, bList_low cs, snips_low]
    congr 1
    funext e
    cases fl with
    | none => rfl
    | some sid =>
      cases S.transformError with
      | none => rfl
      | some tf => cases hd : P.snippets.lookup sid <;> simp only [hd, Option.map_none, Option.map_some, hc]
theorem bList_low : ∀ (ns : List ENode) (sel : Option (Sel V)) (sc : Scope V),
    bList (lowerP g P) (withProps S p) Mk call' sel sc (lowerL g ns) =
      bList (lowerP f P) S Mk call sel sc (lowerL f ns)
  | [], _, _ => rfl
  | n :: ns, sel, sc => by simp only [lowerL, bList, bNode_low n sel sc, bList_low ns sel sc]
end

end same

theorem bRender_low (P : EProg) (S : BCtx V) (p : V → R V (List (String × V))) (Mk : Markers) {L : Type}
    (f g : Low) (hs : Same S p f g) : ∀ (n : Nat) (sel : Option (Sel V)) (sc : Scope V) (ns : List ENode),
      bRender (L := L) (lowerP g P) (withProps S p) Mk n sel sc (lowerL g ns) =
        bRender (lowerP f P) S Mk n sel sc (lowerL f ns)
  | 0, _, _, _ => rfl
  | n + 1, sel, sc, ns => by
    simp only [bRender, scope_low S p f g]
    congr 1
    funext s
    exact bList_low P S p Mk f g hs _ _ (bRender_low P S p Mk f g hs n) ns sel s

/-- **Start tags that are the same give the same output**: the same `body` and `head` or exception, and the
    same calls, for the whole program. -/
theorem bssr_low (P : EProg) (S : BCtx V) (p : V → R V (List (String × V))) (Mk : Markers) (f g : Low)
    (hs : Same S p f g) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    bssr (lowerP g P) (withProps S p) Mk fuel sc (lowerL g ns) = bssr (lowerP f P) S Mk fuel sc (lowerL f ns) := by
  simp only [bssr, bRender_low P S p Mk f g hs]

/-! ## Changing the items of a template -/

mutual
theorem lowerN_map (f : Low) (g : List EItem → List EItem) : ∀ n : ENode,
    lowerN f (mapE g n) = lowerN (fun t is => f t (g is)) n
  | .text _ => rfl
  | .html _ => rfl
  | .element _ _ _ cs => by simp only [mapE, lowerN, lowerL_map f g cs]
  | .dynamic _ _ _ cs => by simp only [mapE, lowerN, lowerL_map f g cs]
  | .ifb _ c a => by simp only [mapE, lowerN, lowerL_map f g c, lowerL_map f g a]
  | .each _ _ _ b fb => by simp only [mapE, lowerN, lowerL_map f g b, lowerL_map f g fb]
  | .key b => by simp only [mapE, lowerN, lowerL_map f g b]
  | .await _ p _ t => by simp only [mapE, lowerN, lowerL_map f g p, lowerL_map f g t]
  | .snippet _ _ => rfl
  | .constTag _ _ => rfl
  | .render _ _ _ => rfl
  | .comp _ _ _ _ => rfl
  | .boundary _ cs => by simp only [mapE, lowerN, lowerL_map f g cs]
theorem lowerL_map (f : Low) (g : List EItem → List EItem) : ∀ ns : List ENode,
    lowerL f (mapEL g ns) = lowerL (fun t is => f t (g is)) ns
  | [] => rfl
  | n :: ns => by simp only [mapEL, lowerL, lowerN_map f g n, lowerL_map f g ns]
end

theorem lowerP_map (f : Low) (g : List EItem → List EItem) (P : EProg) :
    lowerP f (mapEP g P) = lowerP (fun t is => f t (g is)) P := by
  simp only [lowerP, mapEP, List.map_map]
  congr 1 <;> (apply List.map_congr_left; intro x _; simp only [Function.comp, lowerL_map])

/-- `esrv` of a program with changed start tags. -/
theorem esrv_map (S : BCtx V) (R R' : Recorder) (g : List EItem → List EItem)
    (h1 : ∀ ns tag is sc, startTag S ns tag false (lowerEl R' (some tag) (g is)) sc =
      startTag S ns tag false (lowerEl R (some tag) is) sc)
    (h2 : ∀ ns tag is sc, startTag S ns tag true (lowerEl R' none (g is)) sc =
      startTag S ns tag true (lowerEl R none is) sc)
    (P : EProg) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    esrv R' (mapEP g P) S Mk fuel sc (mapEL g ns) = esrv R P S Mk fuel sc ns := by
  simp only [esrv, lowerP_map, lowerL_map]
  exact bssr_low P S S.props Mk (lowerEl R) (fun t is => lowerEl R' t (g is)) ⟨h1, h2⟩ fuel sc ns

/-! ## Event attributes -/

/-- Is the item an event attribute of the start tag. -/
def isEv : BItem → Bool
  | .plain (.event _ _) => true
  | _ => false

/-- The items that are not event attributes. -/
def rest (is : List BItem) : List BItem := is.filter fun i => !isEv i

theorem rest_keep {i : BItem} (h : isEv i = false) (is : List BItem) : rest (i :: is) = i :: rest is := by
  simp [rest, h]

theorem rest_event (t : String) (e : Js) (is : List BItem) : rest (.plain (.event t e) :: is) = rest is := by
  simp [rest, isEv]

theorem rest_append (a b : List BItem) : rest (a ++ b) = rest a ++ rest b := List.filter_append ..

theorem staticText_ev (nm : String) : ∀ is : List BItem, staticText nm (rest is) = staticText nm is
  | [] => rfl
  | .plain (.event t e) :: is => by rw [rest_event]; exact staticText_ev nm is
  | .bind _ _ :: is | .spread _ :: is | .plain (.classAttr _ _) :: is | .plain (.styleAttr _) :: is
  | .plain (.classDir _ _) :: is | .plain (.styleDir _ _ _) :: is | .plain (.attr _ .bool) :: is
  | .plain (.attr _ (.expr _)) :: is | .plain (.attr _ (.concat _)) :: is => by
    rw [rest_keep rfl]; exact staticText_ev nm is
  | .plain (.attr n (.text s)) :: is => by
    rw [rest_keep rfl]; simp only [staticText, staticText_ev nm is]

theorem valueAttr_ev : ∀ is : List BItem, valueAttr (rest is) = valueAttr is
  | [] => rfl
  | .plain (.event t e) :: is => by rw [rest_event]; exact valueAttr_ev is
  | .bind _ _ :: is | .spread _ :: is | .plain (.classAttr _ _) :: is | .plain (.styleAttr _) :: is
  | .plain (.classDir _ _) :: is | .plain (.styleDir _ _ _) :: is => by
    rw [rest_keep rfl]; exact valueAttr_ev is
  | .plain (.attr n v) :: is => by rw [rest_keep rfl]; simp only [valueAttr, valueAttr_ev is]

theorem isSpread_ev : ∀ is : List BItem, (rest is).any isSpread = is.any isSpread
  | [] => rfl
  | .plain (.event t e) :: is => by rw [rest_event]; exact isSpread_ev is
  | .bind _ _ :: is | .spread _ :: is | .plain (.classAttr _ _) :: is | .plain (.styleAttr _) :: is
  | .plain (.classDir _ _) :: is | .plain (.styleDir _ _ _) :: is | .plain (.attr _ _) :: is => by
    rw [rest_keep rfl]; simp only [List.any_cons, isSpread_ev is]

theorem steps_ev (S : BCtx V) (ns : Ns) (tag : String) (sp : Bool) (items : List BItem) (sc : Scope V) :
    ∀ (is : List BItem) (acc : Start V),
      Pkg11Bindings04.steps S ns tag sp items sc (rest is) acc = Pkg11Bindings04.steps S ns tag sp items sc is acc
  | [], _ => rfl
  | .plain (.event t e) :: is, acc => by
    rw [rest_event]
    simp only [Pkg11Bindings04.steps, itemStep, M.pure_bind, steps_ev S ns tag sp items sc is]
  | .bind _ _ :: is, acc | .spread _ :: is, acc | .plain (.classAttr _ _) :: is, acc
  | .plain (.styleAttr _) :: is, acc | .plain (.classDir _ _) :: is, acc | .plain (.styleDir _ _ _) :: is, acc
  | .plain (.attr _ _) :: is, acc => by
    rw [rest_keep rfl]
    simp only [Pkg11Bindings04.steps, steps_ev S ns tag sp items sc is]

/-- **A start tag is what it is without its event attributes** (event.server.omitted): the same entries or
    exception, and the same calls. -/
theorem startTag_ev (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) (is : List BItem) (sc : Scope V) :
    startTag S ns tag dyn (rest is) sc = startTag S ns tag dyn is sc := by
  simp only [startTag, isSpread_ev]
  rw [steps_items S ns tag _ _ is sc (staticText_ev _ is) (valueAttr_ev is)]
  exact steps_ev S ns tag _ is sc is {}

/-- Two lists of items with the same items that are not event attributes give the same start tag. -/
theorem startTag_congr (S : BCtx V) (ns : Ns) (tag : String) (dyn : Bool) {is js : List BItem} (sc : Scope V)
    (h : rest is = rest js) :
    startTag S ns tag dyn is sc = startTag S ns tag dyn js sc := by
  rw [← startTag_ev S ns tag dyn is sc, h, startTag_ev]

/-- The item with another handler expression, if it is an event attribute. -/
def handlerItem (h : String → Js → Js) : EItem → EItem
  | .attr n (.expr e) => if startsWithOn n then .attr n (.expr (h n e)) else .attr n (.expr e)
  | i => i

/-- Is the item an event attribute. -/
def isEvItem : EItem → Bool
  | .attr n v => isEventAttr n v
  | _ => false

/-- The start tag with another handler expression in each event attribute. -/
def withHandlers (h : String → Js → Js) (is : List EItem) : List EItem := is.map (handlerItem h)

/-- The start tag without its event attributes. -/
def withoutEvents (is : List EItem) : List EItem := is.filter fun i => !isEvItem i

theorem handlerItem_same (h : String → Js → Js) (i : EItem) :
    (handlerItem h i).mark = i.mark ∧ rest (lowerItem (handlerItem h i)) = rest (lowerItem i) := by
  unfold handlerItem
  split
  · rename_i n e
    cases hn : startsWithOn n <;> simp [EItem.mark, lowerItem, isEventAttr, hn, rest, isEv]
  · exact ⟨rfl, rfl⟩

theorem handlers_marks (h : String → Js → Js) (is : List EItem) :
    (withHandlers h is).map EItem.mark = is.map EItem.mark := by
  simp only [withHandlers, List.map_map]
  exact List.map_congr_left fun i _ => (handlerItem_same h i).1

theorem handlers_items (h : String → Js → Js) : ∀ is : List EItem,
    rest ((withHandlers h is).flatMap lowerItem) = rest (is.flatMap lowerItem)
  | [] => rfl
  | i :: is => by
    have ih := handlers_items h is
    simp only [withHandlers, List.map_cons, List.flatMap_cons, rest_append] at ih ⊢
    rw [ih, (handlerItem_same h i).2]

theorem evItem_rest (i : EItem) (h : isEvItem i = true) : rest (lowerItem i) = [] := by
  cases i with
  | attr n v =>
    have he : isEventAttr n v = true := h
    cases v with
    | expr e => simp [lowerItem, he, isEv, rest]
    | _ => simp [isEventAttr] at he
  | _ => cases h

theorem without_items : ∀ is : List EItem,
    rest ((withoutEvents is).flatMap lowerItem) = rest (is.flatMap lowerItem)
  | [] => rfl
  | i :: is => by
    have ih := without_items is
    simp only [withoutEvents, List.filter_cons, List.flatMap_cons, rest_append] at ih ⊢
    cases hi : isEvItem i with
    | false => simp only [Bool.not_false, ite_true, List.flatMap_cons, rest_append, ih]
    | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih, evItem_rest i hi, List.nil_append]

/-- **event.server.omitted**, the handler expressions are not evaluated: replace in the whole program, in its
    components and snippets, in every start tag of an element, a `svelte:element`, `svelte:window`,
    `svelte:document` and `svelte:body`, the handler expression of each event attribute by any other
    expression. The `body` and the `head` are the same, and if rendering throws, the exception is the same;
    the functions called are the same. The host `S` is arbitrary, so the expressions may throw or have
    values that cannot be converted to a String. -/
theorem server_omitted (h : String → Js → Js) (R : Recorder) (P : EProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    esrv R (mapEP (withHandlers h) P) S Mk fuel sc (mapEL (withHandlers h) ns) = esrv R P S Mk fuel sc ns := by
  apply esrv_map
  · intro ns tag is sc
    apply startTag_congr
    simp only [lowerEl, recs, handlers_marks, rest_append, handlers_items]
  · intro ns tag is sc
    apply startTag_congr
    simp only [lowerEl, rest_append, handlers_items]

/-- **event.server.omitted**, event attributes are not serialized: the server output is that of the program
    without its event attributes, except for the recording attributes of sec-event-replay (`server_element`
    says what these are): an implementation that does not record events renders the same. -/
theorem server_removed (P : EProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    esrv noRec (mapEP withoutEvents P) S Mk fuel sc (mapEL withoutEvents ns) = esrv noRec P S Mk fuel sc ns := by
  have hr : ∀ tag is, recs noRec tag is = [] := fun tag is => by simp [recs, noRec]
  apply esrv_map
  · intro ns tag is sc
    apply startTag_congr
    simp only [lowerEl, hr, List.map_nil, List.append_nil, without_items]
  · intro ns tag is sc
    apply startTag_congr
    simp only [lowerEl, List.append_nil, without_items]

/-! ## Spread attributes -/

theorem spreadStep_handler (S : BCtx V) (ns : Ns) (tag : String) (acc : Start V) (p : String × V)
    (h : handlerName p.1 = true) : spreadStep S ns tag acc p = .ok acc := by
  have : skipName p.1 = true := by unfold skipName; unfold handlerName at h; rw [h, Bool.or_true]
  simp only [spreadStep, this, Bool.or_true, ite_true]; rfl

theorem spreadFold_handlers (S : BCtx V) (ns : Ns) (tag : String) : ∀ (ps : List (String × V)) (acc : Start V),
    ps.foldlM (spreadStep S ns tag) acc =
      (ps.filter fun p => !handlerName p.1).foldlM (spreadStep S ns tag) acc
  | [], _ => rfl
  | p :: ps, acc => by
    have ih := spreadFold_handlers S ns tag ps
    simp only [List.filter_cons]
    cases h : handlerName p.1 with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.foldlM_cons, spreadStep_handler S ns tag acc p h]
      exact ih acc
    | false => simp only [Bool.not_false, ite_true, List.foldlM_cons, ih]

/-- The properties `p` and `q` of each object are the same, in the same order, apart from those with event
    handler names; or both getters of the properties throw the same. -/
def SameProps (p q : V → R V (List (String × V))) : Prop :=
  ∀ v, (p v).map (fun l => l.filter fun a => !handlerName a.1) = (q v).map fun l => l.filter fun a => !handlerName a.1

theorem itemStep_props (S : BCtx V) (p : V → R V (List (String × V))) (hp : SameProps p S.props) (ns : Ns)
    (tag : String) (sp : Bool) (items : List BItem) (sc : Scope V) (acc : Start V) (i : BItem) :
    itemStep (withProps S p) ns tag sp items sc acc i = itemStep S ns tag sp items sc acc i := by
  match i with
  | .spread e =>
    simp only [itemStep, srv_props]
    congr 1
    cases S.srv.eval sc e with
    | error _ => rfl
    | ok o =>
      have h := hp o
      show (p o >>= fun ps => ps.foldlM (spreadStep S ns tag) acc) =
        (S.props o >>= fun ps => ps.foldlM (spreadStep S ns tag) acc)
      cases hx : p o with
      | error a =>
        cases hy : S.props o with
        | error b => rw [hx, hy] at h; cases h; rfl
        | ok b => rw [hx, hy] at h; cases h
      | ok a =>
        cases hy : S.props o with
        | error b => rw [hx, hy] at h; cases h
        | ok b =>
          rw [hx, hy] at h
          simp only [Except.map, Except.ok.injEq] at h
          show a.foldlM _ acc = b.foldlM _ acc
          rw [spreadFold_handlers, h, ← spreadFold_handlers]
  | .bind _ _ => rfl
  | .plain (.attr _ _) | .plain (.classAttr _ _) | .plain (.styleAttr _) | .plain (.classDir _ _)
  | .plain (.styleDir _ _ _) | .plain (.event _ _) => rfl

theorem steps_props (S : BCtx V) (p : V → R V (List (String × V))) (hp : SameProps p S.props) (ns : Ns)
    (tag : String) (sp : Bool) (items : List BItem) (sc : Scope V) : ∀ (is : List BItem) (acc : Start V),
    Pkg11Bindings04.steps (withProps S p) ns tag sp items sc is acc = Pkg11Bindings04.steps S ns tag sp items sc is acc
  | [], _ => rfl
  | i :: is, acc => by
    simp only [Pkg11Bindings04.steps, itemStep_props S p hp]
    congr 1
    funext a
    exact steps_props S p hp ns tag sp items sc is a

/-- **event.spread.server**: give the properties of spread objects whose names are event handler names any
    other values, remove them or add some (`SameProps`): the `body` and the `head`, or the exception, are the
    same, for the whole program. So such a property is omitted whatever its value, a String included, and
    its value is not converted either. -/
theorem spread_server (Rc : Recorder) (P : EProg) (S : BCtx V) (p : V → R V (List (String × V)))
    (hp : SameProps p S.props) (Mk : Markers) (fuel : Nat) (sc : Scope V) (ns : List ENode) :
    esrv Rc P (withProps S p) Mk fuel sc ns = esrv Rc P S Mk fuel sc ns := by
  apply bssr_low
  constructor <;> intro ns tag is sc <;> exact steps_props S p hp _ _ _ _ _ _ _

/-- **event.spread.server**: the output is that for spread objects without these properties. -/
theorem spread_server_removed (R : Recorder) (P : EProg) (S : BCtx V) (Mk : Markers) (fuel : Nat) (sc : Scope V)
    (ns : List ENode) :
    esrv R P (withProps S fun v => (S.props v).map fun l => l.filter fun a => !handlerName a.1) Mk fuel sc ns =
      esrv R P S Mk fuel sc ns := by
  apply spread_server
  intro v
  dsimp only
  cases S.props v <;> simp [Except.map]

end SvelteSSR.Pkg12Events07
