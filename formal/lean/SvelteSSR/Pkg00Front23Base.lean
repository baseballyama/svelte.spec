/-
  Annex D.7 (SvelteSSR), work package 00-front-23: names, handlers and nodes for the machine for whole components
  (conformance.runtime.client, conformance.profile.hydration).

  The machine of package 00-front-11 uses these definitions for elements in the three namespaces, for `{@html}`, for
  handlers of any event, and for the special elements that have no DOM element at their place:

  * a tree of DOM nodes in which `<svelte:head>`, `<svelte:window>`, `<svelte:document>` and `<svelte:body>` are
    elements with special names stands for the children of the target (`liveL`) and the contents of the
    `<svelte:head>` elements (`piecesL`); no DOM element has such a name;
  * the server output of an `{@html}` tag is a node that is written verbatim, and stands for the nodes that the HTML
    parser makes of it (`htmlNodes`);
  * `dispatch` says which handlers an event calls, and in what order.
-/
import SvelteSSR.Pkg00Front28Parse
import SvelteRender.Pkg14ElementDirectives03
import SvelteRender.Pkg12Events02
import SvelteSSR.Pkg14ElementDirectives10Css

namespace SvelteSSR.Pkg00Front23

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## Elements -/

/-- The name of an element with its namespace (sec-namespaces, sec-elementnamespace). -/
structure EName where
  ns : Ns
  name : String
deriving DecidableEq, Repr, Inhabited

instance : Coe String EName := ⟨fun s => ⟨.html, s⟩⟩

/-- The name of `<svelte:head>` in a tree of nodes. No DOM element has a `<` in its name. -/
def headTag : String := "<head>"

/-- The special elements that only listen to events (sec-svelte-window, sec-svelte-document, sec-svelte-body). -/
def globalTags : List String := ["<window>", "<document>", "<body>"]

/-- Whether the name is one of a special element without a DOM element at its place. -/
def special (n : Str) : Bool := n = headTag.toList || (globalTags.map String.toList).contains n

/-! ## The nodes of an HTML tag -/

/-- The container of an `{@html}` tag that is not sole (steps 2.g and 2.h of sec-renderhtmltag): a `template`, `svg` or `math` element. -/
def container : Ns → Pkg00Front28.Key
  | .html => (.html, "template".toList)
  | .svg => (.svg, "svg".toList)
  | .mathml => (.mathml, "math".toList)

/-- The nodes that `{@html}` inserts for the String `v` in a fragment of the namespace `ns` (sec-renderhtmltag, html-tag.insert,
    html-tag.namespace): the HTML parser reads it as the content of the container. An element that ends foreign content, such as `p`,
    is an HTML element among the others (sec-html-tag-foreign-content). For a sole tag see `Pkg00Front28.htmlFine`. -/
def htmlNodes (ns : Ns) (v : Str) : List (DNode Unit) := Pkg00Front28.parseIn (container ns) v

/-- The server output of an `{@html}` tag: its value, verbatim (html-tag.server), after a character that stands for the
    namespace. -/
def rawNode (ns : Ns) (v : Str) : DNode Unit := .raw ((match ns with | .html => 'h' | .svg => 's' | .mathml => 'm') :: v)

/-- The nodes of the server output of an `{@html}` tag, or with `x = false` its text. -/
def rawLive (x : Bool) : Str → List (DNode Unit)
  | [] => []
  | c :: v => if x then htmlNodes (if c = 'h' then .html else if c = 's' then .svg else .mathml) v else [.raw v]

/-! ## The documents that a tree stands for -/

mutual
/-- The nodes at the place of a node: none for `<svelte:head>`, and none for the other special elements, which have no content. The
    markup of an `{@html}` tag is, with `x`, the nodes that the parser makes of it, and otherwise verbatim. -/
def liveN (x : Bool) : DNode Unit → List (DNode Unit)
  | .element ns n as ls cs =>
    if n = headTag.toList then [] else if special n then liveL x cs else [.element ns n as ls (liveL x cs)]
  | .text d => [.text d]
  | .comment d => [.comment d]
  | .raw h => rawLive x h

/-- `liveN` of each node, in order: the children of the target (svelte-head.client.insert, svelte-head.server,
    svelte-window.server). -/
def liveL (x : Bool) : List (DNode Unit) → List (DNode Unit)
  | [] => []
  | n :: ns => liveN x n ++ liveL x ns
end

mutual
/-- The contents of the `<svelte:head>` elements in a node, each as a list, in document order; the content of an element inside
    another one comes after it (svelte-head.hoisted). -/
def piecesN (x : Bool) : DNode Unit → List (List (DNode Unit))
  | .element _ n _ _ cs =>
    if n = headTag.toList then liveL x cs :: piecesL x cs else piecesL x cs
  | _ => []

/-- `piecesN` of each node, in order. -/
def piecesL (x : Bool) : List (DNode Unit) → List (List (DNode Unit))
  | [] => []
  | n :: ns => piecesN x n ++ piecesL x ns
end

theorem liveL_append (x : Bool) (a b : List (DNode Unit)) : liveL x (a ++ b) = liveL x a ++ liveL x b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [liveL, ih]

theorem headL_append (x : Bool) (a b : List (DNode Unit)) : piecesL x (a ++ b) = piecesL x a ++ piecesL x b := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [piecesL, ih]

theorem live_comments (x : Bool) (ms : List Str) : liveL x (ms.map .comment) = ms.map .comment := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [liveL, liveN, ih]

theorem head_comments (x : Bool) (ms : List Str) : piecesL x (ms.map .comment) = [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [piecesL, piecesN, ih]

theorem live_raw (ns : Ns) (v : Str) : liveN true (rawNode ns v) = htmlNodes ns v := by
  cases ns <;> simp [liveN, rawNode, rawLive]

theorem head_raw (x : Bool) (ns : Ns) (v : Str) : piecesN x (rawNode ns v) = [] := by
  simp [piecesN, rawNode]

/-! ## Equality of nodes -/

mutual
/-- Equality of nodes. -/
def eqN : (a b : DNode Unit) → Decidable (a = b)
  | .text a, .text b => if h : a = b then isTrue (by rw [h]) else isFalse (by simp [h])
  | .comment a, .comment b => if h : a = b then isTrue (by rw [h]) else isFalse (by simp [h])
  | .raw a, .raw b => if h : a = b then isTrue (by rw [h]) else isFalse (by simp [h])
  | .element ns n as ls cs, .element ns' n' as' ls' cs' =>
    if h : ns = ns' ∧ n = n' ∧ as = as' ∧ ls = ls' then
      match eqL cs cs' with
      | isTrue h' => isTrue (by rw [h.1, h.2.1, h.2.2.1, h.2.2.2, h'])
      | isFalse h' => isFalse (by simp [h'])
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .text _, .comment _ | .text _, .raw _ | .text _, .element .. | .comment _, .text _ | .comment _, .raw _
  | .comment _, .element .. | .raw _, .text _ | .raw _, .comment _ | .raw _, .element .. | .element .., .text _
  | .element .., .comment _ | .element .., .raw _ => isFalse (by simp)

/-- Equality of lists of nodes. -/
def eqL : (a b : List (DNode Unit)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | a :: as, b :: bs => match eqN a b, eqL as bs with
    | isTrue h, isTrue h' => isTrue (by rw [h, h'])
    | isFalse h, _ => isFalse (by simp [h])
    | _, isFalse h => isFalse (by simp [h])
end

instance : DecidableEq (DNode Unit) := eqN

/-- Claim the nodes `xs`, or nothing if they are not there. -/
def claimNodes : List (DNode Unit) → List (DNode Unit) → Option (List (DNode Unit))
  | [], ns => some ns
  | x :: xs, n :: ns => if x = n then claimNodes xs ns else none
  | _ :: _, [] => none

theorem claimNodes_ok : ∀ xs rest : List (DNode Unit), claimNodes xs (xs ++ rest) = some rest
  | [], _ => rfl
  | x :: xs, rest => by simp [claimNodes, claimNodes_ok xs rest]

/-! ## The content of `document.head` as the server writes it -/

/-- The contents of the `<svelte:head>` elements in the nodes of `document.head`: each starts with the comment `m` and ends
    before the next one. What is before the first one is left out. -/
def splitHeads (m : Str) : List (DNode Unit) → List (List (DNode Unit))
  | [] => []
  | .comment d :: ns => if d = m then go [.comment d] ns else splitHeads m ns
  | _ :: ns => splitHeads m ns
where
  /-- The content that starts with `cur`, and those after it. -/
  go (cur : List (DNode Unit)) : List (DNode Unit) → List (List (DNode Unit))
    | [] => [cur]
    | .comment d :: ns => if d = m then cur :: go [.comment d] ns else go (cur ++ [.comment d]) ns
    | n :: ns => go (cur ++ [n]) ns

/-! ## Trees without special elements -/

theorem safe_plain {n : Str} (h : safeName n = true) : special n = false := by
  have h := nameOK_of_safeName n h
  cases hs : special n with
  | false => rfl
  | true =>
    simp only [special, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, globalTags, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem elem_plain {c : Ctx} {ns : Ns} {n : Str} (h : elemOK c ns n = true) : special n = false := by
  have hs : ∀ m ∈ svgNames, special m = false := by decide
  have hm : ∀ m ∈ mathNames, special m = false := by decide
  cases c <;> cases ns <;> simp only [elemOK, Bool.false_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  · exact safe_plain h
  · subst h; decide
  · subst h; decide
  · exact hs _ h
  · exact hm _ h

mutual
/-- What can be written as HTML has no special element. -/
theorem wf_liveN : ∀ (c : Ctx) (x : Bool) (n : DNode Unit), wfNode c n = true → liveN x n = [n] ∧ piecesN x n = []
  | _, _, .text _, _ => ⟨rfl, rfl⟩
  | _, _, .comment _, _ => ⟨rfl, rfl⟩
  | _, _, .raw _, h => by simp [wfNode] at h
  | c, x, .element ns n as ls cs, h => by
    simp only [wfNode, Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, h1⟩, -⟩, h2⟩ := h
    have p1 := elem_plain h1
    have p3 : n ≠ headTag.toList := by rintro rfl; revert p1; decide
    have hk : liveL x cs = cs ∧ piecesL x cs = [] := by
      split at h2
      · have : cs = [] := by simpa using h2
        subst this; exact ⟨rfl, rfl⟩
      · split at h2
        · match cs, h2 with
          | [], _ => exact ⟨rfl, rfl⟩
          | [.text d], _ => exact ⟨rfl, rfl⟩
        · exact wf_liveL _ x cs h2
    simp [liveN, piecesN, p1, p3, hk.1, hk.2]

theorem wf_liveL : ∀ (c : Ctx) (x : Bool) (ns : List (DNode Unit)), wfList c ns = true → liveL x ns = ns ∧ piecesL x ns = []
  | _, _, [], _ => ⟨rfl, rfl⟩
  | c, x, n :: ns, h => by
    simp only [wfList, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := wf_liveN c x n h.1.1
    obtain ⟨g1, g2⟩ := wf_liveL c x ns h.1.2
    simp [liveL, piecesL, h1, h2, g1, g2]
end

/-! ## Handlers of events -/

/-- A handler of an element: the event type, whether it is called in the capture phase (sec-eventattributetarget), and its
    function. -/
structure Hnd (α : Type) where
  type : String
  cap : Bool
  fn : α
deriving Repr, Inhabited, DecidableEq

/-- An element with its handlers, and its ancestors, from the inside out. -/
abbrev Row (α : Type) := List (EName × List (Hnd α))

mutual
/-- The elements in the nodes that an `{@html}` tag inserts: they have no handlers, and events on them reach the ancestors. -/
def rowsN {α : Type} (up : Row α) : DNode Unit → List (Row α)
  | .element ns n _ _ cs => ((⟨ns, String.ofList n⟩, []) :: up) :: rowsL ((⟨ns, String.ofList n⟩, []) :: up) cs
  | _ => []

/-- `rowsN` of each node. -/
def rowsL {α : Type} (up : Row α) : List (DNode Unit) → List (Row α)
  | [] => []
  | n :: ns => rowsN up n ++ rowsL up ns
end

/-- Where an event is dispatched: on the element number `i` of the target in document order, or on `document.body`, `document`
    or `window`. -/
inductive Target where
  | el (i : Nat)
  | body
  | document
  | window
deriving Repr, Inhabited, DecidableEq

/-- An event as other code dispatches it: `target.dispatchEvent(new Event(type, { bubbles }))`. -/
structure Event where
  on : Target
  type : String
  bubbles : Bool
deriving Repr, Inhabited, DecidableEq

/-- The element is a DOM element of the target: neither it nor an ancestor is a special element. -/
def Row.inTarget {α : Type} (r : Row α) : Bool := r.all fun x => !special x.1.name.toList

/-- The handlers of the special elements with a name, in document order (svelte-window.event). -/
def globalsOf {α : Type} (n : String) (rows : List (Row α)) : List (Hnd α) :=
  rows.flatMap fun r => match r with
    | x :: _ => if x.1.name = n then x.2 else []
    | [] => []

/-- The event path (https://dom.spec.whatwg.org/#event-path): the handlers of the target and of what is around it, from the
    inside out. The mount target is in the `body` element. -/
def pathOf {α : Type} (t : Target) (rows : List (Row α)) : List (List (Hnd α)) :=
  match t with
  | .el i => match (rows.filter Row.inTarget)[i]? with
    | some r => r.map (·.2) ++ [globalsOf "<body>" rows, globalsOf "<document>" rows, globalsOf "<window>" rows]
    | none => []
  | .body => [globalsOf "<body>" rows, globalsOf "<document>" rows, globalsOf "<window>" rows]
  | .document => [globalsOf "<document>" rows, globalsOf "<window>" rows]
  | .window => [globalsOf "<window>" rows]

/-- The functions of the handlers of a node for a type and a phase. -/
def fnsAt {α : Type} (type : String) (cap : Bool) (hs : List (Hnd α)) : List α :=
  (hs.filter fun h => h.type == type && h.cap == cap).map (·.fn)

/-- Whether the handlers of the bubble phase on the target itself run for an event that does not bubble: not if the event reaches
    them only by delegation (event.delegate.bubbles-only). -/
def direct (e : Event) : Bool := match e.on with
  | .el _ => !Pkg12Events02.isDelegatedEventType e.type
  | _ => true

/-- **The handlers that an event calls, in order**: in the capture phase from the window inwards (event.attr.capture,
    event.delegate.capture-first), then from the target outwards (event.delegate.path-order, event.attach.direct), or only on
    the target if the event does not bubble. -/
def dispatch {α : Type} (e : Event) (rows : List (Row α)) : List α :=
  (pathOf e.on rows).reverse.flatMap (fnsAt e.type true) ++
    (if e.bubbles then pathOf e.on rows else if direct e then (pathOf e.on rows).take 1 else []).flatMap (fnsAt e.type false)

/-! ## Words and declarations of attributes -/

/-- A part of a class String with the space before it. -/
def spaced (s : String) : String := if s = "" then "" else " " ++ s

/-- The String without its first character, or nothing for the empty String. -/
def unspaced (s : String) : Option String := match s.toList with
  | [] => none
  | _ :: cs => some (String.ofList cs)

theorem unspaced_ofList (cs : List Char) : unspaced (String.ofList cs) = match cs with
    | [] => none
    | _ :: cs => some (String.ofList cs) := by
  cases cs <;> simp [unspaced]

/-- One step of ClassTokenSet (sec-classtokenset step 3) for the String of the classes with the digit `1` or `0` before it,
    which says whether the directive is on. -/
def wordOf (n : String) (s : String) : String := match s.toList with
  | c :: cs => String.ofList (Pkg14ElementDirectives03.wordStep cs (n, c == '1'))
  | [] => ""

/-- The declarations of a `style` attribute that no directive names, as text (sec-styledeclarations step 3). -/
def keptOf (reserved : List String) (s : String) : String :=
  String.ofList (Pkg14ElementDirectives10.semis (Pkg14ElementDirectives10.kept s.toList reserved))

/-- The declaration of a `style:` directive as text, or nothing if its value is absent (sec-styledeclarations steps 4 and 5). -/
def declOfDir (n : String) (imp : Bool) (v : String) : String :=
  if v = "" then "" else String.ofList (Pkg14ElementDirectives10.semis [Pkg14ElementDirectives10.dirText (n, v, imp)])

end SvelteSSR.Pkg00Front23
