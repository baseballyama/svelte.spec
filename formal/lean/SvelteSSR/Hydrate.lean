/-
  Annex D.7 (SvelteSSR): hydration over the core language of SvelteRender
  (sec-annex-d-ssr-hydrate).

  `hydrate` follows sec-hydrate and sec-hydrateroot: it finds the start marker of the root among
  the children of the target, instantiates the fragment as the client does (`SvelteRender.mount`)
  in the context in which the server evaluates it (`SCtx.srv`: an `#await` block sees a thenable
  as pending, await.hydrate.pending), and claims the server-rendered nodes in document order
  (`claimList`), following the instance:

  * a text claims a text node and sets its data when it differs (hydrate.text.repair), or is
    created when the next node is not a text (the server writes no text node for an empty run);
  * an element claims an element, keeps its name (the static parts are not compared,
    sec-hydration-repairs), claims all its children, repairs its attributes (`repairAttrs`,
    hydrate.attribute.repair, attr.runtime.hydration-src) and receives the client's listeners
    (api.hydrate.interactive);
  * the special elements (`svelte:window`, `svelte:document`, `svelte:body`, `svelte:head`) claim
    nothing in the body; the content of `svelte:head` claims its head block wherever it is among
    the children of the head, and is created after them when there is none (`claimHeads`,
    svelte-head.hydrate, svelte-head.hydrate.missing);
  * an `{@html}` tag keeps the server-rendered nodes (hydrate.html.kept);
  * a block claims its content when the server opened it with the marker of the client's branch,
    and otherwise removes the server content and creates the client's (if.hydrate.mismatch,
    each.hydrate.mismatch, await.hydrate.mismatch); an each block claims the items that both
    rendered and creates or removes the others (each.hydrate.count);
  * anything else is a hydration mismatch (sec-hydration-mismatch), after which `hydrate`
    recovers by mounting (api.hydrate.mismatch-recover) or fails
    (api.hydrate.mismatch-no-recover).
-/
import SvelteSSR.ServerProofs

namespace SvelteSSR

open SvelteCore SvelteRender

variable {V : Type}

/-- What hydration does to the DOM, in order (sec-hydration-repairs): claim a node, set the data
    of a claimed text, set or remove an attribute of a claimed element, create a text node,
    create the content of a block, remove server-rendered nodes. -/
inductive HAction where
  | claim
  | setText
  | setAttr
  | removeAttr
  | createText (s : Str)
  | createBlock
  | remove (count : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- The actions that adopt the server-rendered DOM unchanged (api.hydrate.adopt): claiming a node,
    and creating an empty text node, which the server cannot write (markup.expression-tag.server). -/
def HAction.adopting : HAction → Bool
  | .claim => true
  | .createText [] => true
  | _ => false

/-- A hydration mismatch (sec-hydration-mismatch). -/
inductive HFail where
  | mismatch
deriving Repr, BEq, DecidableEq, Inhabited

/-- Hydrated nodes, the nodes not yet claimed, and the actions performed (sec-hydrateroot). -/
abbrev HOut (L : Type) := List (DNode L) × List (DNode L) × List HAction

/-! ## Attributes -/

/-- Attributes whose server value hydration keeps (attr.runtime.hydration-src): `src`, `srcset`,
    and `href` of a `link` element. -/
def keepsServerValue (el : Str) (name : Str) : Bool :=
  name == "src".toList || name == "srcset".toList || (el == "link".toList && name == "href".toList)

/-- Sets the attribute `k` to `v` (hydrate.attribute.repair): every attribute named `k` gets the
    value, or the attribute is added when there is none. -/
def setAttrIn (as : List (Str × Str)) (k v : Str) : List (Str × Str) :=
  if as.any (fun a => a.1 == k) then as.map (fun a => if a.1 = k then (k, v) else a)
  else as ++ [(k, v)]

/-- Applies the client attributes to the attributes `sv` of a claimed element named `el`
    (hydrate.attribute.repair): an attribute of `keepsServerValue` keeps its server state
    (attr.runtime.hydration-src); an attribute whose client value the server rendered is not set
    again (Annex E); otherwise the client value is set. -/
def setAll (el : Str) : List (Str × Str) → List (Str × Str) → List (Str × Str) × List HAction
  | sv, [] => (sv, [])
  | sv, (k, v) :: rest =>
    if keepsServerValue el k || decide ((k, v) ∈ sv) then setAll el sv rest
    else
      let r := setAll el (setAttrIn sv k v) rest
      (r.1, .setAttr :: r.2)

/-- Whether hydration keeps a server attribute of a claimed element named `el` whose client
    attributes are `cl` (hydrate.attribute.repair): it is one of `keepsServerValue`, or the client
    renders an attribute of that name. An attribute that the client does not render, nullish
    included, is removed (whether one that the client does not render at all is removed is
    implementation-defined, sec-hydration-repairs). -/
def keepAttr (el : Str) (cl : List (Str × Str)) (a : Str × Str) : Bool :=
  keepsServerValue el a.1 || cl.any (fun c => c.1 == a.1)

/-- The attributes of a claimed element after hydration, with the actions performed
    (hydrate.attribute.repair): the client values are set (`setAll`), then the attributes that
    the client does not render are removed. -/
def repairAttrs (el : Str) (sv cl : List (Str × Str)) : List (Str × Str) × List HAction :=
  let r := setAll el sv cl
  (r.1.filter (keepAttr el cl), r.2 ++ (r.1.filter (fun a => !keepAttr el cl a)).map (fun _ => .removeAttr))

/-! ## Blocks -/

section blocks
variable (M : Markers) {L : Type}

/-- The number of nodes up to and including the end marker of the current block (`depth` blocks
    deep), and the nodes after it, or none: the server content of a block that hydration removes
    (if.hydrate.mismatch, each.hydrate.mismatch, sec-annex-d-ssr-markers). -/
def skipBlock : Nat → List (DNode L) → Option (Nat × List (DNode L))
  | _, [] => none
  | d, .comment m :: rest =>
    if M.isOpen m then (skipBlock (d + 1) rest).map (fun r => (r.1 + 1, r.2))
    else if m = M.close then
      match d with
      | 0 => some (1, rest)
      | d + 1 => (skipBlock d rest).map (fun r => (r.1 + 1, r.2))
    else (skipBlock d rest).map (fun r => (r.1 + 1, r.2))
  | d, _ :: rest => (skipBlock d rest).map (fun r => (r.1 + 1, r.2))

/-- Whether a list of nodes starts with the end marker of a block (sec-annex-d-ssr-markers). -/
def startsClose : List (DNode L) → Bool
  | .comment c :: _ => decide (c = M.close)
  | _ => false

/-- Hydrates a block of branch `b` whose content claims with `cl` and is `fresh` when created
    (sec-blocks-hydration): when the server opened the block with the marker of `b`, its content
    is claimed and must be followed by the item and end markers; when it opened it with another
    opening marker, the server content is removed up to the matching end marker and the client
    content is created (if.hydrate.mismatch, each.hydrate.mismatch, await.hydrate.mismatch);
    anything else is a hydration mismatch. -/
def blockWith (b : Branch) (cl : List (DNode L) → Except HFail (HOut L)) (fresh : List (DNode L)) :
    List (DNode L) → Except HFail (HOut L)
  | .comment m :: rest =>
    if m = M.opening b then
      match cl rest with
      | .ok (kids, .comment s :: .comment c :: rest', log) =>
        if s = M.sep ∧ c = M.close then
          .ok (.comment m :: kids ++ [.comment s, .comment c], rest', .claim :: log ++ [.claim, .claim])
        else .error .mismatch
      | .ok _ => .error .mismatch
      | .error e => .error e
    else if M.isOpen m then
      match skipBlock M 0 rest with
      | some (k, rest') =>
        .ok (.comment (M.opening b) :: fresh ++ [.comment M.sep, .comment M.close], rest',
          [.remove (k + 1), .createBlock])
      | none => .error .mismatch
    else .error .mismatch
  | _ => .error .mismatch

end blocks

/-- The DOM that the client creates for instances (sec-annex-d-ssr-hydrate): their view, without
    the special elements. -/
def freshOf (c : List (Inst V)) : List (DNode (Lis V)) := dStripL (domOfL (Inst.viewL c))

/-! ## Claiming -/

section claim
variable (M : Markers)

mutual
/-- Claims the server-rendered nodes of an instance (sec-hydrateroot step 2,
    sec-hydration-repairs, sec-blocks-hydration); see the file header. -/
def claimNode : Inst V → List (DNode (Lis V)) → Except HFail (HOut (Lis V))
  | .text _ s, .text t :: rest =>
    if t = s.toList then .ok ([.text t], rest, [.claim])
    else .ok ([.text s.toList], rest, [.claim, .setText])
  | .text _ s, ns0 => .ok ([.text s.toList], ns0, [.createText s.toList])
  | .raw _ _ _, .comment m :: rest =>
    if m = M.opening .html then
      match skipBlock M 0 rest with
      | some (k, rest') => .ok (.comment m :: rest.take k, rest', [.claim])
      | none => .error .mismatch
    else .error .mismatch
  | .raw _ _ _, _ => .error .mismatch
  | .elem _ _ tag d cs, ns0 =>
    if isSpecialTag tag then .ok ([], ns0, [])
    else match ns0 with
      | .element ns' n' as' _ cs' :: rest =>
        match claimList cs cs' with
        | .ok (kids, [], log) =>
          .ok ([.element ns' n' (repairAttrs n' as' (dAttrs d)).1 d.listeners kids], rest,
            .claim :: (repairAttrs n' as' (dAttrs d)).2 ++ log)
        | .ok _ => .error .mismatch
        | .error e => .error e
      | _ => .error .mismatch
  | .none, ns0 => .ok ([], ns0, [])
  | .ifb t c, ns0 => blockWith M (if t then .ifT else .ifF) (claimList c) (freshOf c) ns0
  | .each items fbOn fb, ns0 =>
    if fbOn then blockWith M .eachElse (claimList fb) (freshOf fb) ns0
    else match ns0 with
      | .comment m :: rest =>
        if m = M.opening .each then
          match claimItems items rest with
          | .ok (kids, .comment c :: rest', log) =>
            if c = M.close then .ok (.comment m :: kids ++ [.comment c], rest', .claim :: log ++ [.claim])
            else .error .mismatch
          | .ok _ => .error .mismatch
          | .error e => .error e
        else if M.isOpen m then
          match skipBlock M 0 rest with
          | some (k, rest') =>
            .ok (.comment (M.opening .each) :: freshOf items ++ [.comment M.close], rest',
              [.remove (k + 1), .createBlock])
          | none => .error .mismatch
        else .error .mismatch
      | _ => .error .mismatch
  | .item _ c, ns0 => claimList c ns0
  | .key _ c, ns0 => blockWith M .key (claimList c) (freshOf c) ns0
  | .await b c, ns0 => blockWith M (Branch.ofAwait b) (claimList c) (freshOf c) ns0
  | .call _ c, ns0 => blockWith M .call (claimList c) (freshOf c) ns0
  | .comp c, ns0 => blockWith M .comp (claimList c) (freshOf c) ns0
  | .dyn t c, ns0 => blockWith M (if t.isSome then .dynSome else .dynNone) (claimList c) (freshOf c) ns0
  | .boundary f c, ns0 =>
    blockWith M (if f.isSome then .boundaryFailed else .boundary) (claimList c) (freshOf c) ns0

/-- Claims the server-rendered nodes of instances, in document order (sec-hydrateroot step 2). -/
def claimList : List (Inst V) → List (DNode (Lis V)) → Except HFail (HOut (Lis V))
  | [], ns0 => .ok ([], ns0, [])
  | x :: xs, ns0 =>
    match claimNode x ns0 with
    | .error e => .error e
    | .ok (a, ns1, l1) =>
      match claimList xs ns1 with
      | .error e => .error e
      | .ok (b, ns2, l2) => .ok (a ++ b, ns2, l1 ++ l2)

/-- Claims the items of an each block, up to its end marker (each.hydrate.count): each item
    claims its content and the item marker; when the server rendered fewer items, the remaining
    items are created; when it rendered more, the remaining server items are removed. -/
def claimItems : List (Inst V) → List (DNode (Lis V)) → Except HFail (HOut (Lis V))
  | [], ns0 =>
    if startsClose M ns0 then .ok ([], ns0, [])
    else match skipBlock M 0 ns0 with
      | some (k, rest') => .ok ([], .comment M.close :: rest', [.remove (k - 1)])
      | none => .error .mismatch
  | it :: its, ns0 =>
    if startsClose M ns0 then .ok (freshOf (it :: its), ns0, [.createBlock])
    else match claimNode it ns0 with
      | .ok (a, .comment s :: ns2, l1) =>
        if s = M.sep then
          match claimItems its ns2 with
          | .ok (b, ns3, l2) => .ok (a ++ .comment s :: b, ns3, l1 ++ .claim :: l2)
          | .error e => .error e
        else .error .mismatch
      | .ok _ => .error .mismatch
      | .error e => .error e
end

end claim

/-! ## Head -/

mutual
/-- The contents of the `svelte:head` elements of an instance, in document order
    (svelte-head.hydrate, sec-annex-d-ssr-hydrate). -/
def Inst.heads : Inst V → List (List (Inst V))
  | .elem _ _ t _ cs => (if t = "svelte:head" then [cs] else []) ++ Inst.headsL cs
  | .ifb _ c => Inst.headsL c
  | .each items _ fb => Inst.headsL items ++ Inst.headsL fb
  | .item _ c => Inst.headsL c
  | .key _ c => Inst.headsL c
  | .await _ c => Inst.headsL c
  | .call _ c => Inst.headsL c
  | .comp c => Inst.headsL c
  | .dyn _ c => Inst.headsL c
  | .boundary _ c => Inst.headsL c
  | _ => []

/-- `Inst.heads` of instances, in order (sec-annex-d-ssr-hydrate). -/
def Inst.headsL : List (Inst V) → List (List (Inst V))
  | [] => []
  | x :: xs => Inst.heads x ++ Inst.headsL xs
end

/-- The children of `document.head` before the first head marker, and after it
    (svelte-head.hydrate): the head block of a `svelte:head` is looked for among all the children
    of the head, which may contain other nodes, such as the page's own `meta` elements. -/
def findHead (M : Markers) {L : Type} : List (DNode L) → Option (List (DNode L) × List (DNode L))
  | [] => none
  | n :: rest =>
    match n with
    | .comment m =>
      if m = M.opening .head then some ([], rest)
      else (findHead M rest).map (fun r => (n :: r.1, r.2))
    | _ => (findHead M rest).map (fun r => (n :: r.1, r.2))

/-- Claims the server-rendered head content of each `svelte:head` element in turn
    (svelte-head.hydrate): the content claims the first head block that follows the previously
    claimed one, whatever nodes come before it; a difference inside it is a hydration mismatch
    (sec-hydration-mismatch). When there is no such head block, the content is created after the
    nodes that the head contains, without failing (svelte-head.hydrate.missing,
    svelte-head.client.insert). The result is the head nodes that hydration keeps, in order, the
    nodes created after them, and the actions performed; the hydrated head is the first followed
    by the second. -/
def claimHeads (M : Markers) :
    List (List (Inst V)) → List (DNode (Lis V)) → Except HFail (HOut (Lis V))
  | [], hs => .ok (hs, [], [])
  | c :: cs, hs =>
    match findHead M hs with
    | some (pre, post) =>
      match blockWith M .head (claimList M c) (freshOf c) (.comment (M.opening .head) :: post) with
      | .ok (a, hs', l) =>
        match claimHeads M cs hs' with
        | .ok (k, n, l2) => .ok (pre ++ a ++ k, n, l ++ l2)
        | .error e => .error e
      | .error e => .error e
    | none =>
      match claimHeads M cs hs with
      | .ok (k, n, l2) => .ok (k, blk1 M .head (freshOf c) ++ n, .createBlock :: l2)
      | .error e => .error e

/-! ## `hydrate` -/

/-- An error of `hydrate` (sec-hydrate): an exception of user code (api.hydrate.user-exception),
    a construct outside the model, or the runtime error `hydration_failed`
    (api.hydrate.mismatch-no-recover, api.hydrate.no-output-no-recover). -/
inductive HError (V : Type) where
  | user (v : V)
  | model (msg : String)
  | hydrationFailed

/-- The outcome of `hydrate` (sec-hydrate): the instance with the hydrated children of the target
    and of the head and the actions performed; or, after a failed hydration with `recover`, the
    instance mounted afresh with its body and head DOM and the runtime warnings emitted
    (`hydration_mismatch`, hydrate.mismatch.warning); or an error. -/
inductive Outcome (V : Type) where
  | hydrated (is : List (Inst V)) (body head : List (DNode (Lis V))) (log : List HAction)
  | recovered (is : List (Inst V)) (body head : List (DNode (Lis V))) (warnings : List String)
  | failed (error : HError V) (warnings : List String)

/-- The children of the target before the start marker of the root, and after it (step 2 of
    sec-hydrate). -/
def findStart (M : Markers) {L : Type} : List (DNode L) → Option (List (DNode L) × List (DNode L))
  | [] => none
  | n :: rest =>
    match n with
    | .comment m =>
      if m = M.opening .root then some ([], rest)
      else (findStart M rest).map (fun r => (n :: r.1, r.2))
    | _ => (findStart M rest).map (fun r => (n :: r.1, r.2))

section hydrate
variable (P : Prog) (S : SCtx V) (M : Markers) (g fuel : Nat) (sc : Scope V) (ns : List RNode)

/-- Steps 7-9 of sec-hydrate: with `recover`, the target is emptied and the component mounted
    in the client's context (api.hydrate.mismatch-recover, api.hydrate.user-exception);
    without, `hydration_failed` (api.hydrate.mismatch-no-recover,
    api.hydrate.user-exception-no-recover). -/
def recoverOrFail (recover : Bool) (warnings : List String) : Outcome V :=
  if recover then
    match mount P S.toRCtx g fuel [] sc ns with
    | .ok is => .recovered is (freshOf is) (domOfL (headL (Inst.viewL is))) warnings
    | .error (.js v) => .failed (.user v) warnings
    | .error (.model m) => .failed (.model m) warnings
  else .failed .hydrationFailed warnings

/-- `hydrate` (sec-hydrate, sec-hydrateroot) of the fragment `ns` in scope `sc` over the
    children `target` of the target element and the children `head` of `document.head`. -/
def hydrate (target head : List (DNode (Lis V))) (recover : Bool) : Outcome V :=
  match findStart M target with
  | none => recoverOrFail P S g fuel sc ns recover []
  | some (before, after) =>
    match mount P S.srv g fuel [] sc ns with
    | .error (.model m) => .failed (.model m) []
    | .error (.js _) => recoverOrFail P S g fuel sc ns recover []
    | .ok is =>
      match claimList M is after with
      | .ok (kids, .comment c :: rest, log) =>
        if c = M.close then
          match claimHeads M (Inst.headsL is) head with
          | .ok (kept, created, hlog) =>
            .hydrated is (before ++ .comment (M.opening .root) :: kids ++ .comment c :: rest)
              (kept ++ created) (log ++ hlog)
          | .error _ => recoverOrFail P S g fuel sc ns recover ["hydration_mismatch"]
        else recoverOrFail P S g fuel sc ns recover ["hydration_mismatch"]
      | _ => recoverOrFail P S g fuel sc ns recover ["hydration_mismatch"]

end hydrate

/-! ## Separated text runs -/

/-- Whether a client instance needs the next server node not to be a text node to be claimed
    without ambiguity: an empty text, which has no server node, and an each item, whose content
    ends where the item marker is (sec-annex-d-ssr-hydrate). -/
def needsSep : Inst V → Bool
  | .text _ s => s == ""
  | .item _ _ => true
  | _ => false

mutual
/-- No empty text run is followed by a text node of the server output of its next siblings
    (sec-annex-d-ssr-hydrate): the server writes nothing for an empty text run
    (markup.expression-tag.server), so its text node is created, not claimed. -/
def Inst.tsep (M : Markers) : Inst V → Bool
  | .elem _ _ _ _ cs => Inst.tsepL M cs
  | .ifb _ c => Inst.tsepL M c
  | .each items _ fb => Inst.tsepI M items && Inst.tsepL M fb
  | .item _ c => Inst.tsepL M c
  | .key _ c => Inst.tsepL M c
  | .await _ c => Inst.tsepL M c
  | .call _ c => Inst.tsepL M c
  | .comp c => Inst.tsepL M c
  | .dyn _ c => Inst.tsepL M c
  | .boundary _ c => Inst.tsepL M c
  | _ => true

/-- `Inst.tsep` of each item of an each block (sec-annex-d-ssr-hydrate): the items are separated
    by item markers. -/
def Inst.tsepI (M : Markers) : List (Inst V) → Bool
  | [] => true
  | x :: xs => Inst.tsep M x && Inst.tsepI M xs

/-- `Inst.tsep` of instances and of each instance with its next siblings (sec-annex-d-ssr-hydrate). -/
def Inst.tsepL (M : Markers) : List (Inst V) → Bool
  | [] => true
  | x :: xs => Inst.tsep M x && Inst.tsepL M xs &&
      (!needsSep x || !headIsText (dStripL (srvOfL (L := Lis V) M xs)))
end

end SvelteSSR
