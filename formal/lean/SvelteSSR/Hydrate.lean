/-
  Annex D.7 (SvelteSSR): hydration (sec-annex-d-ssr-hydrate).

  `hydrate` follows sec-hydrate and sec-hydrateroot: it finds the start marker of the root among
  the children of the target, evaluates the template as on the client, and claims the
  server-rendered nodes in document order (`claimList`): a text run claims a text node and
  repairs its data (hydrate.text.repair), an element claims an element and repairs its
  attributes (hydrate.attribute.repair, attr.runtime.hydration-src) and receives the listeners of
  the client (api.hydrate.interactive), a block claims the content of the branch that the server
  rendered or, when the client selects another branch or another number of items, removes the
  server content and renders its own (if.hydrate.mismatch, each.hydrate.mismatch,
  each.hydrate.count). A structural difference that is not repaired is a hydration mismatch
  (sec-hydration-mismatch), after which `hydrate` recovers by mounting (api.hydrate.mismatch-recover)
  or fails (api.hydrate.mismatch-no-recover).
-/
import SvelteSSR.Template

namespace SvelteSSR

/-- What hydration does to the DOM, in order: claim a node, set the data of a claimed text, set
    or remove an attribute of a claimed element, create a text node, create the content of a
    block, remove server-rendered nodes (sec-hydration-repairs). -/
inductive HAction where
  | claim
  | setText
  | setAttr
  | removeAttr
  | createText (s : Str)
  | createBlock
  | remove (count : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- Why claiming failed: a hydration mismatch (sec-hydration-mismatch), or a block whose server
    content has another number of items than the client (each.hydrate.count), which the block
    repairs. -/
inductive HFail where
  | mismatch
  | count
deriving Repr, BEq, DecidableEq, Inhabited

/-- Attributes whose server value hydration keeps (attr.runtime.hydration-src): `src`, `srcset`,
    and `href` of a `link` element. -/
def keepsServerValue (el : Str) (name : Str) : Bool :=
  name == "src".toList || name == "srcset".toList || (el == "link".toList && name == "href".toList)

/-- Sets an attribute of a list of attributes (hydrate.attribute.repair). -/
def setAttrIn (as : List (Str × Str)) (k v : Str) : List (Str × Str) :=
  as.map (fun a => if a.1 = k then (k, v) else a)

/-- Removes an attribute from a list of attributes (hydrate.attribute.repair). -/
def removeAttrIn (as : List (Str × Str)) (k : Str) : List (Str × Str) :=
  as.filter (fun a => a.1 != k)

/-- Applies the client value `o` of the attribute `k` (`none`: absent) to the attributes `sv`
    of a claimed element named `el` (hydrate.attribute.repair): an attribute of
    `keepsServerValue` keeps its server state (attr.runtime.hydration-src); otherwise a value that
    differs from the server value, or that the server did not render, is set, and an absent
    attribute that the server rendered is removed. An attribute whose client value equals the
    server value is not set again (Annex E). -/
def repairStep (el : Str) (sv : List (Str × Str)) (k : Str) (o : Option Str) :
    List (Str × Str) × List HAction :=
  if keepsServerValue el k then (sv, [])
  else match o, sv.lookup k with
    | some v, some v' => if v' = v then (sv, []) else (setAttrIn sv k v, [.setAttr])
    | some v, none => (sv ++ [(k, v)], [.setAttr])
    | none, some _ => (removeAttrIn sv k, [.removeAttr])
    | none, none => (sv, [])

/-- The attributes of a claimed element after hydration (hydrate.attribute.repair): `repairStep`
    for each attribute of the client, in order. An attribute that the server rendered and that
    the client does not render at all is kept (sec-hydration-repairs, Annex E). -/
def repairAttrs (el : Str) :
    List (Str × Str) → List (Str × Option Str) → List (Str × Str) × List HAction
  | sv, [] => (sv, [])
  | sv, (k, o) :: rest =>
    let r := repairStep el sv k o
    let r2 := repairAttrs el r.1 rest
    (r2.1, r.2 ++ r2.2)

/-- Whether a comment data is a marker of the model that starts a block or the root (`[`, `[0`,
    `[1`, `[!`; sec-annex-d-ssr-markers). -/
def isOpen (m : Str) : Bool := m.head? == some '['

/-- Whether a node is a comment that starts a block or the root (sec-annex-d-ssr-markers). -/
def isOpenMarker {L : Type} : DNode L → Bool
  | .comment m => isOpen m
  | _ => false

/-- The number of nodes up to and including the `]` that closes the current block (`depth`
    blocks deep), and the nodes after it, or none: the server content of a block that hydration
    removes (if.hydrate.mismatch, each.hydrate.mismatch, sec-annex-d-ssr-markers). -/
def skipBlock {L : Type} : Nat → List (DNode L) → Option (Nat × List (DNode L))
  | _, [] => none
  | d, n :: rest =>
    if n.isComment && isOpenMarker n then
      (skipBlock (d + 1) rest).map (fun (k, r) => (k + 1, r))
    else match n, d with
      | .comment [']'], 0 => some (0, rest)
      | .comment [']'], d + 1 => (skipBlock d rest).map (fun (k, r) => (k + 1, r))
      | _, d => (skipBlock d rest).map (fun (k, r) => (k + 1, r))

/-- Whether a list of nodes does not start with the end marker `]` of a block
    (sec-annex-d-ssr-markers). -/
def notClose {L : Type} : List (DNode L) → Bool
  | .comment [']'] :: _ => false
  | _ => true

/-- Hydrated nodes, the nodes not yet claimed, and the actions performed (sec-hydrateroot). -/
abbrev HOut (L : Type) := List (DNode L) × List (DNode L) × List HAction

section Claim

variable {L : Type}

mutual
/-- Claims the server-rendered nodes of an evaluated node (sec-hydrateroot step 2,
    sec-hydration-repairs):

    * a text claims a text node and sets its data when it differs (hydrate.text.repair); when
      the next node is not a text, a text node with the client value is created (the server
      writes no text node for an empty run);
    * an element claims an element, whose name it keeps (the static parts are not compared,
      sec-hydration-repairs, Annex E), claims all its children, repairs its attributes
      (`repairAttrs`) and receives the client listeners (api.hydrate.interactive);
    * a block claims its opening marker when it is the client's, then its items and its `]`;
      when the server opened the block with another opening marker (another branch,
      if.hydrate.mismatch, each.hydrate.mismatch) or rendered another number of items
      (each.hydrate.count), the server content is removed up to the matching `]` and the client
      content is created;
    * anything else is a hydration mismatch (sec-hydration-mismatch). -/
def claimNode : R L → List (DNode L) → Except HFail (HOut L)
  | .text s, .text t :: rest =>
    if t = s then .ok ([.text t], rest, [.claim]) else .ok ([.text s], rest, [.claim, .setText])
  | .text s, rest => .ok ([.text s], rest, [.createText s])
  | .element _ as ls cs, .element n' as' _ cs' :: rest =>
    match claimList cs cs' with
    | .error e => .error e
    | .ok (kids, left, log) =>
      if left.isEmpty then
        .ok ([.element n' (repairAttrs n' as' as).1 ls kids], rest,
          .claim :: (repairAttrs n' as' as).2 ++ log)
      else .error .mismatch
  | .element _ _ _ _, _ => .error .mismatch
  | .block m items, .comment m' :: rest =>
    let fresh : Except HFail (HOut L) :=
      match skipBlock 0 rest with
      | some (k, rest') =>
        .ok (.comment m' :: domItems items ++ [.comment closeM], rest', [.claim, .remove k, .createBlock])
      | none => .error .mismatch
    if m' = m then
      match claimItems items rest with
      | .ok (kids, .comment [']'] :: rest', log) =>
        .ok (.comment m' :: kids ++ [.comment closeM], rest', .claim :: log ++ [.claim])
      | .ok _ => fresh
      | .error .count => fresh
      | .error .mismatch => .error .mismatch
    else if isOpen m' then fresh
    else .error .mismatch
  | .block _ _, _ => .error .mismatch

/-- Claims the server-rendered nodes of a list of evaluated nodes, in document order
    (sec-hydrateroot step 2). -/
def claimList : List (R L) → List (DNode L) → Except HFail (HOut L)
  | [], ns => .ok ([], ns, [])
  | r :: rs, ns =>
    match claimNode r ns with
    | .error e => .error e
    | .ok (a, ns1, l1) =>
      match claimList rs ns1 with
      | .error e => .error e
      | .ok (b, ns2, l2) => .ok (a ++ b, ns2, l1 ++ l2)

/-- Claims the items of a block: each item's content followed by `|`; the server running out of
    items before the client, or having more, is a `count` failure (each.hydrate.count). -/
def claimItems : List (List (R L)) → List (DNode L) → Except HFail (HOut L)
  | [], ns => if notClose ns then .error .count else .ok ([], ns, [])
  | it :: its, ns =>
    if notClose ns then
      match claimList it ns with
      | .error e => .error e
      | .ok (a, .comment ['|'] :: ns2, l1) =>
        match claimItems its ns2 with
        | .error e => .error e
        | .ok (b, ns3, l2) => .ok (a ++ .comment sepM :: b, ns3, l1 ++ .claim :: l2)
      | .ok _ => .error .count
    else .error .count
end

end Claim

/-- An error of `hydrate` (sec-hydrate): an exception of user code (api.hydrate.user-exception),
    or the runtime error `hydration_failed` (api.hydrate.mismatch-no-recover,
    api.hydrate.no-output-no-recover). -/
inductive HError (V : Type) where
  | user (v : V)
  | hydrationFailed

/-- The outcome of `hydrate` (sec-hydrate): the hydrated children of the target with the actions
    performed; or, after a failed hydration with `recover`, the children of the target mounted
    afresh, with the runtime warnings emitted (`hydration_mismatch`, hydrate.mismatch.warning);
    or an error. -/
inductive Outcome (V : Type) where
  | hydrated (dom : List (DNode (Listener V))) (log : List HAction)
  | recovered (dom : List (DNode (Listener V))) (warnings : List String)
  | failed (error : HError V) (warnings : List String)

/-- The children of the target before the start marker of the root, and after it (step 2 of
    sec-hydrate). -/
def findStart {L : Type} : List (DNode L) → Option (List (DNode L) × List (DNode L))
  | [] => none
  | .comment ['['] :: rest => some ([], rest)
  | n :: rest => (findStart rest).map (fun (b, a) => (n :: b, a))

section Hydrate

variable {V S : Type} (O : SsrOracle V S)

/-- Steps 7-9 of sec-hydrate: with `recover`, the target is emptied and the component mounted
    (an exception of mount is thrown by `hydrate`); without, `hydration_failed`. -/
def recoverOrFail (σ : S) (ts : List T) (recover : Bool) (warnings : List String) : Outcome V :=
  if recover then
    match mount O σ ts with
    | .ok dom => .recovered dom warnings
    | .error v => .failed (.user v) warnings
  else .failed .hydrationFailed warnings

/-- `hydrate` (sec-hydrate, sec-hydrateroot) of the fragment `ts` in scope `σ` over the
    children `target` of the target element. -/
def hydrate (σ : S) (ts : List T) (target : List (DNode (Listener V))) (recover : Bool) :
    Outcome V :=
  match findStart target with
  | none => recoverOrFail O σ ts recover []
  | some (before, after) =>
    match evalList O true σ ts with
    | .error _ => recoverOrFail O σ ts recover []
    | .ok rs =>
      match claimList rs after with
      | .ok (kids, .comment [']'] :: rest, log) =>
        .hydrated (before ++ .comment openM :: kids ++ .comment closeM :: rest) log
      | _ => recoverOrFail O σ ts recover ["hydration_mismatch"]

end Hydrate

end SvelteSSR
