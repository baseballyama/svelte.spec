/-
  Annex D.6 (SvelteRender): the denotational semantics `render` and the operational semantics
  `mount` and `update` of client rendering.

  * `render P C fuel sc ns` is the DOM forest that the fragment `ns` denotes in scope `sc`: what
    InstantiateFragment (sec-instantiatefragment) produces, as a pure function of the scope.
  * `mount P C g fuel p sc ns` instantiates the fragment: it returns the instance tree, the
    block effects with the DOM nodes they own, each node with an identity of generation `g`.
  * `update P C g fuel p sc ns is` runs the block and render effects of an existing instance
    `is` again in a new scope: as the algorithms of chapters 02 and 09-16 describe, it keeps the
    DOM nodes of what stays (text nodes, elements, the branch that is still selected, the items
    whose keys are retained) and updates them, and creates (with generation `g`) and destroys
    the rest.

  Components and snippets are expanded through a recursion bound `fuel`; each level is a
  structural recursion on the core language, parameterized by the function used for the bodies
  of components and snippets (`call`, `callM`, `callU`), so that the proofs are inductions on the
  syntax inside an induction on the bound.

  JavaScript evaluation is the argument `C : RCtx V`. Every expression is evaluated again by an
  update. With the evaluations answered by the effects of the reactivity model (`effCtx`,
  `SvelteRender/Reactive.lean`), each evaluation is the output of the effect that evaluates the
  expression at its last run, so `update` also describes the runtime's fine-grained updates
  (`dom_after_flush`, sec-annex-d-render-reactive).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Attrs

namespace SvelteRender

open SvelteCore

variable {V : Type} (P : Prog) (C : RCtx V)

/-! ## Denotational semantics -/

section render
variable (call : Scope V → List RNode → R V (List (Tree V)))

mutual
/-- The DOM forest of the nodes of a fragment, in source order (markup.fragment.order). -/
def rList (sc : Scope V) : List RNode → R V (List (Tree V))
  | [] => pure []
  | n :: ns => do
    let a ← rNode sc n
    let b ← rList sc ns
    pure (a ++ b)

/-- The DOM forest of one node (sec-instantiatefragment step 2.a). -/
def rNode (sc : Scope V) : RNode → R V (List (Tree V))
  | .text parts => do
    -- markup.expression-tag.stringify: one Text node per text run
    let s ← textRun C sc parts
    pure [.text s]
  | .html e => do
    -- html-tag.insert, html-tag.nullish, html-tag.tostring
    let v ← C.eval sc e
    let s ← C.text v
    pure [.raw s]
  | .element ns tag as cs => do
    -- sec-instantiateregularelement, markup.element.create
    let d ← attrsOf C false sc as
    let s ← fragScope C sc cs
    let kids ← rList s cs
    pure [.elem ns tag d kids]
  | .dynamic ns te as cs => do
    -- sec-createsvelteelement: svelte-element.create, svelte-element.falsy
    let v ← C.eval sc te
    if C.truthy v then
      match C.string? v with
      | some t => do
        -- sec-createdynamicelement: the namespace, the tag name, the attributes as with a spread
        let d ← attrsOf C true sc as
        let s ← fragScope C sc cs
        let kids ← rList s cs
        pure [.elem (creationNs ns t) (normTag (creationNs ns t) t) d kids]
      | none => throw (.model "svelte:element: the tag is not a String")
    else pure []
  | .ifb t c a => do
    -- sec-createifblock: if.select, if.truthiness, if.test-order
    let v ← C.eval sc t
    if C.truthy v then do
      let s ← fragScope C sc c
      rList s c
    else do
      let s ← fragScope C sc a
      rList s a
  | .each coll ctx idx key body fb => do
    -- sec-createeachblock: each.render, each.fallback, each.key.duplicate
    let v ← C.eval sc coll
    let xs ← C.list v
    let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i)
    let keys ← eachKeys C key scs
    if hasDup C.sameValueZero keys then throw (.js C.duplicateKey)
    else if xs.isEmpty then do
      let s ← fragScope C sc fb
      rList s fb
    else do
      let parts ← mapR (fun s0 => do
        let s ← fragScope C s0 body
        rList s body) scs
      pure parts.flatten
  | .key e body => do
    -- sec-createkeyblock: key.initial
    let _ ← C.eval sc e
    let s ← fragScope C sc body
    rList s body
  | .await e pend tp tb cp cb hasCatch => do
    -- sec-createawaitblock: await.non-thenable, await.pending, await.fulfilled, await.rejected,
    -- await.rejected-without-catch, await.missing-clauses
    let v ← C.eval sc e
    let st ← C.awaitState v
    match st with
    | .pending => do
      let s ← fragScope C sc pend
      rList s pend
    | .value w => do
      let bs ← match tp with
        | none => pure []
        | some p => C.bind sc p w
      let s ← fragScope C (valBinds bs ++ sc) tb
      rList s tb
    | .rejected w =>
      if hasCatch then do
        let bs ← match cp with
          | none => pure []
          | some p => C.bind sc p w
        let s ← fragScope C (valBinds bs ++ sc) cb
        rList s cb
      else throw (.js w)
  | .snippet _ _ => pure []
  | .constTag _ _ => pure []
  | .render f args opt =>
    -- sec-render-tag: render.renders, render.optional
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← args.mapM (C.eval sc)
      match P.snip sid with
      | some d => do
        let s ← snippetScope C clo d vs
        call s d.body
      | none => throw (.model "unknown snippet")
    | some (.val v) =>
      if opt && C.nullish v then pure [] else throw (.model "render tag: not a snippet")
    | none => if opt then pure [] else throw (.model "render tag: unknown snippet")
  | .comp name props snips => do
    -- sec-component-instantiation: component.instance.in-place, component.props.live
    let vals ← props.mapM (fun (n, a) => do
      let v ← attrValue C sc a
      pure (n, v))
    match P.comp name with
    | some d => do
      let s ← propScope C sc d vals snips
      call s d.body
    | none => throw (.model "unknown component")
  | .boundary failed cs =>
    -- sec-createboundary: svelte-boundary.content, svelte-boundary.catch.render,
    -- svelte-boundary.failed, svelte-boundary.no-handler
    match (do let s ← fragScope C sc cs; rList s cs) with
    | .ok f => pure f
    | .error (.js e) =>
      match failed with
      | some sid => match P.snip sid with
        | some d => do
          let s ← snippetScope C sc d [e, C.reset]
          call s d.body
        | none => throw (.model "unknown snippet")
      | none => throw (.js e)
    | .error err => throw err
end

end render

/-- `render P C fuel sc ns`: the DOM forest of the fragment `ns` in scope `sc`
    (sec-instantiatefragment), expanding components and snippets at most `fuel` levels deep. -/
def render : Nat → Scope V → List RNode → R V (List (Tree V))
  | 0, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, sc, ns => do
    let s ← fragScope C sc ns
    rList P C (render n) s ns

/-! ## Operational semantics: instantiation -/

section mount
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))

mutual
/-- Instantiate the nodes of a fragment at path `p`, starting at position `i` (sec-annex-d-render-semantics). -/
def mList (p : List Nat) (i : Nat) (sc : Scope V) : List RNode → R V (List (Inst V))
  | [] => pure []
  | n :: ns => do
    let a ← mNode (i :: p) sc n
    let b ← mList p (i + 1) sc ns
    pure (a :: b)

/-- Instantiate one node (the "instantiation of n defined by its construct" of
    sec-instantiatefragment), creating DOM nodes with identities `(g, path)`. -/
def mNode (p : List Nat) (sc : Scope V) : RNode → R V (Inst V)
  | .text parts => do
    let s ← textRun C sc parts
    pure (.text (g, p) s)
  | .html e => do
    let v ← C.eval sc e
    let s ← C.text v
    pure (.raw (g, p) v s)
  | .element ns tag as cs => do
    let d ← attrsOf C false sc as
    let s ← fragScope C sc cs
    let kids ← mList p 0 s cs
    pure (.elem (g, p) ns tag d kids)
  | .dynamic ns te as cs => do
    let v ← C.eval sc te
    if C.truthy v then
      match C.string? v with
      | some t => do
        let d ← attrsOf C true sc as
        let s ← fragScope C sc cs
        let kids ← mList (0 :: p) 0 s cs
        pure (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d kids])
      | none => throw (.model "svelte:element: the tag is not a String")
    else pure (.dyn none [])
  | .ifb t c a => do
    let v ← C.eval sc t
    if C.truthy v then do
      let s ← fragScope C sc c
      let k ← mList p 0 s c
      pure (.ifb true k)
    else do
      let s ← fragScope C sc a
      let k ← mList p 0 s a
      pure (.ifb false k)
  | .each coll ctx idx key body fb => do
    let v ← C.eval sc coll
    let xs ← C.list v
    let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i)
    let keys ← eachKeys C key scs
    if hasDup C.sameValueZero keys then throw (.js C.duplicateKey)
    else if xs.isEmpty then do
      let s ← fragScope C sc fb
      let f ← mList (0 :: p) 0 s fb
      pure (.each [] true f)
    else do
      let items ← mapR (fun (s0, j) => do
        let s ← fragScope C s0 body
        let c ← mList (j :: 1 :: p) 0 s body
        pure (Inst.item ((keys[j]?).getD (C.index j)) c)) (indexed scs 0)
      pure (.each items false [])
  | .key e body => do
    let k ← C.eval sc e
    let s ← fragScope C sc body
    let c ← mList p 0 s body
    pure (.key k c)
  | .await e pend tp tb cp cb hasCatch => do
    let v ← C.eval sc e
    let st ← C.awaitState v
    match st with
    | .pending => do
      let s ← fragScope C sc pend
      let c ← mList p 0 s pend
      pure (.await 0 c)
    | .value w => do
      let bs ← match tp with
        | none => pure []
        | some pat => C.bind sc pat w
      let s ← fragScope C (valBinds bs ++ sc) tb
      let c ← mList p 0 s tb
      pure (.await 1 c)
    | .rejected w =>
      if hasCatch then do
        let bs ← match cp with
          | none => pure []
          | some pat => C.bind sc pat w
        let s ← fragScope C (valBinds bs ++ sc) cb
        let c ← mList p 0 s cb
        pure (.await 2 c)
      else throw (.js w)
  | .snippet _ _ => pure .none
  | .constTag _ _ => pure .none
  | .render f args opt =>
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← args.mapM (C.eval sc)
      match P.snip sid with
      | some d => do
        let s ← snippetScope C clo d vs
        let c ← callM p s d.body
        pure (.call sid c)
      | none => throw (.model "unknown snippet")
    | some (.val v) =>
      if opt && C.nullish v then pure .none else throw (.model "render tag: not a snippet")
    | none => if opt then pure .none else throw (.model "render tag: unknown snippet")
  | .comp name props snips => do
    let vals ← props.mapM (fun (n, a) => do
      let v ← attrValue C sc a
      pure (n, v))
    match P.comp name with
    | some d => do
      let s ← propScope C sc d vals snips
      let c ← callM p s d.body
      pure (.comp c)
    | none => throw (.model "unknown component")
  | .boundary failed cs =>
    match (do let s ← fragScope C sc cs; mList p 0 s cs) with
    | .ok c => pure (.boundary none c)
    | .error (.js e) =>
      match failed with
      | some sid => match P.snip sid with
        | some d => do
          let s ← snippetScope C sc d [e, C.reset]
          let c ← callM (1 :: p) s d.body
          pure (.boundary (some e) c)
        | none => throw (.model "unknown snippet")
      | none => throw (.js e)
    | .error err => throw err
end

end mount

/-- `mount P C g fuel p sc ns`: instantiate the fragment `ns` in scope `sc`
    (sec-instantiatefragment, sec-term-mount), creating its DOM nodes with generation `g` below
    path `p`. -/
def mount (g : Nat) : Nat → List Nat → Scope V → List RNode → R V (List (Inst V))
  | 0, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, p, sc, ns => do
    let s ← fragScope C sc ns
    mList P C g (mount g n) p 0 s ns

/-! ## Operational semantics: updates -/

/-- The content of the item of `items` whose key is SameValueZero to `k`, with its key
    (sec-createeachblock step 3.d.v: "items contains an item whose [[Key]] is SameValueZero to
    key"). -/
def lookupKey (eq : V → V → Bool) (k : V) : List (Inst V) → Option (V × List (Inst V))
  | [] => none
  | .item k' c :: rest => if eq k' k then some (k', c) else lookupKey eq k rest
  | _ :: rest => lookupKey eq k rest

/-- The content of the item at position `j` (an unkeyed each block uses the index as the key,
    sec-eachitemkey, each.unkeyed.positional). -/
def itemAt (j : Nat) (items : List (Inst V)) : Option (V × List (Inst V)) :=
  match items[j]? with
  | some (.item k c) => some (k, c)
  | _ => none

/-- For the item of the new list at position `j` with key `k`, the item of the current instance
    it reuses, if any: by key for a keyed block (each.keyed.reuse), by position for an unkeyed one
    (each.unkeyed.positional). -/
def reuse (keyed : Bool) (items : List (Inst V)) (k : V) (j : Nat) : Option (V × List (Inst V)) :=
  if keyed then lookupKey C.sameValueZero k items else itemAt j items

section update
variable (g : Nat) (callM : List Nat → Scope V → List RNode → R V (List (Inst V)))
  (callU : List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V)))

mutual
/-- Update the instances of the nodes of a fragment (sec-annex-d-render-semantics). -/
def uList (p : List Nat) (i : Nat) (sc : Scope V) :
    List RNode → List (Inst V) → R V (List (Inst V))
  | [], [] => pure []
  | n :: ns, x :: xs => do
    let a ← uNode (i :: p) sc n x
    let b ← uList p (i + 1) sc ns xs
    pure (a :: b)
  | _, _ => throw (.model "instance mismatch")

/-- Run the effects of one node again in scope `sc` (sec-annex-d-render-semantics). -/
def uNode (p : List Nat) (sc : Scope V) : RNode → Inst V → R V (Inst V)
  | .text parts, x => match x with
    | .text id _ => do
      -- markup.expression-tag.update: the Text node is kept, its data set
      let s ← textRun C sc parts
      pure (.text id s)
    | _ => throw (.model "instance mismatch")
  | .html e, x => match x with
    | .raw id v0 _ => do
      -- html-tag.update: the nodes for the previous value are replaced, unless the new value is
      -- strictly equal to it
      let v ← C.eval sc e
      let s ← C.text v
      if C.strictEq v0 v then pure (.raw id v s) else pure (.raw (g, p) v s)
    | _ => throw (.model "instance mismatch")
  | .element ns tag as cs, x => match x with
    | .elem id _ _ _ kids => do
      -- attr.runtime.update, class.update, style.update; the element is kept
      let d ← attrsOf C false sc as
      let s ← fragScope C sc cs
      let kids' ← uList p 0 s cs kids
      pure (.elem id ns tag d kids')
    | _ => throw (.model "instance mismatch")
  | .dynamic ns te as cs, x => match x with
    | .dyn cur c => do
      let v ← C.eval sc te
      if C.truthy v then
        match C.string? v with
        | some t =>
          match cur, c with
          | some t0, [.elem id _ _ _ kids] =>
            if t0 = t then do
              -- svelte-element.tag-same: the element is kept
              let d ← attrsOf C true sc as
              let s ← fragScope C sc cs
              let kids' ← uList (0 :: p) 0 s cs kids
              pure (.dyn (some t) [.elem id (creationNs ns t) (normTag (creationNs ns t) t) d kids'])
            else do
              -- svelte-element.tag-change: a new element
              let d ← attrsOf C true sc as
              let s ← fragScope C sc cs
              let kids' ← mList P C g callM (0 :: p) 0 s cs
              pure (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d kids'])
          | _, _ => do
            -- svelte-element.tag-toggle
            let d ← attrsOf C true sc as
            let s ← fragScope C sc cs
            let kids' ← mList P C g callM (0 :: p) 0 s cs
            pure (.dyn (some t) [.elem (g, 0 :: p) (creationNs ns t) (normTag (creationNs ns t) t) d kids'])
        | none => throw (.model "svelte:element: the tag is not a String")
      else pure (.dyn none [])
    | _ => throw (.model "instance mismatch")
  | .ifb t c a, x => match x with
    | .ifb taken k => do
      let v ← C.eval sc t
      if C.truthy v then do
        let s ← fragScope C sc c
        -- if.update.same-branch / if.update.switch
        if taken then do
          let k' ← uList p 0 s c k
          pure (.ifb true k')
        else do
          let k' ← mList P C g callM p 0 s c
          pure (.ifb true k')
      else do
        let s ← fragScope C sc a
        if taken then do
          let k' ← mList P C g callM p 0 s a
          pure (.ifb false k')
        else do
          let k' ← uList p 0 s a k
          pure (.ifb false k')
    | _ => throw (.model "instance mismatch")
  | .each coll ctx idx key body fb, x => match x with
    | .each items fbOn fbI => do
      let v ← C.eval sc coll
      let xs ← C.list v
      let scs ← (indexed xs 0).mapM (fun (x, i) => itemScope C sc ctx idx x i)
      let keys ← eachKeys C key scs
      if hasDup C.sameValueZero keys then throw (.js C.duplicateKey)
      else if xs.isEmpty then do
        -- each.fallback; the items are removed (each.keyed.remove, each.unkeyed.shrink)
        let s ← fragScope C sc fb
        if fbOn then do
          let f ← uList (0 :: p) 0 s fb fbI
          pure (.each [] true f)
        else do
          let f ← mList P C g callM (0 :: p) 0 s fb
          pure (.each [] true f)
      else do
        -- each.keyed.reuse, each.keyed.value-update, each.keyed.index, each.keyed.insert,
        -- each.keyed.remove, each.keyed.order, each.unkeyed.positional, each.unkeyed.grow,
        -- each.unkeyed.shrink
        let items' ← mapR (fun (s0, j) => do
          let s ← fragScope C s0 body
          let k := (keys[j]?).getD (C.index j)
          match reuse C key.isSome items k j with
          | some (k0, c) => do
            let c' ← uList (j :: 1 :: p) 0 s body c
            pure (Inst.item k0 c')
          | none => do
            let c' ← mList P C g callM (j :: 1 :: p) 0 s body
            pure (Inst.item k c')) (indexed scs 0)
        pure (.each items' false [])
    | _ => throw (.model "instance mismatch")
  | .key e body, x => match x with
    | .key k c => do
      let k' ← C.eval sc e
      let s ← fragScope C sc body
      if C.sameValueZero k k' then do
        -- key.same
        let c' ← uList p 0 s body c
        pure (.key k c')
      else do
        -- key.change
        let c' ← mList P C g callM p 0 s body
        pure (.key k' c')
    | _ => throw (.model "instance mismatch")
  | .await e pend tp tb cp cb hasCatch, x => match x with
    | .await b c => do
      let v ← C.eval sc e
      let st ← C.awaitState v
      match st with
      | .pending => do
        let s ← fragScope C sc pend
        -- await.pending-kept
        if b = 0 then do
          let c' ← uList p 0 s pend c
          pure (.await 0 c')
        else do
          let c' ← mList P C g callM p 0 s pend
          pure (.await 0 c')
      | .value w => do
        let bs ← match tp with
          | none => pure []
          | some pat => C.bind sc pat w
        let s ← fragScope C (valBinds bs ++ sc) tb
        -- await.then-update
        if b = 1 then do
          let c' ← uList p 0 s tb c
          pure (.await 1 c')
        else do
          let c' ← mList P C g callM p 0 s tb
          pure (.await 1 c')
      | .rejected w =>
        if hasCatch then do
          let bs ← match cp with
            | none => pure []
            | some pat => C.bind sc pat w
          let s ← fragScope C (valBinds bs ++ sc) cb
          if b = 2 then do
            let c' ← uList p 0 s cb c
            pure (.await 2 c')
          else do
            let c' ← mList P C g callM p 0 s cb
            pure (.await 2 c')
        else throw (.js w)
    | _ => throw (.model "instance mismatch")
  | .snippet _ _, x => match x with
    | .none => pure .none
    | _ => throw (.model "instance mismatch")
  | .constTag _ _, x => match x with
    | .none => pure .none
    | _ => throw (.model "instance mismatch")
  | .render f args opt, x =>
    match sc.lookup f with
    | some (.snip sid clo) => do
      let vs ← args.mapM (C.eval sc)
      match P.snip sid with
      | some d => do
        let s ← snippetScope C clo d vs
        match x with
        | .call sid0 c =>
          if sid0 = sid then do
            -- render.args-reactive: updated in place
            let c' ← callU p s d.body c
            pure (.call sid c')
          else do
            -- render.callee-change
            let c' ← callM p s d.body
            pure (.call sid c')
        | _ => do
          let c' ← callM p s d.body
          pure (.call sid c')
      | none => throw (.model "unknown snippet")
    | some (.val v) =>
      if opt && C.nullish v then pure .none else throw (.model "render tag: not a snippet")
    | none => if opt then pure .none else throw (.model "render tag: unknown snippet")
  | .comp name props snips, x => match x with
    | .comp c => do
      -- component.props.live: the instance is kept and sees the new values
      let vals ← props.mapM (fun (n, a) => do
        let v ← attrValue C sc a
        pure (n, v))
      match P.comp name with
      | some d => do
        let s ← propScope C sc d vals snips
        let c' ← callU p s d.body c
        pure (.comp c')
      | none => throw (.model "unknown component")
    | _ => throw (.model "instance mismatch")
  | .boundary failed cs, x => match x with
    | .boundary none c =>
      -- svelte-boundary.catch.update
      match (do let s ← fragScope C sc cs; uList p 0 s cs c) with
      | .ok c' => pure (.boundary none c')
      | .error (.js e) =>
        match failed with
        | some sid => match P.snip sid with
          | some d => do
            -- svelte-boundary.remove-content, svelte-boundary.failed
            let s ← snippetScope C sc d [e, C.reset]
            let c' ← callM (1 :: p) s d.body
            pure (.boundary (some e) c')
          | none => throw (.model "unknown snippet")
        -- svelte-boundary.no-handler-update
        | none => throw (.js e)
      | .error err => throw err
    | .boundary (some e0) c =>
      -- the failed snippet stays until reset (svelte-boundary.reset); an exception in it is
      -- handled again (svelte-boundary.failed-effect-error)
      match failed with
      | some sid => match P.snip sid with
        | some d => do
          let s ← snippetScope C sc d [e0, C.reset]
          match callU (1 :: p) s d.body c with
          | .ok c' => pure (.boundary (some e0) c')
          | .error (.js e) => do
            let s' ← snippetScope C sc d [e, C.reset]
            let c' ← callM (1 :: p) s' d.body
            pure (.boundary (some e) c')
          | .error err => throw err
        | none => throw (.model "unknown snippet")
      | none => throw (.model "instance mismatch")
    | _ => throw (.model "instance mismatch")
end

end update

/-- `update P C g fuel p sc ns is`: run the effects of the instance `is` of fragment `ns` again in
    the new scope `sc` (sec-effects, sec-term-flush), creating new DOM nodes with generation
    `g`. -/
def update (g : Nat) : Nat → List Nat → Scope V → List RNode → List (Inst V) → R V (List (Inst V))
  | 0, _, _, _, _ => throw (.model "recursion bound exhausted")
  | n + 1, p, sc, ns, is => do
    let s ← fragScope C sc ns
    uList P C g (mount P C g n) (update g n) p 0 s ns is

end SvelteRender
