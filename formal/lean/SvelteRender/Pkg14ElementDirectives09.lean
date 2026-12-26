/-
  Annex D.6 (SvelteRender), work package 14-element-directives-09: when, in which order and on which
  hosts actions and attachments run.

  The model is a page: the nodes that a component has rendered (`N`), whose effects hang in the effect
  tree that InstantiateRegularElement (sec-instantiateregularelement), CreateDynamicElement
  (sec-createdynamicelement), InstantiateComponent (sec-instantiatecomponent), the blocks
  (sec-updatebranchslot), ApplyAction (sec-applyaction) and ApplyAttachment (sec-applyattachment)
  build (`N.eff`), and a state with the nodes that are in the document and a log.

  * `mk` instantiates a template, `up` runs its `block` and `render` effects again after a change,
    `destroy` is DestroyEffect of a branch (sec-destroyeffect): the nodes leave the document, then the
    teardowns run;
  * `flush` runs the `user` effects that are due, in the order in which they were created: CreateEffect puts them
    into CollectedEffects (sec-createeffect step 4.a, reactivity.effect.order-update). For a mount this is the
    order of the effect tree (reactivity.effect.order-mount);
  * `mountPage`, `setPage`, `unmountPage` are the operations, and `run` is what the subcommand
    `directive-hosts` runs.

  Expressions are functions of the scope: the model is about evaluations that do not throw. An
  exception of an action or attachment and the calls of `update` are in packages 05 and 07.
-/
import SvelteReactivity.Basic
import SvelteRender.Attrs

namespace SvelteRender.Pkg14ElementDirectives09

open SvelteReactivity (Kind)

/-! ## Templates -/

/-- The targets of `<svelte:window>`, `<svelte:document>` and `<svelte:body>`
    (use.special-elements, attach.special-elements). -/
inductive Target where
  | window
  | document
  | body
deriving DecidableEq, Repr

/-- A `use:` directive (sec-use-directive) or an attach tag (`attach`, sec-attach-tag). `fn` is the
    label of the function that the action reference or the attachment expression evaluates to; `none`
    is a value for which nothing is called (use.nullish, attach.falsy). -/
structure Dir (σ : Type) where
  attach : Bool
  fn : σ → Option String

/-- What a block compares to decide whether a branch stays (sec-updatebranchslot step 1,
    sec-eachitemkey): the number of a branch, the key of an each item or key block, or the tag name of a
    `<svelte:element>`. -/
inductive Key (V : Type) where
  | branch (n : Nat)
  | item (v : V)
  | tag (t : String)
deriving DecidableEq

/-- A template over scopes `σ`:
  * `el first ns tag data dirs c`: an element with its attributes, `class:` and `style:` directives
    (`data`: their result, `SvelteRender.attrsOf`), its actions and attachments and its content. `first`
    is whether the actions and attachments are applied before the content is created, as
    CreateDynamicElement does (sec-createdynamicelement steps 3 and 4), and not after it, as
    InstantiateRegularElement does (sec-instantiateregularelement steps 6 and 7);
  * `special t dirs`: `<svelte:window>`, `<svelte:document>` or `<svelte:body>`;
  * `block sel body`: a block (if, each, key, await, `{@render}`, `<svelte:element>`): the branches that
    it shows, in order, each with its key and scope;
  * `comp props pre effs c`: a component with its `$effect.pre` and top-level `$effect` calls and its
    template (sec-instantiatecomponent). -/
inductive T (V σ : Type) where
  | nil
  | seq (a b : T V σ)
  | text (f : σ → String)
  | el (first : Bool) (ns : Ns) (tag : String) (data : σ → EData V) (dirs : List (Dir σ)) (c : T V σ)
  | special (t : Target) (dirs : List (Dir σ))
  | block (sel : σ → List (Key V × σ)) (body : Key V → T V σ)
  | comp (props : σ → σ) (pre effs : List String) (c : T V σ)

variable {V σ : Type}

/-- `<svelte:element this={tag}>` (sec-createsvelteelement): a block with one branch, whose key is the tag
    name, or without a branch for a nullish tag; the branch creates the element. -/
def T.dyn (tag : σ → Option String) (ns : String → Ns) (name : String → String) (data : σ → EData V)
    (dirs : List (Dir σ)) (c : T V σ) : T V σ :=
  .block (fun s => match tag s with
      | some t => [(.tag t, s)]
      | none => [])
    (fun
      | .tag t => .el true (ns t) (name t) data dirs c
      | _ => .nil)

/-- The DOM that a template denotes in a scope (sec-instantiatefragment). -/
def T.dom : T V σ → σ → List (Tree V)
  | .nil, _ => []
  | .seq a b, s => a.dom s ++ b.dom s
  | .text f, s => [.text (f s)]
  | .el _ ns tag data _ c, s => [.elem ns tag (data s) (c.dom s)]
  | .special _ _, _ => []
  | .block sel body, s => (sel s).flatMap (fun p => (body p.1).dom p.2)
  | .comp props _ _ c, s => c.dom (props s)

/-! ## The page -/

/-- What an effect belongs to: an element, the target of a special element, or a component instance. -/
inductive Host where
  | element
  | target (t : Target)
  | component
deriving DecidableEq, Repr

/-- What the function of a `user` effect is: a call of an action (sec-applyaction step 1.a), of an
    attachment (sec-applyattachment step 3.e.i), or a `$effect` callback (sec-createusereffect). -/
inductive UK where
  | use
  | attach
  | effect
deriving DecidableEq, Repr

/-- A `user` effect that calls something: the instance of the element, special element or component that
    it belongs to, the position of its directive in the start tag (or of its `$effect` in the script), the
    label of the function, and whether it is waiting for its first run. -/
structure User where
  id : Nat
  host : Host
  kind : UK
  pos : Nat
  label : String
  due : Bool
deriving DecidableEq, Repr

/-- An applied directive: `cur` is the value it was applied with (`current` of sec-applyattachment). -/
structure DSt (σ : Type) where
  dir : Dir σ
  pos : Nat
  cur : Option String
  due : Bool

/-- The rendered nodes. Elements, special elements and component instances have an identity; the
    branches of a block are a chain of `item`s in their order in the document. -/
inductive N (V σ : Type) where
  | nil
  | seq (a b : N V σ)
  | text (s : String)
  | el (first : Bool) (id : Nat) (ns : Ns) (tag : String) (d : EData V) (dirs : List (DSt σ)) (c : N V σ)
  | special (id : Nat) (t : Target) (dirs : List (DSt σ))
  | block (items : N V σ)
  | item (k : Key V) (c rest : N V σ)
  | comp (id : Nat) (pre effs : List String) (due : Bool) (c : N V σ)

/-- The chain of the branches of a block. -/
def N.ofList : List (Key V × N V σ) → N V σ
  | [] => .nil
  | (k, c) :: r => .item k c (N.ofList r)

/-- The branches of a chain. -/
def N.list : N V σ → List (Key V × N V σ)
  | .item k c r => (k, c) :: r.list
  | _ => []

/-- The identities of the elements, special elements and components, in document order (the order of
    their start tags). -/
def N.ids : N V σ → List Nat
  | .nil => []
  | .seq a b => a.ids ++ b.ids
  | .text _ => []
  | .el _ id _ _ _ _ c => id :: c.ids
  | .special id _ _ => [id]
  | .block items => items.ids
  | .item _ c r => c.ids ++ r.ids
  | .comp id _ _ _ c => id :: c.ids

/-- What is inside the element or component `x`, at any depth. -/
def N.within (x : Nat) : N V σ → List Nat
  | .nil => []
  | .seq a b => a.within x ++ b.within x
  | .text _ => []
  | .el _ id _ _ _ _ c => if id = x then c.ids else c.within x
  | .special _ _ _ => []
  | .block items => items.within x
  | .item _ c r => c.within x ++ r.within x
  | .comp id _ _ _ c => if id = x then c.ids else c.within x

/-- The elements that `<svelte:element>` rendered. -/
def N.dyns : N V σ → List Nat
  | .nil => []
  | .seq a b => a.dyns ++ b.dyns
  | .text _ => []
  | .el first id _ _ _ _ c => if first then id :: c.dyns else c.dyns
  | .special _ _ _ => []
  | .block items => items.dyns
  | .item _ c r => c.dyns ++ r.dyns
  | .comp _ _ _ _ c => c.dyns

/-- The DOM of the nodes (sec-annex-d-render-dom). -/
def N.dom : N V σ → List (Tree V)
  | .nil => []
  | .seq a b => a.dom ++ b.dom
  | .text s => [.text s]
  | .el _ _ ns tag d _ c => [.elem ns tag d c.dom]
  | .special _ _ _ => []
  | .block items => items.dom
  | .item _ c r => c.dom ++ r.dom
  | .comp _ _ _ _ c => c.dom

/-- The element `x` as it is now: its attributes and its content. -/
def N.find (x : Nat) : N V σ → Option (Tree V)
  | .nil => none
  | .seq a b => (a.find x).or (b.find x)
  | .text _ => none
  | .el _ id ns tag d _ c => if id = x then some (.elem ns tag d c.dom) else c.find x
  | .special _ _ _ => none
  | .block items => items.find x
  | .item _ c r => (c.find x).or (r.find x)
  | .comp _ _ _ _ c => c.find x

/-! ## The effect tree -/

/-- The effects below an effect (sec-reactivity-effect-records): `node k u kids` is an effect of kind `k`,
    which calls `u` if it is a `user` effect of a directive or component, with its [[Children]]. -/
inductive Eff where
  | nil
  | seq (a b : Eff)
  | node (k : Kind) (u : Option User) (kids : Eff)

/-- The `user` effects in tree order (sec-traverseeffecttree). -/
def Eff.runs : Eff → List User
  | .nil => []
  | .seq a b => a.runs ++ b.runs
  | .node _ u kids => u.toList ++ kids.runs

/-- The teardowns of DestroyEffect: those of the children, then that of the effect (sec-destroyeffect,
    sec-destroyeffectchildren). -/
def Eff.tears : Eff → List User
  | .nil => []
  | .seq a b => a.tears ++ b.tears
  | .node _ u kids => kids.tears ++ u.toList

/-- The user effect of a directive, if there is something to call. -/
def DSt.user (id : Nat) (h : Host) (d : DSt σ) : Option User :=
  d.cur.map (⟨id, h, if d.dir.attach then .attach else .use, d.pos, ·, d.due⟩)

/-- The effects of ApplyAction (sec-applyaction step 1: a `user` effect) and of ApplyAttachment
    (sec-applyattachment step 3: a `block` effect, with a `branch` that has the `user` effect if the value
    is truthy). -/
def DSt.eff (id : Nat) (h : Host) (d : DSt σ) : Eff :=
  if d.dir.attach then
    .node .block none (match d.user id h with
      | some u => .node .branch none (.node .user (some u) .nil)
      | none => .nil)
  else .node .user (d.user id h) .nil

/-- The effects of the directives of one start tag, in source order. -/
def dirsEff (id : Nat) (h : Host) : List (DSt σ) → Eff
  | [] => .nil
  | d :: ds => .seq (d.eff id h) (dirsEff id h ds)

/-- The top-level `$effect`s of a component, from position `i` on (sec-instantiatecomponent step 4.c). -/
def effsEff (id : Nat) (due : Bool) : Nat → List String → Eff
  | _, [] => .nil
  | i, l :: ls => .seq (.node .user (some ⟨id, .component, .effect, i, l, due⟩) .nil) (effsEff id due (i + 1) ls)

/-- The effects of the nodes, in the order in which CreateEffect appended them to their parent
    (sec-createeffect): for a regular element those of its content, then those of its directives (steps 6
    and 7 of sec-instantiateregularelement); for `<svelte:element>` the reverse (steps 3 and 4 of
    sec-createdynamicelement); for a component those of its template, then its `$effect`s
    (sec-instantiatecomponent steps 4.b and 4.c); a block is a `block` effect with a `branch` effect for
    each of its branches. -/
def N.eff : N V σ → Eff
  | .nil => .nil
  | .seq a b => .seq a.eff b.eff
  | .text _ => .node .render none .nil
  | .el first id _ _ _ dirs c =>
    if first then .seq (dirsEff id .element dirs) c.eff else .seq c.eff (dirsEff id .element dirs)
  | .special id t dirs => dirsEff id (.target t) dirs
  | .block items => .node .block none items.eff
  | .item _ c r => .seq (.node .branch none c.eff) r.eff
  | .comp id _ effs due c => .seq c.eff (effsEff id due 0 effs)

/-- The calls of the `user` effects of the nodes, in tree order. -/
def N.users (n : N V σ) : List User := n.eff.runs

/-! ## The state -/

/-- What happens: a `$effect.pre` callback of a component runs (sec-createpreeffect), a `user` effect calls
    its function, or the teardown of a `user` effect runs (the `destroy` function of an action, the cleanup
    of an attachment, the teardown of a `$effect`). -/
inductive Ev where
  | pre (id : Nat) (l : String)
  | call (u : User)
  | tear (u : User)
deriving DecidableEq, Repr

/-- A line of the log: what happens, whether the element that it belongs to is in the document at that time
    (for a component: whether it is mounted), and for a call the element with its attributes and content. -/
structure Entry (V : Type) where
  ev : Ev
  live : Bool
  dom : Option (Tree V)

/-- The state: the next identity, the identities of the elements in the document, special elements and
    components that are mounted, the log, and the `user` effects created since the last flush, in the order of
    their creation (CollectedEffects of sec-createeffect), which is the order in which the flush runs them.
    `Pkg14ElementDirectives09Examples.lean` has a change for which this is not the order of the effect tree. -/
structure St (V : Type) where
  next : Nat
  live : List Nat
  log : List (Entry V)
  created : List User

/-- The nodes `n` have been created and are inserted into the document. -/
def insert (n : N V σ) (S : St V) : St V :=
  { S with live := n.ids ++ S.live, created := S.created ++ n.users }

/-- DestroyEffect of a branch with the nodes `n` (sec-destroyeffect): the nodes are removed from the
    document (step 1), then the teardowns of the effects that have run are called. -/
def destroy (S : St V) (n : N V σ) : St V :=
  let live := S.live.filter (fun x => !n.ids.contains x)
  { S with live := live,
           log := S.log ++ (n.eff.tears.filter (fun u => !u.due)).map
             (fun u => ⟨.tear u, live.contains u.id, none⟩) }

/-- Performs `f` for each member of a list, in order. -/
def mapS {α β γ : Type} (f : α → γ → β × γ) : List α → γ → List β × γ
  | [], S => ([], S)
  | a :: as, S =>
    let r := f a S
    let q := mapS f as r.2
    (r.1 :: q.1, q.2)

/-- The directives of a new element: each has the value of its expression and is due. -/
def mkDirs (s : σ) (i : Nat) : List (Dir σ) → List (DSt σ)
  | [] => []
  | d :: ds => ⟨d, i, d.fn s, true⟩ :: mkDirs s (i + 1) ds

/-- Instantiates a template in a scope (sec-instantiatefragment). A component runs its `$effect.pre`
    callbacks before its template is instantiated (sec-instantiatecomponent step 4.a). -/
def mk : T V σ → σ → St V → N V σ × St V
  | .nil, _, S => (.nil, S)
  | .seq a b, s, S =>
    let x := mk a s S
    let y := mk b s x.2
    (.seq x.1 y.1, y.2)
  | .text f, s, S => (.text (f s), S)
  | .el first ns tag data dirs c, s, S =>
    let x := mk c s { S with next := S.next + 1 }
    (.el first S.next ns tag (data s) (mkDirs s 0 dirs) x.1, x.2)
  | .special t dirs, s, S => (.special S.next t (mkDirs s 0 dirs), { S with next := S.next + 1 })
  | .block sel body, s, S =>
    let x := mapS (fun (p : Key V × σ) S =>
      let r := mk (body p.1) p.2 S
      ((p.1, r.1), r.2)) (sel s) S
    (.block (N.ofList x.1), x.2)
  | .comp props pre effs c, s, S =>
    let x := mk c (props s) { S with
      next := S.next + 1
      log := S.log ++ pre.map (fun l => ⟨.pre S.next l, false, none⟩) }
    (.comp S.next pre effs true x.1, x.2)

/-! ## Changes -/

section
variable [DecidableEq V]

/-- The first branch with the key `k`, and the others. -/
def takeKey (k : Key V) : List (Key V × N V σ) → Option (N V σ × List (Key V × N V σ))
  | [] => none
  | (k', c) :: r => if k' = k then some (c, r) else (takeKey k r).map (fun q => (q.1, (k', c) :: q.2))

/-- For the branches that a block shows now, the nodes of the branch with the same key, if there is one, and
    the branches that are left (sec-updatebranchslot, sec-createeachblock step 3.d). -/
def plan : List (Key V × σ) → List (Key V × N V σ) →
    List (Key V × σ × Option (N V σ)) × List (Key V × N V σ)
  | [], old => ([], old)
  | (k, s) :: ks, old =>
    match takeKey k old with
    | some (c, old') => let r := plan ks old'; ((k, s, some c) :: r.1, r.2)
    | none => let r := plan ks old; ((k, s, none) :: r.1, r.2)

/-- The attachment expression is evaluated again: with another value the attachment is applied again
    (sec-applyattachment steps 3.b to 3.e). An action is not (use.not-reapplied). -/
def upDir (s : σ) (d : DSt σ) : DSt σ :=
  if d.dir.attach ∧ d.dir.fn s ≠ d.cur then { d with cur := d.dir.fn s, due := true } else d

/-- The cleanups that the new values of the attachment expressions of a host cause (sec-applyattachment step
    3.d), while the host is in the document. -/
def upTears (s : σ) (id : Nat) (h : Host) (live : List Nat) (ds : List (DSt σ)) : List (Entry V) :=
  ((ds.filter (fun d => d.dir.attach && d.dir.fn s != d.cur && !d.due)).filterMap (DSt.user id h)).map
    (fun u => ⟨.tear u, live.contains u.id, none⟩)

/-- The `user` effects that the new values of the attachment expressions of a host create. -/
def upUsers (s : σ) (id : Nat) (h : Host) (ds : List (DSt σ)) : List User :=
  ((ds.filter (fun d => d.dir.attach && d.dir.fn s != d.cur)).map (upDir s)).filterMap (DSt.user id h)

/-- The state after the attachment expressions of a host have been evaluated again. -/
def upHost (s : σ) (id : Nat) (h : Host) (ds : List (DSt σ)) (S : St V) : St V :=
  { S with log := S.log ++ upTears s id h S.live ds, created := S.created ++ upUsers s id h ds }

/-- Runs the `block` and `render` effects of the nodes in the new scope, in tree order (sec-processbatch).
    A block first creates its new branches, then destroys the ones that it does not show any more, and then
    the effects inside those that stay run. -/
def up : T V σ → σ → N V σ → St V → N V σ × St V
  | .seq a b, s, .seq x y, S =>
    let r := up a s x S
    let q := up b s y r.2
    (.seq r.1 q.1, q.2)
  | .text f, s, .text _, S => (.text (f s), S)
  | .el _ _ _ data _ c, s, .el first id ns tag _ ds x, S =>
    if first then
      let r := up c s x (upHost s id .element ds S)
      (.el first id ns tag (data s) (ds.map (upDir s)) r.1, r.2)
    else
      let r := up c s x S
      (.el first id ns tag (data s) (ds.map (upDir s)) r.1, upHost s id .element ds r.2)
  | .special _ _, s, .special id t ds, S =>
    (.special id t (ds.map (upDir s)), upHost s id (.target t) ds S)
  | .block sel body, s, .block items, S =>
    let pl := plan (sel s) items.list
    let r1 := mapS (fun (p : Key V × σ × Option (N V σ)) S => match p.2.2 with
      | some c => ((p.1, p.2.1, c, false), S)
      | none =>
        let r := mk (body p.1) p.2.1 S
        ((p.1, p.2.1, r.1, true), insert r.1 r.2)) pl.1 S
    let S2 := (pl.2.map (·.2)).foldl destroy r1.2
    let r3 := mapS (fun (p : Key V × σ × N V σ × Bool) S =>
      if p.2.2.2 then ((p.1, p.2.2.1), S)
      else
        let r := up (body p.1) p.2.1 p.2.2.1 S
        ((p.1, r.1), r.2)) r1.1 S2
    (.block (N.ofList r3.1), r3.2)
  | .comp props _ _ c, s, .comp id pre effs due x, S =>
    let r := up c (props s) x S
    (.comp id pre effs due r.1, r.2)
  | _, _, n, S => (n, S)

/-! ## The operations -/

/-- The page: its nodes and its state. -/
structure Page (V σ : Type) where
  n : N V σ
  st : St V

/-- No `user` effect is due any more. -/
def N.settle : N V σ → N V σ
  | .nil => .nil
  | .seq a b => .seq a.settle b.settle
  | .text s => .text s
  | .el first id ns tag d dirs c => .el first id ns tag d (dirs.map ({ · with due := false })) c.settle
  | .special id t dirs => .special id t (dirs.map ({ · with due := false }))
  | .block items => .block items.settle
  | .item k c r => .item k c.settle r.settle
  | .comp id pre effs _ c => .comp id pre effs false c.settle

/-- The call of a `user` effect, with its element as it is on the page `p`. -/
def callEntry (p : Page V σ) (u : User) : Entry V := ⟨.call u, p.st.live.contains u.id, p.n.find u.id⟩

/-- The `user` effects that were created since the last flush run, in the order of their creation
    (sec-runusereffects, reactivity.effect.order-update). -/
def flush (p : Page V σ) : Page V σ :=
  ⟨p.n.settle, { p.st with
    log := p.st.log ++ p.st.created.map (callEntry p)
    created := [] }⟩

/-- The page after a template has been instantiated and inserted, before the flush. -/
def builtPage (t : T V σ) (s : σ) : Page V σ :=
  let r := mk t s ⟨0, [], [], []⟩
  ⟨r.1, insert r.1 r.2⟩

/-- Mounts a template: instantiates it, inserts its nodes, and flushes (sec-mount). -/
def mountPage (t : T V σ) (s : σ) : Page V σ := flush (builtPage t s)

/-- The page after the `block` and `render` effects have run in the scope `s`, before the `user` effects. -/
def changedPage (t : T V σ) (s : σ) (p : Page V σ) : Page V σ :=
  let r := up t s p.n p.st
  ⟨r.1, r.2⟩

/-- The state changes, so that the scope becomes `s`: the `block` and `render` effects run, then the `user`
    effects (sec-processbatch). -/
def setPage (t : T V σ) (s : σ) (p : Page V σ) : Page V σ := flush (changedPage t s p)

/-- The component is unmounted (sec-unmount). -/
def unmountPage (p : Page V σ) : Page V σ := ⟨.nil, destroy p.st p.n⟩

/-- **The life of a page**: the pages after the mount and after each change of the scope. This is what the
    subcommand `directive-hosts` runs. -/
def run (t : T V σ) (s : σ) (ss : List σ) : Page V σ := ss.foldl (fun p s => setPage t s p) (mountPage t s)

end

end SvelteRender.Pkg14ElementDirectives09
