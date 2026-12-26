/-
  Annex D.6 (SvelteRender), package 05-derived-effects-08: component trees whose instance scripts create
  effects and whose templates write DOM text, in one update machine (sec-effects-requirements, sec-effect-ordering).

  The update machine of `Rows1016Machine.lean` has user effects without dependencies and no template
  updates; the machine of Annex D.1 has effects with dependencies and no templates. This machine has both:

  * an instance script (`Stmt`) calls `$effect`, `$effect.pre` and `$effect.root`, with functions that read
    sources, log, write sources and create effects in turn, and it calls functions and constructors that do
    the same (`call`);
  * a template (`Tm`) has expressions whose value is written to the DOM (a text or an attribute, by a
    template effect), child components and `{#if}` blocks;
  * `execS` runs a function: a `pre` effect runs at once (sec-createpreeffect), a user effect of an instance
    script is deferred to the end of the initialization (sec-createusereffect step 3), any other one is
    created at once; `instN` is InstantiateComponent and the creation of template content;
  * a flush (`flushN`) processes batches: `travN` is the traversal (sec-traverseeffecttree), `joinN` puts the
    content that it created into the document (step 8 of sec-processbatch), `userN` runs the user effects
    (sec-runusereffects). A dependency is a source with the version that the last run saw, and an effect is
    dirty if a version differs (sec-isdirty).

  A run of a user effect logs the text of the document at that moment, so the log says what an effect sees.

  Simplifications: see spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Basic

namespace SvelteRender.Pkg05DerivedEffects08

/-! ## Sources and expressions -/

/-- A source of the program (sec-reactivity-sources): a value, or the condition of `{#if}` blocks. An effect
    function writes values only (`Stmt.write`); code outside of the tree writes both. -/
inductive Src where
  | val (i : Nat)
  | flag (i : Nat)
deriving DecidableEq, Repr

/-- The sources: [[Value]] and [[Version]] of each (sec-reactivity-sources). -/
structure Store where
  val : Src → Nat
  ver : Src → Nat

/-- Set (sec-set, sec-internalset): the same value is no change; otherwise the source gets the value and a
    new version. -/
def Store.set (S : Store) (s : Src) (v : Nat) : Store :=
  if S.val s = v then S
  else ⟨fun x => if x = s then v else S.val x, fun x => if x = s then S.ver s + 1 else S.ver x⟩

/-- An expression over sources; `cond c a b` is `c ? a : b`, so that what it reads can change
    (effect.deps.dynamic). -/
inductive Exp where
  | lit (n : Nat)
  | get (s : Src)
  | add (a b : Exp)
  | cond (c a b : Exp)
deriving Repr

/-- The value of an expression. -/
def Exp.eval (S : Store) : Exp → Nat
  | .lit n => n
  | .get s => S.val s
  | .add a b => a.eval S + b.eval S
  | .cond c a b => if c.eval S ≠ 0 then a.eval S else b.eval S

/-- The sources that the evaluation of an expression reads (sec-get). -/
def Exp.reads (S : Store) : Exp → List Src
  | .lit _ => []
  | .get s => [s]
  | .add a b => a.reads S ++ b.reads S
  | .cond c a b => c.reads S ++ if c.eval S ≠ 0 then a.reads S else b.reads S

/-! ## Programs -/

/-- A statement of an instance script or of an effect function. `l` is a label for the log.
    * `say l e`: `console.log(l, e)`;
    * `write i e`: `v = untrack(() => e)` for the value `i`; only the function of a user effect writes (in
      other code the statement does nothing in the model, and the command rejects it);
    * `eff pre l fn`: `$effect.pre(fn)` or `$effect(fn)`; `fn` starts with a log of `l` and returns a teardown
      that logs `l`;
    * `root fn`: `$effect.root(fn)`;
    * `call fn`: `f()` or `new C()`, where the function or the constructor has the body `fn`. -/
inductive Stmt where
  | say (l : Nat) (e : Exp)
  | write (i : Nat) (e : Exp)
  | eff (pre : Bool) (l : Nat) (fn : List Stmt)
  | root (fn : List Stmt)
  | call (fn : List Stmt)

/-- A node of a template: an expression that a template effect writes to the DOM (`{e}` or `title={e}`), a
    component with its script and its template, or `{#if flag f}a{:else}b{/if}`. -/
inductive Tm where
  | text (e : Exp)
  | comp (script : List Stmt) (body : List Tm)
  | ifb (f : Nat) (a b : List Tm)

/-! ## The effect tree -/

/-- A place in the tree of the templates: positions in fragments, and branches of blocks. The place of a
    component names its instance. -/
abbrev Path := List Nat

/-- The part of an instance that an event or an effect belongs to: created while the script runs
    (`early`: `$effect.pre`, and what the functions of `$effect.pre` and `$effect.root` create), by the
    template, or deferred to the end of the initialization (`late`: the top-level `$effect`s, and what they
    create). -/
inductive Zone where
  | early
  | tmpl
  | late
deriving DecidableEq, Repr

/-- An instance and one of its parts. -/
structure Tag where
  p : Path
  z : Zone
deriving DecidableEq, Repr

/-- The dependencies of an effect: the sources that its last run read, with their versions when the run
    started (sec-commitdependencies; a write by the run itself is therefore a change,
    effect.self-invalidation). -/
abbrev Deps := List (Src × Nat)

/-- An effect of the tree (sec-reactivity-effect-records), or an instance.
    * `eff t pre l fn ran mark deps kids`: a `pre` or user effect with its function, whether it has run, its
      dependencies and its children. `mark`: during the last user effects, a source that the effect depended
      on was written before the effect ran, so it is scheduled for the next batch although it has seen the
      write (effect.order.rounds.observed-write);
    * `root kids`: an effect of kind `root`;
    * `text p e deps v`: the template effect of an expression of the instance `p`, and the text `v` in the DOM;
    * `inst p early tpl late`: the effects of the instance `p`. In the effect tree they are children of the
      effect that was current, in this order: those that the script created, those of the template, and the
      deferred ones (sec-instantiatecomponent step 4.c);
    * `block p L f a b v on shown kids`: the block effect of an `{#if}` of the instance `p` at `L` with its
      branches, the version of the condition that it saw, the branch that it selected, whether the content of
      the branch is in the document, and the effects of the branch. -/
inductive Node where
  | eff (t : Tag) (pre : Bool) (l : Nat) (fn : List Stmt) (ran mark : Bool) (deps : Deps) (kids : List Node)
  | root (kids : List Node)
  | text (p : Path) (e : Exp) (deps : Deps) (v : Nat)
  | inst (p : Path) (early tpl late : List Node)
  | block (p L : Path) (f : Nat) (a b : List Tm) (v : Nat) (on shown : Bool) (kids : List Node)

/-- An event of the log: the function of a `pre` effect starts; the function of a user effect starts, with
    the text of the document at that moment; `console.log`; a teardown function; a template effect writes a
    value to the DOM. -/
inductive Ev where
  | pre (t : Tag) (l : Nat)
  | user (t : Tag) (l : Nat) (doc : List Nat)
  | say (t : Tag) (l v : Nat)
  | stop (t : Tag) (l : Nat)
  | text (p : Path) (v : Nat)
deriving DecidableEq, Repr

/-- The part of the tree that an event belongs to. -/
def Ev.tag : Ev → Tag
  | .pre t _ | .user t _ _ | .say t _ _ | .stop t _ => t
  | .text p _ => ⟨p, .tmpl⟩

/-- Whether an event is the start of the function of a user effect. -/
def Ev.isUser : Ev → Bool
  | .user .. => true
  | _ => false

/-! ## Functions -/

/-- The dependencies of a run that started with the store `S` and read `rd`. -/
def snap (S : Store) (rd : List Src) : Deps := rd.map fun s => (s, S.ver s)

/-- IsDirty for an effect that has run (sec-isdirty): a dependency has another version. -/
def stale (S : Store) (deps : Deps) : Bool := deps.any fun d => S.ver d.1 != d.2

/-- Where code runs: the instance and part that new effects belong to, whether it is code of an instance
    script during the initialization (outside of any effect function), and whether it may write. -/
structure Cx where
  t : Tag
  init : Bool
  w : Bool

/-- The result of code: the store, the events, the sources read for the running effect, the effects created
    at once (children of the current effect), and the deferred ones ([[DeferredEffects]]). -/
structure Out where
  S : Store
  evs : List Ev
  rd : List Src
  kids : List Node
  defs : List Node

mutual
/-- One statement (sec-effects-runtime-client). `$effect.pre` creates the effect and runs its function
    before it returns (sec-createpreeffect); what the function reads are dependencies of the new effect
    only. `$effect` defers the effect during the initialization (sec-createusereffect step 3), and creates it
    without running it otherwise (step 4). `$effect.root` runs its function at once. A call runs the body of
    the function in the same context. -/
def execS (cx : Cx) : Stmt → Store → Out
  | .say l e, S => ⟨S, [.say cx.t l (e.eval S)], e.reads S, [], []⟩
  | .write i e, S => ⟨if cx.w then S.set (.val i) (e.eval S) else S, [], [], [], []⟩
  | .eff true l fn, S =>
    let r := execL ⟨cx.t, false, false⟩ fn S
    ⟨S, .pre cx.t l :: r.evs, [], [.eff cx.t true l fn true false (snap S r.rd) r.kids], []⟩
  | .eff false l fn, S =>
    if cx.init then ⟨S, [], [], [], [.eff ⟨cx.t.p, .late⟩ false l fn false false [] []]⟩
    else ⟨S, [], [], [.eff cx.t false l fn false false [] []], []⟩
  | .root fn, S =>
    let r := execL ⟨cx.t, false, cx.w⟩ fn S
    ⟨r.S, r.evs, [], [.root r.kids], []⟩
  | .call fn, S => execL cx fn S

/-- Statements one after the other. -/
def execL (cx : Cx) : List Stmt → Store → Out
  | [], S => ⟨S, [], [], [], []⟩
  | s :: ss, S =>
    let x := execS cx s S
    let y := execL cx ss x.S
    ⟨y.S, x.evs ++ y.evs, x.rd ++ y.rd, x.kids ++ y.kids, x.defs ++ y.defs⟩
end

/-! ## Creation -/

/-- The branch that the condition selects. -/
def sel (S : Store) (f : Nat) : Bool := S.val (.flag f) != 0

/-- The place of the content of a branch. -/
def arm (L : Path) (on : Bool) : Path := L ++ [if on then 0 else 1]

mutual
/-- The creation of a template node of the instance `p` at `L`, while the sources are `S`: the events and the
    effects. An expression is evaluated and its value is in the new DOM. A component is instantiated
    (sec-instantiatecomponent): its script, its template, then its deferred effects are created, which do
    not run. A block effect runs at once and creates the content of its branch (sec-updatebranchslot step 3),
    which is not in the document yet. -/
def instN (S : Store) (p : Path) : Path → Tm → List Ev × Node
  | _, .text e => ([.text p (e.eval S)], .text p e (snap S (e.reads S)) (e.eval S))
  | L, .comp script body =>
    let r := execL ⟨⟨L, .early⟩, true, false⟩ script S
    let b := instL S L L 0 body
    (r.evs ++ b.1, .inst L r.kids b.2 r.defs)
  | L, .ifb f a b =>
    let x := if sel S f then instL S p (arm L true) 0 a else instL S p (arm L false) 0 b
    (x.1, .block p L f a b (S.ver (.flag f)) (sel S f) false x.2)

/-- The nodes of a fragment at `L` from position `i` (sec-instantiatefragment). -/
def instL (S : Store) (p L : Path) (i : Nat) : List Tm → List Ev × List Node
  | [] => ([], [])
  | t :: ts =>
    let x := instN S p (L ++ [i]) t
    let y := instL S p L (i + 1) ts
    (x.1 ++ y.1, x.2 :: y.2)
end

/-- The content of the branch `on` of a block at `L`. -/
def instB (S : Store) (p L : Path) (a b : List Tm) (on : Bool) : List Ev × List Node :=
  if on then instL S p (arm L true) 0 a else instL S p (arm L false) 0 b

/-! ## Destruction -/

mutual
/-- DestroyEffect (sec-destroyeffect): the children first, then the teardown function if the effect has run.
    An effect root is detached and not destroyed (effect.root.independent); the model forgets it. -/
def stopN : Node → List Ev
  | .eff t _ l _ ran _ _ kids => stopL kids ++ (if ran then [.stop t l] else [])
  | .root _ => []
  | .text .. => []
  | .inst _ a b c => stopL a ++ stopL b ++ stopL c
  | .block _ _ _ _ _ _ _ _ kids => stopL kids

/-- `stopN` of the children, in order (sec-destroyeffectchildren). -/
def stopL : List Node → List Ev
  | [] => []
  | n :: ns => stopN n ++ stopL ns
end

/-! ## The traversal -/

mutual
/-- TraverseEffectTree (sec-traverseeffecttree): the dirty effects of the kinds `pre`, `render` and `block`
    run in tree order. A `pre` effect: its children are destroyed, its teardown is called, its function runs
    (sec-runeffect). A template effect writes the new value. A block effect keeps its branch if the condition
    still selects it, and otherwise creates the content of the other branch and destroys the old one
    (sec-updatebranchslot). A user effect waits. A `pre` function writes nothing in the model, so the sources
    do not change. -/
def travN (S : Store) : Node → List Ev × Node
  | .eff t true l fn ran mark deps kids =>
    if stale S deps then
      let r := execL ⟨t, false, false⟩ fn S
      (stopL kids ++ .stop t l :: .pre t l :: r.evs, .eff t true l fn true false (snap S r.rd) r.kids)
    else let k := travL S kids; (k.1, .eff t true l fn ran mark deps k.2)
  | .eff t false l fn ran mark deps kids => let k := travL S kids; (k.1, .eff t false l fn ran mark deps k.2)
  | .root kids => let k := travL S kids; (k.1, .root k.2)
  | .text p e deps v =>
    if stale S deps then ([.text p (e.eval S)], .text p e (snap S (e.reads S)) (e.eval S))
    else ([], .text p e deps v)
  | .inst p a b c =>
    let x := travL S a; let y := travL S b; let z := travL S c
    (x.1 ++ y.1 ++ z.1, .inst p x.2 y.2 z.2)
  | .block p L f a b v on shown kids =>
    if S.ver (.flag f) = v ∨ sel S f = on then
      let k := travL S kids; (k.1, .block p L f a b (S.ver (.flag f)) on shown k.2)
    else
      let x := instB S p L a b (sel S f)
      (x.1 ++ stopL kids, .block p L f a b (S.ver (.flag f)) (sel S f) false x.2)

/-- `travN` of the children, in order. -/
def travL (S : Store) : List Node → List Ev × List Node
  | [] => ([], [])
  | n :: ns => let x := travN S n; let y := travL S ns; (x.1 ++ y.1, x.2 :: y.2)
end

/-! ## The document -/

mutual
/-- The content that the last creations made is put into the document (step 8 of sec-processbatch, and the
    end of `mount`). -/
def joinN : Node → Node
  | .inst p a b c => .inst p a (joinL b) c
  | .block p L f a b v on _ kids => .block p L f a b v on true (joinL kids)
  | n => n

/-- `joinN` of each node. -/
def joinL : List Node → List Node
  | [] => []
  | n :: ns => joinN n :: joinL ns
end

mutual
/-- The texts of the part of the document that a node of the effect tree made: the content of a branch
    belongs to the document only after `joinN`. -/
def docN : Node → List Nat
  | .text _ _ _ v => [v]
  | .inst _ _ b _ => docL b
  | .block _ _ _ _ _ _ _ shown kids => if shown then docL kids else []
  | _ => []

/-- `docN` of a list, in order. -/
def docL : List Node → List Nat
  | [] => []
  | n :: ns => docN n ++ docL ns
end

/-! ## The user effects -/

/-- Whether a source of `deps` was written between two moments. -/
def moved (S1 S : Store) (deps : Deps) : Bool := deps.any fun d => S1.ver d.1 != S.ver d.1

/-- Whether a user effect runs when its turn comes (step 1.d of sec-runusereffects). `S1` are the sources at
    the end of the traversal, `S` the current ones. An effect that was dirty then runs. An effect that is
    scheduled only because of a write that it has already seen (`mark`) runs if it is dirty at its turn,
    that is, if an earlier user effect of this batch has written one of its dependencies. An effect that is
    not scheduled in this batch waits for the next one, also if an earlier user effect invalidates it
    (reactivity.effect.invalidated-during-user-effects). -/
def due (S1 S : Store) (ran mark : Bool) (deps : Deps) : Bool :=
  !ran || stale S1 deps || (mark && stale S deps)

mutual
/-- RunUserEffects (sec-runusereffects) for one node, in tree order. `S1` are the sources at the end of the
    traversal. The children of an effect that is `due` are destroyed, its teardown is called, and its function runs with the current
    sources (sec-runeffect); `d` is the text of the document, which user effects do not change (`userN_doc`).
    The effects that the run creates wait for the next batch (reactivity.effect.nested-user-order). -/
def userN (S1 : Store) (d : List Nat) : Node → Store → Store × List Ev × Node
  | .eff t false l fn ran mark deps kids, S =>
    if due S1 S ran mark deps then
      let r := execL ⟨t, false, true⟩ fn S
      (r.S, stopL kids ++ (if ran then [.stop t l] else []) ++ .user t l d :: r.evs,
        .eff t false l fn true (moved S1 S deps) (snap S r.rd) r.kids)
    else let k := userL S1 d kids S; (k.1, k.2.1, .eff t false l fn ran false deps k.2.2)
  | .eff t true l fn ran mark deps kids, S =>
    let k := userL S1 d kids S; (k.1, k.2.1, .eff t true l fn ran mark deps k.2.2)
  | .root kids, S => let k := userL S1 d kids S; (k.1, k.2.1, .root k.2.2)
  | .text p e deps v, S => (S, [], .text p e deps v)
  | .inst p a b c, S =>
    let x := userL S1 d a S; let y := userL S1 d b x.1; let z := userL S1 d c y.1
    (z.1, x.2.1 ++ y.2.1 ++ z.2.1, .inst p x.2.2 y.2.2 z.2.2)
  | .block p L f a b v on shown kids, S =>
    let k := userL S1 d kids S; (k.1, k.2.1, .block p L f a b v on shown k.2.2)

/-- `userN` of the children, in order. -/
def userL (S1 : Store) (d : List Nat) : List Node → Store → Store × List Ev × List Node
  | [], S => (S, [], [])
  | n :: ns, S =>
    let x := userN S1 d n S; let y := userL S1 d ns x.1
    (y.1, x.2.1 ++ y.2.1, x.2.2 :: y.2.2)
end

/-! ## Flushes -/

mutual
/-- Whether an effect of the tree is dirty: a batch with scheduled effects exists (sec-processbatch). -/
def dirtyN (S : Store) : Node → Bool
  | .eff _ _ _ _ ran mark deps kids => !ran || mark || stale S deps || dirtyL S kids
  | .root kids => dirtyL S kids
  | .text _ _ deps _ => stale S deps
  | .inst _ a b c => dirtyL S a || dirtyL S b || dirtyL S c
  | .block _ _ f _ _ v _ _ kids => S.ver (.flag f) != v || dirtyL S kids

/-- `dirtyN` of some node. -/
def dirtyL (S : Store) : List Node → Bool
  | [] => false
  | n :: ns => dirtyN S n || dirtyL S ns
end

/-- What happens in one batch: the sources when it is processed, the events of the traversal, the document
    after it, and the events of the user effects (sec-effect-ordering: the two phases of a round). -/
structure Round where
  S : Store
  trav : List Ev
  doc : List Nat
  user : List Ev

/-- The events of a round, in order. -/
def Round.log (r : Round) : List Ev := r.trav ++ r.user

/-- ProcessBatch (sec-processbatch): the traversal, the changes of the document, the user effects. -/
def roundN (S : Store) (n : Node) : Round × Store × Node :=
  let a := travN S n
  let b := joinN a.2
  let u := userN S (docN b) b S
  (⟨S, a.1, docN b, u.2.1⟩, u.1, u.2.2)

/-- `flushSync()` (sec-flushbatch): batches are processed until no effect is dirty, at most `k`
    (effect.update-depth). -/
def flushN : Nat → Store → Node → List Round × Store × Node
  | 0, S, n => ([], S, n)
  | k + 1, S, n =>
    if dirtyN S n then
      let r := roundN S n
      let rest := flushN k r.2.1 r.2.2
      (r.1 :: rest.1, rest.2)
    else ([], S, n)

/-- The state: the sources, the effect tree of the mounted component (none after `unmount`), and whether its
    content is in the document. -/
structure St where
  S : Store
  tree : Option Node
  inDoc : Bool

/-- The text of the target in the document. -/
def St.doc (st : St) : List Nat :=
  if st.inDoc then match st.tree with | some n => docN n | none => [] else []

/-- The component function has returned: `mount` and `hydrate` instantiate the component (sec-mount,
    sec-hydrate). `hyd`: the server has put the content into the document before; `mount` makes it outside of
    the document. -/
def boot (hyd : Bool) (S : Store) (script : List Stmt) (body : List Tm) : List Ev × St :=
  let x := instN S [] [] (.comp script body)
  (x.1, ⟨S, some x.2, hyd⟩)

/-- `mount` and `hydrate` return: the content is in the document. No flush happens; the effects that were
    created wait. -/
def start (hyd : Bool) (S : Store) (script : List Stmt) (body : List Tm) : List Ev × St :=
  let x := boot hyd S script body
  (x.1, { x.2 with tree := x.2.tree.map joinN, inDoc := true })

/-- An operation from outside of the tree: an event handler writes a source, `flushSync()` with a bound on
    the batches, `unmount`. -/
inductive Op where
  | write (s : Src) (v : Nat)
  | flush (k : Nat)
  | unmount

/-- An operation: the events of its flush by round, or of the destruction, and the state. -/
def Op.run : Op → St → List Round × List Ev × St
  | .write s v, st => ([], [], { st with S := st.S.set s v })
  | .flush k, st => match st.tree with
    | none => ([], [], st)
    | some n => let r := flushN k st.S n; (r.1, [], { st with S := r.2.1, tree := some r.2.2 })
  | .unmount, st => match st.tree with
    | none => ([], [], st)
    | some n => ([], stopN n, { st with tree := none })

/-- The states that a mounted or hydrated component reaches by any operations. -/
inductive Reach (S : Store) (script : List Stmt) (body : List Tm) : St → Prop where
  | start (hyd : Bool) : Reach S script body (start hyd S script body).2
  | op {st : St} (o : Op) : Reach S script body st → Reach S script body (o.run st).2.2

end SvelteRender.Pkg05DerivedEffects08
