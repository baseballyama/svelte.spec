/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-15: `prefersReducedMotion` (sec-prefers-reduced-motion) in
  programs whose effects dispatch the `change` event themselves, write state and create effects.

  The model of package 20-stdlib-reactivity-07 runs user code (`UCode`) in effects and deriveds. A `change` event can be
  dispatched at any point of it, in particular in the run that read `current`. This file adds
  the evaluation of `svelte/motion`, which creates the object, and effects that create effects: the body of an effect
  is a tree (`NCode`) of pieces of that user code, of calls of `untrack` and of creations of child effects, `user` effects or
  effects that run when they are created (`pre` effects and the effects of a template). An effect destroys the effects below it before it
  runs again (sec-runeffect). Everything else, such as reads, *subscribe*, events and deriveds, is done by the functions of the two
  packages. The command `reduced-motion` runs `runN`.
  See spec/93-annex-d-formal/10-stdlib.md (sec-annex-d-stdlib-pkg-reduced-events).
-/
import SvelteStdlib.Pkg20StdlibReactivity07Held
import SvelteStdlib.Pkg21StdlibMotion02Modules

namespace SvelteStdlib
namespace Pkg21StdlibMotion15

open Pkg20StdlibReactivity06 (Variant Val Res Sig Rx Code Env EffR Core Ev St Lvl put lvl exec checkDeps runTasks init)
open Pkg20StdlibReactivity07 (UCode Prog units mqRecord)

/-! ### Effects that create effects -/

/-- The body of an effect: it completes; it performs a piece of user code and continues with its result; it calls `untrack(b)`; it
    creates an effect with the body `b`, a `user` effect (`sync = false`) or one that runs at once (`sync = true`). -/
inductive NCode where
  | ret (r : Res)
  | seq (c : UCode) (k : Res → NCode)
  | untrack (b : NCode) (k : Res → NCode)
  | effect (sync : Bool) (b : NCode) (k : NCode)

/-- What does not change about an effect: its kind, its body and its parent (sec-reactivity-effect-records). -/
structure Node where
  sync : Bool
  body : NCode
  parent : Option Nat

/-- The state: that of the model of createSubscriber, and the bodies and parents of the effects. The body in the effect records of `st` is not
    used. -/
structure NSt where
  st : St
  nodes : Nat → Node

/-- Steps 2 and 6 of CreateEffect (sec-createeffect). The new effect has the number `effs.length`. -/
def NSt.create (w : NSt) (sync : Bool) (b : NCode) (parent : Option Nat) : NSt where
  st := w.st.on fun c => { c with effs := c.effs ++ [⟨.ret .undef, true, false, []⟩] }
  nodes := put w.nodes w.st.c.effs.length ⟨sync, b, parent⟩

/-- RunEffect (sec-runeffect) from step 4: the render effects that the effect owns are destroyed, `run` runs its function, and what it
    read is committed. -/
def runWith (E : Env) (e : Nat) (run : NSt → Res × NSt) (w : NSt) : NSt :=
  let r := run { w with st := (w.st.on (·.dropOwned (.eff e))).push (.eff e) true }
  { r.2 with st := ((r.2.st.on (·.commitEff e w.st.c.untracking)).emit (.ended (.eff e) r.1)).on (·.settle E) }

/-- The execution of the body of the effect `e` (ActiveEffect, also in `untrack`). An effect that runs at once is run during its creation
    (step 5 of sec-createeffect). -/
def execN (E : Env) (L : Lvl) : NCode → Nat → NSt → Res × NSt
  | .ret r, _, w => (r, w)
  | .seq c k, e, w =>
    let r := exec E L (c.code E.variant) w.st
    execN E L (k r.1) e { w with st := r.2 }
  | .untrack b k, e, w =>
    let r := execN E L b e { w with st := w.st.on ({ · with untracking := true }) }
    execN E L (k r.1) e { r.2 with st := r.2.st.on ({ · with untracking := w.st.c.untracking }) }
  | .effect sync b k, e, w =>
    let w1 := w.create sync b (some e)
    execN E L k e (if sync then runWith E w.st.c.effs.length (execN E L b w.st.c.effs.length) w1 else w1)

/-- The call of the function of an effect. When the call stack is full, it throws a RangeError. -/
def callN (E : Env) (b : NCode) (e : Nat) (w : NSt) : Res × NSt :=
  match E.depth with
  | 0 => (.error .overflow, { w with st := w.st.emit .overflow })
  | n + 1 => execN E (lvl E n) b e w

/-! ### The tree of effects -/

/-- The effects below `e` that have not been destroyed, parents first. The parent of an effect is older than the effect. -/
def NSt.below (w : NSt) (e : Nat) : List Nat :=
  ((List.range w.st.c.effs.length).drop (e + 1)).foldl
    (fun l i => if (w.nodes i).parent.any (fun p => p = e || l.contains p) && (w.st.c.effs[i]?).any (·.alive) then l ++ [i] else l) []

/-- DestroyEffect (sec-destroyeffect) for each effect of a list. -/
def NSt.destroyAll (E : Env) (w : NSt) (l : List Nat) : NSt :=
  { w with st := l.foldl (fun s i => Pkg20StdlibReactivity06.step E s (.destroy i)) w.st }

/-- RunEffect (sec-runeffect) of an effect that a flush visits: DestroyEffectChildren, descendants before their ancestors, and the run. -/
def runEffN (E : Env) (e : Nat) (w : NSt) : NSt :=
  runWith E e (callN E (w.nodes e).body e) (w.destroyAll E (w.below e).reverse)

/-- The turn of an effect in a flush: it runs if it has not run yet or is dirty (sec-isdirty). -/
def visitN (E : Env) (w : NSt) (e : Nat) : NSt :=
  match w.st.c.effs[e]? with
  | none => w
  | some x =>
    if x.alive then
      if x.ran then
        let r := checkDeps (lvl E E.depth) x.deps w.st
        if r.1 then runEffN E e { w with st := r.2 } else { w with st := r.2 }
      else runEffN E e w
    else w

/-- Whether `j` is below `p` in the tree of effects. The number bounds the length of the path. -/
def NSt.under (w : NSt) (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, j => match (w.nodes j).parent with
    | none => false
    | some q => q = p || w.under p n q

/-- The effect `i` takes its place after its parent `p` and the effects below `p` (`u`) in a list in tree order. -/
def place (u : Nat → Bool) (p i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: l => if j = p then j :: (l.takeWhile u ++ i :: l.dropWhile u) else j :: place u p i l

/-- The effects that have not been destroyed, in tree order: a parent before its children, siblings and roots in the order of their creation. -/
def NSt.tree (w : NSt) : List Nat :=
  ((List.range w.st.c.effs.length).filter fun i => (w.st.c.effs[i]?).any (·.alive)).foldl
    (fun l i => match (w.nodes i).parent with
      | none => l ++ [i]
      | some p => place (w.under p w.st.c.effs.length) p i l) []

/-- Whether a derived has to be checked: it was never evaluated, or a dependency has another version than the recorded one, or is a derived that has to be checked. A path that is
    longer than the number counts as one. -/
def stale (c : Core) : Nat → Sig → Bool
  | 0, .der _ => true
  | n + 1, .der d => (c.ders d).val.isNone || (c.ders d).deps.any fun p => c.verOf p.1 ≠ p.2 || stale c n p.1
  | _, _ => false

/-- Whether the [[Status]] of an effect is dirty or maybe-dirty (sec-reactivity-effect-records). -/
def marked (E : Env) (c : Core) (e : Nat) : Bool :=
  (c.effs[e]?).any fun x => !x.ran || x.deps.any fun p => c.verOf p.1 ≠ p.2 || stale c (E.nd + 1) p.1

/-- The turn of an effect in the traversal, and then that of the effects that its run created and that run at once (sec-traverseeffecttree step 2.f): the run can
    invalidate them after it created them. The number bounds how often this happens to effects that these create in turn. -/
def visitT (E : Env) : Nat → NSt → Nat → NSt
  | 0, w, e => visitN E w e
  | n + 1, w, e =>
    let w1 := visitN E w e
    (w1.tree.filter fun i => w.st.c.effs.length ≤ i && (w1.nodes i).sync).foldl (visitT E n) w1

/-- The root of the tree of an effect. The number bounds the length of the path. -/
def NSt.root (w : NSt) : Nat → Nat → Nat
  | 0, j => j
  | n + 1, j => match (w.nodes j).parent with
    | none => j
    | some q => w.root n q

/-- ResolveRoots (sec-resolveroots): the roots of the trees with an effect that is marked. -/
def NSt.roots (E : Env) (w : NSt) : List Nat := (w.tree.filter (marked E w.st.c)).map (w.root w.st.c.effs.length)

/-- ProcessBatch (sec-processbatch): in the traversal of the trees with a marked effect, the effects that run at once run again, and then the `user` effects of
    these trees that are marked at that time, each if it is dirty. An effect of another tree that is invalidated meanwhile, and a `user` effect that is invalidated while
    `user` effects run, wait for the next batch (reactivity.effect.invalidated-during-traversal, reactivity.effect.invalidated-during-user-effects). -/
def passN (E : Env) (w : NSt) : NSt :=
  let rs := w.roots E
  let w1 := (w.tree.filter fun i => (w.nodes i).sync && rs.contains (w.root w.st.c.effs.length i)).foldl (visitT E E.limit) w
  (w1.tree.filter fun i => !(w1.nodes i).sync && rs.contains (w1.root w1.st.c.effs.length i) && marked E w1.st.c i).foldl (visitN E) w1

/-- Step 4 of Flush (sec-flush), after the queued tasks (step 4.a) ran: batches are processed until nothing happens in one (step 4.c), then the tasks run that were queued meanwhile; without any the
    flush ends. The Boolean is false if this takes more than the given number of rounds (`effect_update_depth_exceeded`). -/
def flushN (E : Env) : Nat → NSt → Bool × NSt
  | 0, w => (false, w)
  | n + 1, w =>
    let w1 := passN E w
    if w1.st.tr.length = w.st.tr.length then
      if w1.st.c.tasks = [] then (true, w1) else flushN E n { w1 with st := runTasks w1.st.c.tasks.length w1.st }
    else flushN E n w1

/-- Flush() (sec-flush). -/
def flushSyncN (E : Env) (w : NSt) : Bool × NSt := flushN E E.limit { w with st := runTasks w.st.c.tasks.length w.st }

/-! ### The module `svelte/motion` -/

/-- The variant of the package 21-stdlib-motion-02, whose module graph is used. -/
def graphVariant : Variant → Pkg21StdlibMotion02.Variant
  | .client => .client
  | .server => .server

/-- Whether a name that is imported from a specifier denotes the class `MediaQuery` of the variant of `svelte/reactivity`
    (sec-mediaquery-constructor, sec-mediaquery-current). -/
def isMediaQuery (v : Variant) (spec cls : String) : Bool :=
  match Pkg21StdlibMotion02.resolve Pkg21StdlibMotion02.depth (Pkg21StdlibMotion02.entry (graphVariant v) spec) cls with
  | .found b => (b.mod, b.name) = match v with
    | .client => ("reactivity/media-query.js", "MediaQuery")
    | .server => ("reactivity/index-server.js", "MediaQuery")
  | _ => false

/-- The `MediaQuery` objects that the evaluation of `svelte/motion` creates: the names of the constants and the queries. -/
def created (v : Variant) : List (String × List Nat) :=
  (Pkg21StdlibMotion02.declsOf (Pkg21StdlibMotion02.entry (graphVariant v) "svelte/motion")).filterMap fun
    | .new_ n spec c [q] => if isMediaQuery v spec c then some (n, units q) else none
    | _ => none

/-- The evaluation of `svelte/motion`: `new MediaQuery(query)` for each of them. -/
def motionCode : List (String × List Nat) → UCode
  | [] => .ret .undef
  | (_, q) :: l => .construct q .undef fun _ => motionCode l

/-- The number of the object that the export `prefersReducedMotion` of `svelte/motion` denotes, in the order of the calls of the constructor. -/
def reducedMotion (v : Variant) : Option Nat :=
  match Pkg21StdlibMotion02.resolve Pkg21StdlibMotion02.depth (Pkg21StdlibMotion02.entry (graphVariant v) "svelte/motion") "prefersReducedMotion" with
  | .found b => if b.mod = Pkg21StdlibMotion02.entry (graphVariant v) "svelte/motion" then (created v).findIdx? (·.1 = b.name) else none
  | _ => none

/-! ### Programs -/

/-- A statement: code outside every reaction, in which the browser dispatches events; the creation of an effect in an effect root of its own;
    the destruction of an effect (of its root) with the effects below it; `flushSync()`. -/
inductive NStmt where
  | act (b : UCode)
  | effect (sync : Bool) (b : NCode)
  | destroy (e : Nat)
  | flush

/-- A statement. No effect runs on the server (sec-reactivity-server). -/
def stepN (P : Prog) (w : NSt) : NStmt → NSt
  | .act b => { w with st := Pkg20StdlibReactivity06.step P.env w.st (.act (b.code P.variant)) }
  | .effect sync b =>
    let w1 := w.create sync b none
    match P.variant with
    | .client => if sync then runWith P.env w.st.c.effs.length (callN P.env b w.st.c.effs.length) w1 else w1
    | .server => w1
  | .destroy e => w.destroyAll P.env (w.below e ++ [e]).reverse
  | .flush => match P.variant with
    | .client => (flushSyncN P.env w).2
    | .server => w

/-- The state after the evaluation of the modules `svelte/reactivity/window` (which creates the media query list 0) and `svelte/motion`. -/
def start (P : Prog) : NSt where
  st := Pkg20StdlibReactivity07.runP P [.act (motionCode (created P.variant))]
  nodes := fun _ => ⟨false, .ret (.ok .undef), none⟩

/-- The state after a program that imports both modules. -/
def runN (P : Prog) (p : List NStmt) : NSt := p.foldl (stepN P) (start P)

end Pkg21StdlibMotion15
end SvelteStdlib
