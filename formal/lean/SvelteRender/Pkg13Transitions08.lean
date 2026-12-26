/-
  Annex D.6 (SvelteRender), package 13-transitions-08: which intros play (sec-intros,
  sec-transition-intro-option, sec-transition-svelte-element).

  The machine instantiates a template of elements with transition directives in every construct that
  adds and removes content (sec-transition-scopes): the scoping blocks `#if`, `#key`, `#await` and
  `#each`, the render tag, the dynamic component and `<svelte:element>`, which are removable units but
  not scoping blocks, and content that waits for promises (transition.intro.async). It has the state
  that MaybeScheduleIntro (sec-maybescheduleintro) reads: IntrosEnabled, and the scoping blocks that
  have completed their first run; the decision itself is `MotionU.schedulesIntro` of the transition
  machine (sec-annex-d-render-motion-units), whose directives and values are used too. The history
  `hist` records what happens; the theorems of `Pkg13Transitions08Reqs.lean` are about it.

  Time is abstract: an operation ends outros. The runs themselves are in `Pkg13Transitions05.lean`.
-/
import SvelteRender.MotionUnits

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-- The constructs whose content is removable units (sec-transition-scopes). `ifb n els` is an if block
    with `n` clauses `{#if}`, `{:else if}` and possibly an `{:else}`; `each els` a keyed each block,
    possibly with an `{:else}`; `render`, `comp` and `dyn` are a render tag, a dynamic component and a
    `<svelte:element>`; `later` is content that is shown when a promise has settled: a component whose
    script has a top-level `await` or whose template has an `await` expression, or a
    `<svelte:boundary>` with a pending snippet (transition.intro.async); `wait` is around a block or another
    construct whose expression needs the value of a promise, as in `{#if await p}`: it is created, and has
    its first run, when the promise has settled, but as a part of the render that the `wait` belongs to. -/
inductive Kind where
  | ifb (n : Nat) (els : Bool)
  | keyb
  | awaitb
  | each (els : Bool)
  | render
  | comp
  | dyn
  | later
  | wait
  deriving Repr, DecidableEq

/-- The scoping blocks (sec-transition-scopes). -/
def Kind.scoping : Kind → Bool
  | .ifb _ _ | .keyb | .awaitb | .each _ => true
  | .render | .comp | .dyn | .later | .wait => false

/-- The keys of the units that a construct shows for the value of its expression: the index of the
    selected clause (sec-createifblock), the value of the key (sec-createkeyblock), the state of the
    promise, 0 pending, 1 fulfilled or not a promise, 2 rejected (sec-createawaitblock), the keys of the
    items, or `[]` for the `{:else}` (sec-createeachblock), the snippet, the component or the tag, unless
    it is nullish. `later` has the pending content `[0]` and the content `[1]` until the promise has
    settled (the value is truthy), and then the content `[1]` only; `wait` has no content until then. The
    value of a promise that has settled does not change. -/
def Kind.wants : Kind → Val → List Val
  | .ifb n els, v =>
    if 1 ≤ v.headD 0 ∧ v.headD 0 ≤ n then [[v.headD 0]] else if els then [[0]] else []
  | .keyb, v => [v]
  | .awaitb, v => [[min (v.headD 0) 2]]
  | .each els, v => if v.isEmpty then (if els then [[]] else []) else v.map (fun k => [k])
  | .render, v | .comp, v | .dyn, v => if truthy v then [v] else []
  | .later, v => if truthy v then [[1]] else [[0], [1]]
  | .wait, v => if truthy v then [[1]] else []

/-- Whether the unit `key` is created but not shown yet: the content that waits for a promise. -/
def Kind.hides (k : Kind) (v : Val) (key : Val) : Bool := k == .later && key == [1] && !truthy v

/-- The template. `el id dirs kids next` is an element with its transition directives;
    `slot k v body next` a construct on the variable `v` with the content of each of its units. -/
inductive T where
  | nil
  | el (id : Nat) (dirs : List UDir) (kids next : T)
  | slot (k : Kind) (v : Nat) (body : Val → T) (next : T)

/-- An element instance: its template id, the keys of the each items around it, its directives. -/
structure Rec where
  id : Nat
  path : List Nat
  dirs : List UDir
  deriving Repr, DecidableEq

/-- The state of a unit: shown, not shown yet (`Kind.hides`), or being removed, with the outros (element
    and index of the directive) that have not finished: the `remaining` of sec-pausetransitions. -/
inductive USt where
  | on
  | held
  | leaving (todo : List (Nat × Nat))
  deriving Repr, DecidableEq

/-- The instantiated content. `el e r wait kids next` is the element `e`, with the directives whose
    intros MaybeScheduleIntro has scheduled and that have not started; `slot k b us next` a construct,
    with its number `b` if it is a scoping block, and its units (for a `wait`, `b` is not empty if it was
    created while IntrosEnabled was false: this value applies to its content, transition.intro.async); `unit key st kids next` a unit. -/
inductive N where
  | nil
  | el (e : Nat) (r : Rec) (wait : List Nat) (kids next : N)
  | slot (k : Kind) (b : Option Nat) (us next : N)
  | unit (key : Val) (st : USt) (kids next : N)
  deriving Repr, DecidableEq

/-- The history. `op` starts a flush or the end of outros; `create e ie`: the element `e` is created
    while IntrosEnabled is `ie`; `ran b`: the scoping block `b` completes its first run; `show e`: the
    element gets into the document; `intro e i`: TransitionIn (sec-transitionin) starts the intro of
    the directive `i` of `e`; `outro e i`: TransitionOut (sec-transitionout) starts its outro;
    `gone e`: the element is destroyed. -/
inductive Ev where
  | op
  | create (e : Nat) (ie : Bool)
  | ran (b : Nat)
  | show (e : Nat)
  | intro (e i : Nat)
  | outro (e i : Nat)
  | gone (e : Nat)
  deriving Repr, DecidableEq

/-- The state: the variables, IntrosEnabled (sec-intros), the numbers of the next element and the next
    scoping block, the scoping blocks that have completed their first run, and the history. -/
structure St where
  env : List (Nat × Val)
  ie : Bool
  nE : Nat
  nB : Nat
  ran : List Nat
  hist : List Ev

/-- The value of a variable. -/
def valOf (env : List (Nat × Val)) (v : Nat) : Val := (env.lookup v).getD []

/-- Records events. -/
def St.emit (S : St) (evs : List Ev) : St := { S with hist := S.hist ++ evs }

/-- MaybeScheduleIntro (sec-maybescheduleintro) for the directives of a new element whose innermost
    scoping block is `o`: the indices of those whose intro is scheduled. -/
def waits (S : St) (o : Option Nat) (dirs : List UDir) : List Nat :=
  (List.range dirs.length).filter fun i => match dirs[i]? with
    | some d => schedulesIntro S.ie d (o.map S.ran.contains)
    | none => false

/-- The label of the content of a unit: the items of an each block add their key. -/
def ext (k : Kind) (path : List Nat) (key : Val) : List Nat :=
  match k with
  | .each _ => path ++ key
  | _ => path

/-- A scoping block starts its first run. -/
def St.enter (S : St) (k : Kind) : St := if k.scoping then { S with nB := S.nB + 1 } else S

/-- A scoping block completes its first run. -/
def St.leave (S : St) (k : Kind) (b : Nat) : St :=
  if k.scoping then { S with ran := b :: S.ran, hist := S.hist ++ [.ran b] } else S

/-- The number of a construct that is created, and the mark of a `wait` (`N.slot`). -/
def blockNo (k : Kind) (S : St) : Option Nat :=
  if k.scoping then some S.nB else if k = .wait ∧ S.ie = false then some 0 else none

/-- The innermost scoping block of the content of a construct. -/
def inner (k : Kind) (b o : Option Nat) : Option Nat := if k.scoping then b else o

/-- Creates the units of the keys, with the content that `f` creates. -/
def instKeys (f : St → Val → St × N) (hides : Val → Bool) : St → List Val → St × N
  | S, [] => (S, .nil)
  | S, key :: ks =>
    let A := f S key
    let B := instKeys f hides A.1 ks
    (B.1, .unit key (if hides key then .held else .on) A.2 B.2)

/-- Instantiates content whose innermost scoping block is `o` (sec-instantiatefragment). The initial
    content of a scoping block is created before the block has completed its first run. -/
def inst (S : St) (path : List Nat) (o : Option Nat) : T → St × N
  | .nil => (S, .nil)
  | .el id dirs kids next =>
    let A := inst { S with nE := S.nE + 1, hist := S.hist ++ [.create S.nE S.ie] } path o kids
    let B := inst A.1 path o next
    (B.1, .el S.nE ⟨id, path, dirs⟩ (waits S o dirs) A.2 B.2)
  | .slot k v body next =>
    let U := instKeys (fun S' key => inst S' (ext k path key) (inner k (blockNo k S) o) (body key))
      (k.hides (valOf S.env v)) (S.enter k) (k.wants (valOf S.env v))
    let B := inst (U.1.leave k S.nB) path o next
    (B.1, .slot k (blockNo k S) U.2 B.2)

/-- The elements of content that are in the document when the content is, each with its innermost scoping
    block (sec-maybescheduleintro step 2.a), where `o` is the one of the content. -/
def doc (o : Option Nat) : N → List (Nat × Rec × Option Nat)
  | .nil => []
  | .el e r _ a b => (e, r, o) :: (doc o a ++ doc o b)
  | .slot k b us n => doc (inner k b o) us ++ doc o n
  | .unit _ st a n => (if st = .held then [] else doc o a) ++ doc o n

/-- What happens when content gets into the document: its elements do, and the scheduled intros start
    (the effects of sec-maybescheduleintro step 3, after the insertion). -/
def playEvs : N → List Ev
  | .nil => []
  | .el e _ w a b => .show e :: (w.map (.intro e) ++ (playEvs a ++ playEvs b))
  | .slot _ _ us n => playEvs us ++ playEvs n
  | .unit _ st a n => (if st = .held then [] else playEvs a) ++ playEvs n

/-- The content after `playEvs`. -/
def shown : N → N
  | .nil => .nil
  | .el e r _ a b => .el e r [] (shown a) (shown b)
  | .slot k b us n => .slot k b (shown us) (shown n)
  | .unit key st a n => .unit key st (if st = .held then a else shown a) (shown n)

/-- The elements of content. -/
def els : N → List Nat
  | .nil => []
  | .el e _ _ a b => e :: (els a ++ els b)
  | .slot _ _ us n => els us ++ els n
  | .unit _ _ a n => els a ++ els n

/-- TransitionsOf (sec-transitionsof): the element and the index of each directive of the content that
    satisfies `p` and is global or whose element is directly in the unit (`direct`), without the content
    that is being removed or not shown. -/
def tOf (p : UDir → Bool) (direct : Bool) : N → List (Nat × Nat)
  | .nil => []
  | .el e r _ a b =>
    ((List.range r.dirs.length).filter (fun i => match r.dirs[i]? with
      | some d => p d && (d.global || direct)
      | none => false)).map (fun i => (e, i)) ++ (tOf p direct a ++ tOf p direct b)
  | .slot k _ us n => tOf p (direct && !k.scoping) us ++ tOf p direct n
  | .unit _ st a n => (if st = .on then tOf p direct a else []) ++ tOf p direct n

/-- The outros that the removal of a unit waits for (sec-pausetransitions; a directive without [[Outro]]
    is done at once, sec-transitionout step 1). -/
def outs (a : N) : List (Nat × Nat) := tOf (·.isOut) true a

/-- The intros of a unit that is selected again (sec-resumetransitions). -/
def resumed (a : N) : List (Nat × Nat) := tOf (·.isIn) true a

/-- The units of a construct: key, state and content. -/
def units : N → List (Val × USt × N)
  | .unit key st a n => (key, st, a) :: units n
  | _ => []

/-- Appends content. -/
def append : N → N → N
  | .nil, m => m
  | .el e r w a b, m => .el e r w a (append b m)
  | .slot k b us n, m => .slot k b us (append n m)
  | .unit key st a n, m => .unit key st a (append n m)

/-- A unit that is being removed is selected again: the intros of its transitions start
    (sec-resumetransitions), if the content is in the document (`vis`). -/
def St.resume (S : St) (vis : Bool) (st : USt) (a : N) : St :=
  match st with
  | .leaving _ => if vis then S.emit ((resumed a).map (fun x => .intro x.1 x.2)) else S
  | _ => S

/-- The outros that the removal of a unit starts: none for one that is removed at once (`now`). -/
def removal (vis now : Bool) (st : USt) (a : N) : List (Nat × Nat) :=
  if vis && !now && st == .on then outs a else []

/-- The update of the units of a construct for the value `val` (sec-updatebranchslot,
    sec-createeachblock): a unit whose key is selected is resumed if it is being removed, updated by
    `f`, and shown if the promise that it waited for has settled; another unit is removed after its
    outros, at once if it has none. `now` removes it without outros (transition.svelte-element.replace),
    and content that is not in the document (`vis` is false) has no transition to play. -/
def updUnits (f : St → Val → Bool → N → St × N) (k : Kind) (val : Val) (vis now : Bool) :
    St → N → St × N
  | S, .unit key st a n =>
    if key ∈ k.wants val then
      let A := f (S.resume vis st a) key (vis && st != .held) a
      if st = .held then
        if k.hides val key then
          let B := updUnits f k val vis now A.1 n
          (B.1, .unit key .held A.2 B.2)
        else
          let B := updUnits f k val vis now (if vis then A.1.emit (playEvs A.2) else A.1) n
          (B.1, .unit key .on (if vis then shown A.2 else A.2) B.2)
      else
        let B := updUnits f k val vis now A.1 n
        (B.1, .unit key .on A.2 B.2)
    else
      match st with
      | .leaving ts =>
        let B := updUnits f k val vis now S n
        (B.1, .unit key (.leaving ts) a B.2)
      | _ =>
        if removal vis now st a = [] then updUnits f k val vis now (S.emit ((els a).map .gone)) n
        else
          let B := updUnits f k val vis now (S.emit ((removal vis now st a).map (fun x => .outro x.1 x.2))) n
          (B.1, .unit key (.leaving (removal vis now st a)) a B.2)
  | S, _ => (S, .nil)

/-- The selected keys without a unit. -/
def missing (k : Kind) (val : Val) (us : N) : List Val :=
  (k.wants val).filter (fun key => !((units us).map (·.1)).contains key)

/-- Whether an update of a `<svelte:element>` removes its element at once: it has a new tag name. -/
def atOnce (k : Kind) (val : Val) : Bool := k == .dyn && truthy val

/-- Whether a `<svelte:element>` replaces its element (transition.svelte-element.replace): it shows an
    element with another tag name. -/
def replaces (k : Kind) (val : Val) (us : N) : Bool :=
  atOnce k val && (units us).any (fun u => u.2.1 == .on && u.1 != val)

/-- Whether the new units of a construct are created with IntrosEnabled false: a `<svelte:element>` replaces
    its element, or the content belongs to a render with the intro option false and has waited for a promise
    (transition.intro.async). -/
def quiet (k : Kind) (b : Option Nat) (val : Val) (us : N) : Bool :=
  replaces k val us || (k == .wait && b.isSome)

/-- The update of content for the current values of the variables; `vis`: it is in the document. The
    content of new units is created with IntrosEnabled as it is, or false if it is `quiet`; its intros start
    when it is in the document. -/
def upd (S : St) (path : List Nat) (o : Option Nat) (vis : Bool) : T → N → St × N
  | .el _ _ kt nt, .el e r w a b =>
    let A := upd S path o vis kt a
    let B := upd A.1 path o vis nt b
    (B.1, .el e r w A.2 B.2)
  | .slot k v body nt, .slot k' b us n =>
    let val := valOf S.env v
    let U := updUnits (fun S' key vis' a => upd S' (ext k path key) (inner k' b o) vis' (body key) a)
      k val vis (atOnce k val) S us
    let C := instKeys (fun S' key => inst S' (ext k path key) (inner k' b o) (body key)) (k.hides val)
      { U.1 with ie := U.1.ie && !quiet k b val us } (missing k val us)
    let S2 : St := { C.1 with ie := U.1.ie }
    let B := upd (if vis then S2.emit (playEvs C.2) else S2) path o vis nt n
    (B.1, .slot k' b (append U.2 (if vis then shown C.2 else C.2)) B.2)
  | _, n => (S, n)

/-- The end of the outros `xs`: a unit whose outros have all finished is destroyed (sec-outros). -/
def endL (xs : List (Nat × Nat)) : N → List Ev × N
  | .nil => ([], .nil)
  | .el e r w a b => ((endL xs a).1 ++ (endL xs b).1, .el e r w (endL xs a).2 (endL xs b).2)
  | .slot k b us n => ((endL xs us).1 ++ (endL xs n).1, .slot k b (endL xs us).2 (endL xs n).2)
  | .unit key st a n =>
    match st with
    | .leaving ts =>
      if ts.filter (fun x => !xs.contains x) = [] then
        ((els a).map .gone ++ (endL xs n).1, (endL xs n).2)
      else ((endL xs a).1 ++ (endL xs n).1,
        .unit key (.leaving (ts.filter (fun x => !xs.contains x))) (endL xs a).2 (endL xs n).2)
    | _ => ((endL xs a).1 ++ (endL xs n).1, .unit key st (endL xs a).2 (endL xs n).2)

/-- The client: the state and the instantiated content. -/
structure World where
  S : St
  tree : N

/-- `mount` and `hydrate` instantiate the component with IntrosEnabled set to the intro option, set it to
    true, and the content gets into the document (transition.intro.mount-option). -/
def start (P : T) (env : List (Nat × Val)) (intro : Bool) : World :=
  let I := inst ⟨env, intro, 0, 0, [], []⟩ [] none P
  ⟨{ I.1 with ie := true }.emit (playEvs I.2), shown I.2⟩

/-- `mount(component, { intro })`: the option defaults to true (transition.intro.mount-option). -/
def mount (P : T) (env : List (Nat × Val)) (intro : Option Bool) : World := start P env (intro.getD true)

/-- `hydrate(component, { intro })`: the option defaults to false (transition.intro.hydrate-option). -/
def hydrate (P : T) (env : List (Nat × Val)) (intro : Option Bool) : World :=
  start P env (intro.getD false)

/-- A flush that writes variables (sec-flush); a promise that settles is a variable too. -/
def flush (P : T) (W : World) (ws : List (Nat × Val)) : World :=
  let U := upd ({ W.S with env := ws ++ W.S.env }.emit [.op]) [] none true P W.tree
  ⟨U.1, U.2⟩

/-- The end of the outros `xs`. -/
def ends (W : World) (xs : List (Nat × Nat)) : World :=
  ⟨W.S.emit (.op :: (endL xs W.tree).1), (endL xs W.tree).2⟩

/-- What can follow a state: any flushes and ends of outros. -/
inductive Run (P : T) (W : World) : World → Prop where
  | refl : Run P W W
  | flush {W' : World} (ws : List (Nat × Val)) : Run P W W' → Run P W (flush P W' ws)
  | ends {W' : World} (xs : List (Nat × Nat)) : Run P W W' → Run P W (ends W' xs)

/-- The states after `mount` or `hydrate` with the intro option `intro` (after its default) and any
    flushes and ends of outros. -/
def Reach (P : T) (W : World) : Prop := ∃ env intro, Run P (start P env intro) W

end SvelteRender.Pkg13Transitions08
