/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: how if, key and each blocks remove content, keep it
  while its outros run, and select it again (sec-updatebranchslot, sec-createeachblock step 3, sec-outros).

  The machine instantiates a template of text nodes, elements with transition directives, and blocks:
  if blocks with any number of `{:else if}` clauses, key blocks, and keyed and unkeyed each blocks, each with
  or without an `{:else}` fragment, at any depth. The tests of the clauses, the keys, the collections and the
  texts are any functions of the variables of the component and of the elements and indices of the items
  around them; keys are JavaScript values compared with SameValueZero (`Pkg09ControlFlow05Values.lean`).

  Like the closures of the runtime, a node of the instantiated content keeps the expression or the template
  that it was created from, and the scope in which the expression was evaluated last. Every node has a
  number: two nodes are the same DOM node only if they have the same number. A block has a list of units
  (sec-transition-scopes); a unit that is being removed holds the outros that have not finished, the
  `remaining` of sec-pausetransitions. `hist` records what happens.

  Time is abstract: an operation ends a set of outros. The runs and their clocks are in
  `Pkg13Transitions05.lean`; the directives, and the decision which intros play, are those of
  `MotionUnits.lean`.
-/
import SvelteRender.MotionUnits
import SvelteRender.Pkg09ControlFlow07Origin

namespace SvelteRender.Pkg09ControlFlow10

open MotionU (UDir schedulesIntro)
open Pkg09ControlFlow05 (JV toBool sameValueZero)

/-! ## Scopes, keys and blocks -/

/-- What an expression can refer to: the variables of the component, and the element and the index of each
    item around it, the innermost last (each.render, sec-eachitemkey step 2). -/
structure Scope where
  vars : Nat → JV
  items : List (JV × Nat)

/-- The scope of the content of an item (sec-createeachblock step 3.d.vi.2). -/
def Scope.push (sc : Scope) (v : JV) (i : Nat) : Scope := { sc with items := sc.items ++ [(v, i)] }

/-- An expression: any function of its scope. -/
abbrev Expr := Scope → JV

/-- The key of a unit: the index of a clause of an if block (sec-createifblock step 2.b.iii), the else
    fragment of an if or each block (the key -1 of sec-createifblock step 2.c, the `fallback` of
    sec-createeachblock), the value of a key block (sec-createkeyblock), the key of an item of a keyed each
    block, and the index of an item of an unkeyed one (sec-eachitemkey step 1). -/
inductive Key where
  | clause (i : Nat)
  | fallback
  | key (v : JV)
  | item (v : JV)
  | pos (i : Nat)
  deriving Inhabited

/-- The equality of keys: SameValueZero for the values (sec-updatebranchslot step 1, sec-createeachblock step
    3.d.v). -/
def Key.eqv : Key → Key → Bool
  | .clause i, .clause j => i == j
  | .fallback, .fallback => true
  | .key a, .key b => sameValueZero a b
  | .item a, .item b => sameValueZero a b
  | .pos i, .pos j => i == j
  | _, _ => false

instance : BEq Key := ⟨Key.eqv⟩

/-- A block: an if block with the tests of its clauses `{#if}` and `{:else if}` in source order; a key block;
    an each block with its collection (after sec-eachcollectiontolist) and its key expression, which an
    unkeyed one does not have. `els`: the block has an `{:else}`. -/
inductive Kind where
  | ifs (tests : List Expr) (els : Bool)
  | keyb (key : Expr)
  | each (coll : Scope → List JV) (key : Option Expr) (els : Bool)

/-- The index of the first truthy test (if.select, if.truthiness). -/
def firstTruthy (sc : Scope) : List Expr → Nat → Option Nat
  | [], _ => none
  | t :: ts, i => if toBool (t sc) then some i else firstTruthy sc ts (i + 1)

/-- The keys and the scopes of the items for a list (sec-createeachblock step 3.d): EachItemKey gives the index
    for an unkeyed each block, and the value of the key expression in the scope of the item for a keyed one. -/
def itemsOf (key : Option Expr) (sc : Scope) : List JV → Nat → List (Key × Scope)
  | [], _ => []
  | v :: vs, i =>
    (match key with
      | none => .pos i
      | some e => .item (e (sc.push v i)), sc.push v i) :: itemsOf key sc vs (i + 1)

/-- The first entry of each key. A list with two equal keys throws `each_key_duplicate` (sec-createeachblock
    step 3.e, each.key.duplicate); what the block shows then does not matter here. -/
def dedup : List (Key × Scope) → List (Key × Scope)
  | [] => []
  | x :: xs => x :: (dedup xs).filter (fun y => !(y.1 == x.1))

/-- The units that a block shows, with the scope of their content: the fragment of the first clause whose test
    is truthy, or else the `{:else}` (sec-createifblock step 2); the content of the key block for the value of
    the key; the items of the list, or for an empty list the `{:else}` (sec-createeachblock). -/
def Kind.wants : Kind → Scope → List (Key × Scope)
  | .ifs tests els, sc =>
    match firstTruthy sc tests 0 with
    | some i => [(.clause i, sc)]
    | none => if els then [(.fallback, sc)] else []
  | .keyb e, sc => [(.key (e sc), sc)]
  | .each coll key els, sc =>
    match coll sc with
    | [] => if els then [(.fallback, sc)] else []
    | v :: vs => dedup (itemsOf key sc (v :: vs) 0)

/-- The number of the fragment that a unit instantiates: 0 is the `{:else}`, `i + 1` the clause `i` of an if
    block; the other blocks have one fragment besides the `{:else}`. -/
def Key.body : Key → Nat
  | .fallback => 0
  | .clause i => i + 1
  | _ => 1

/-! ## The template and the instantiated content -/

/-- The template: `text e next` is an expression tag `{e}`; `el id dirs kids next` an element with its
    transition directives; `slot k body next` a block with the fragments of its clauses (`Key.body`). -/
inductive T where
  | nil
  | text (e : Expr) (next : T)
  | el (id : Nat) (dirs : List UDir) (kids next : T)
  | slot (k : Kind) (body : Nat → T) (next : T)

/-- The state of a unit: shown, or being removed in the outro group `g`, with the outros (element and index of
    the directive) that have not finished (the `remaining` of sec-pausetransitions). -/
inductive USt where
  | on
  | leaving (g : Nat) (todo : List (Nat × Nat))
  deriving DecidableEq

/-- The instantiated content. `text n e v next` is a text node that shows the value `v` of `e`; `el e id dirs
    kids next` an element; `slot b k body sc us next` a block, with the scope of its last run and its
    units in the order of their DOM nodes; `unit key st kids next` a unit. -/
inductive N where
  | nil
  | text (n : Nat) (e : Expr) (v : JV) (next : N)
  | el (e : Nat) (id : Nat) (dirs : List UDir) (kids next : N)
  | slot (b : Nat) (k : Kind) (body : Nat → T) (sc : Scope) (us next : N)
  | unit (key : Key) (st : USt) (kids next : N)

/-- A unit of a block: its key, its state and its content. -/
abbrev U := Key × USt × N

/-- The units of a block. -/
def units : N → List U
  | .unit key st a n => (key, st, a) :: units n
  | _ => []

/-- Units as content. -/
def ofUnits : List U → N
  | [] => .nil
  | u :: us => .unit u.1 u.2.1 u.2.2 (ofUnits us)

/-- The history: the element `e` is created; TransitionIn (sec-transitionin) starts the intro of the directive
    `i` of `e`; TransitionOut (sec-transitionout) starts its outro; the outro is aborted because the content is
    selected again (sec-resumetransitions); it finishes; the node `n` is destroyed. -/
inductive Ev where
  | create (e : Nat)
  | intro (e i : Nat)
  | outro (e i : Nat)
  | abort (e i : Nat)
  | ended (e i : Nat)
  | gone (n : Nat)
  deriving Repr, DecidableEq

/-- The state: the next number of a node or an outro group, and the history. -/
structure St where
  nid : Nat
  hist : List Ev

/-- Records events. -/
def St.emit (S : St) (evs : List Ev) : St := { S with hist := S.hist ++ evs }
/-- Takes a number. -/
def St.next (S : St) : St := { S with nid := S.nid + 1 }

/-! ## TransitionsOf (sec-transitionsof) -/

/-- The indices of the directives that satisfy `p` and are global, or `direct` is true. -/
def picks (p : UDir → Bool) (direct : Bool) (dirs : List UDir) : List Nat :=
  (List.range dirs.length).filter fun i => match dirs[i]? with
    | some d => p d && (d.global || direct)
    | none => false

/-- TransitionsOf (sec-transitionsof): the element and the index of each directive of the content that satisfies
    `p` and is global or whose element is directly in the unit (`direct`; if, key and each blocks are scoping
    blocks), without the content that is being removed. -/
def tOf (p : UDir → Bool) (direct : Bool) : N → List (Nat × Nat)
  | .nil => []
  | .text _ _ _ n => tOf p direct n
  | .el e _ dirs a n => (picks p direct dirs).map (fun i => (e, i)) ++ (tOf p direct a ++ tOf p direct n)
  | .slot _ _ _ _ us n => tOf p false us ++ tOf p direct n
  | .unit _ st a n => (if st = .on then tOf p direct a else []) ++ tOf p direct n

/-- The outros that the removal of a unit waits for (sec-pausetransitions; a directive without an outro is done
    at once, sec-transitionout step 1). -/
def outs (a : N) : List (Nat × Nat) := tOf (·.isOut) true a
/-- The intros of a unit that is selected again (sec-resumetransitions). -/
def ins (a : N) : List (Nat × Nat) := tOf (·.isIn) true a

/-- The numbers of all nodes of content: text nodes, elements and blocks. -/
def ids : N → List Nat
  | .nil => []
  | .text m _ _ n => m :: ids n
  | .el e _ _ a n => e :: (ids a ++ ids n)
  | .slot b _ _ _ us n => b :: (ids us ++ ids n)
  | .unit _ _ a n => ids a ++ ids n

/-! ## Creating content (sec-instantiatefragment) -/

/-- Creates the units of the keys, with the content that `f` creates. -/
def instUnits (f : St → Key × Scope → St × N) : St → List (Key × Scope) → St × List U
  | S, [] => (S, [])
  | S, w :: ws =>
    let A := f S w
    let B := instUnits f A.1 ws
    (B.1, (w.1, .on, A.2) :: B.2)

/-- Instantiates content. `ie` is IntrosEnabled (sec-intros); `inn` is the innermost scoping block: `none` if
    there is none, or else whether it has completed its first run (sec-maybescheduleintro step 2). The
    initial content of a block is created in the first run of the block. -/
def inst (ie : Bool) (S : St) (sc : Scope) (inn : Option Bool) : T → St × N
  | .nil => (S, .nil)
  | .text e next =>
    let B := inst ie S.next sc inn next
    (B.1, .text S.nid e (e sc) B.2)
  | .el id dirs kids next =>
    let evs := .create S.nid :: ((List.range dirs.length).filter fun i => match dirs[i]? with
      | some d => schedulesIntro ie d inn
      | none => false).map (.intro S.nid)
    let A := inst ie (S.next.emit evs) sc inn kids
    let B := inst ie A.1 sc inn next
    (B.1, .el S.nid id dirs A.2 B.2)
  | .slot k body next =>
    let C := instUnits (fun S' w => inst ie S' w.2 (some false) (body w.1.body)) S.next (k.wants sc)
    let B := inst ie C.1 sc inn next
    (B.1, .slot S.nid k body sc (ofUnits C.2) B.2)

/-! ## The units of a block -/

/-- Whether a unit is finished: it is being removed, and every unit of its outro group has no outro left
    (transition.outro.each-group; a branch or an `{:else}` is alone in its group, `Group`). -/
def finished (l : List U) : USt → Bool
  | .on => false
  | .leaving g _ => l.all fun v => match v.2.1 with
    | .leaving g' todo => g' != g || todo.isEmpty
    | .on => true

/-- The units that stay when the finished ones are destroyed. -/
def sweep (l : List U) : List U := l.filter fun u => !finished l u.2.1
/-- The nodes of the units that are finished. -/
def swept (l : List U) : List Nat := (l.filter fun u => finished l u.2.1).flatMap fun u => ids u.2.2

/-- The position of a unit of an each block: a shown one by its place in the list; one that is being removed
    before them (implementation-defined, Annex E; the theorems do not state it). -/
def rank (w : List (Key × Scope)) (u : U) : Nat :=
  if u.2.1 = .on then w.findIdx (fun x => x.1 == u.1) + 1 else 0

/-- Inserts a unit after those of a smaller or equal rank, in a sorted list. -/
def insertBy (r : U → Nat) (x : U) : List U → List U
  | [] => [x]
  | y :: ys => if r x ≤ r y then x :: y :: ys else y :: insertBy r x ys

/-- Sorts units by rank. -/
def sortBy (r : U → Nat) : List U → List U
  | [] => []
  | x :: xs => insertBy r x (sortBy r xs)

/-- The order of the DOM nodes after an update: a branch slot inserts new content at its anchor, after all its
    other content (sec-updatebranchslot step 3); an each block puts its items in the order of the list
    (sec-createeachblock step 3.g). -/
def Kind.arrange : Kind → List (Key × Scope) → List U → List U
  | .each _ _ _, w, l => sortBy (rank w) l
  | _, _, l => l

/-- The scope of the content of the unit `key`, if the block shows it. -/
def sel (w : List (Key × Scope)) (key : Key) : Option Scope := (w.find? (fun x => x.1 == key)).map (·.2)

/-- The keys without a unit. -/
def missing (w : List (Key × Scope)) (us : N) : List (Key × Scope) :=
  w.filter fun x => !(units us).any (fun u => u.1 == x.1)

/-! ## Updates -/

/-- ResumeTransitions (sec-resumetransitions) of a unit that is being removed and is selected again: its
    outros are aborted, and TransitionIn starts the intros of TransitionsOf the unit. -/
def resumed (st : USt) (a : N) : List Ev :=
  match st with
  | .on => []
  | .leaving _ todo => todo.map (fun x => .abort x.1 x.2) ++ (ins a).map (fun x => .intro x.1 x.2)

mutual
/-- The update of shown content in the scope `sc` (sec-flush): texts show the current values; a block runs again
    (sec-updatebranchslot, sec-createeachblock step 3): its units are updated, the missing ones created,
    with their intros, before the DOM nodes of finished ones are removed. -/
def upd (S : St) (sc : Scope) : N → St × N
  | .nil => (S, .nil)
  | .text m e _ n =>
    let B := upd S sc n
    (B.1, .text m e (e sc) B.2)
  | .el e id dirs a n =>
    let A := upd S sc a
    let B := upd A.1 sc n
    (B.1, .el e id dirs A.2 B.2)
  | .slot b k body _ us n =>
    let w := k.wants sc
    let A := updUnits S.next w S.nid us
    let C := instUnits (fun S' x => inst true S' x.2 (some true) (body x.1.body)) A.1 (missing w us)
    let l := k.arrange w (A.2 ++ C.2)
    let B := upd (C.1.emit ((swept l).map .gone)) sc n
    (B.1, .slot b k body sc (ofUnits (sweep l)) B.2)
  | .unit key st a n => (S, .unit key st a n)
/-- The update of the units of a block for the units `w` that it shows: one that it shows is resumed if it was
    being removed, keeps its DOM nodes, and is updated; a shown one that it does not show any more is
    paused in the outro group `g` (sec-pausetransitions): the outros of TransitionsOf the unit start, and
    its content is not updated; one that is being removed goes on. -/
def updUnits (S : St) (w : List (Key × Scope)) (g : Nat) : N → St × List U
  | .unit key st a n =>
    match sel w key with
    | some sc =>
      let A := upd (S.emit (resumed st a)) sc a
      let B := updUnits A.1 w g n
      (B.1, (key, .on, A.2) :: B.2)
    | none =>
      match st with
      | .on =>
        let B := updUnits (S.emit ((outs a).map (fun x => .outro x.1 x.2))) w g n
        (B.1, (key, .leaving g (outs a), a) :: B.2)
      | .leaving g' todo =>
        let B := updUnits S w g n
        (B.1, (key, .leaving g' todo, a) :: B.2)
  | _ => (S, [])
end

/-- The update of a block (sec-updatebranchslot, sec-createeachblock step 3) with the units `us` in the scope `sc`:
    what `upd` does at a block (`upd_slot`). -/
def slotUpd (S : St) (k : Kind) (body : Nat → T) (sc : Scope) (us : N) : St × List U :=
  let A := updUnits S.next (k.wants sc) S.nid us
  let C := instUnits (fun S' x => inst true S' x.2 (some true) (body x.1.body)) A.1 (missing (k.wants sc) us)
  let l := k.arrange (k.wants sc) (A.2 ++ C.2)
  (C.1.emit ((swept l).map .gone), sweep l)

theorem upd_slot (S : St) (sc sc0 : Scope) (b : Nat) (k : Kind) (body : Nat → T) (us n : N) :
    upd S sc (.slot b k body sc0 us n) =
      ((upd (slotUpd S k body sc us).1 sc n).1,
        .slot b k body sc (ofUnits (slotUpd S k body sc us).2) (upd (slotUpd S k body sc us).1 sc n).2) := by
  simp only [upd, slotUpd]

/-! ## The end of outros -/

/-- The outros of `xs` that the removal of a unit waits for: they finish. -/
def USt.over (xs : List (Nat × Nat)) : USt → List Ev
  | .on => []
  | .leaving _ todo => (todo.filter xs.contains).map fun x => .ended x.1 x.2

/-- The outros `xs` finish. -/
def USt.endOf (xs : List (Nat × Nat)) : USt → USt
  | .on => .on
  | .leaving g todo => .leaving g (todo.filter fun x => !xs.contains x)

mutual
/-- The end of the outros `xs`: the units that are finished then are destroyed (sec-outros). -/
def endN (xs : List (Nat × Nat)) : N → List Ev × N
  | .nil => ([], .nil)
  | .text m e v n => ((endN xs n).1, .text m e v (endN xs n).2)
  | .el e id dirs a n => ((endN xs a).1 ++ (endN xs n).1, .el e id dirs (endN xs a).2 (endN xs n).2)
  | .slot b k body sc us n =>
    ((endUnits xs us).1 ++ (swept (endUnits xs us).2).map .gone ++ (endN xs n).1,
      .slot b k body sc (ofUnits (sweep (endUnits xs us).2)) (endN xs n).2)
  | .unit key st a n => ([], .unit key st a n)
/-- `endN` in the units of a block. -/
def endUnits (xs : List (Nat × Nat)) : N → List Ev × List U
  | .unit key st a n =>
    (st.over xs ++ ((endN xs a).1 ++ (endUnits xs n).1), (key, st.endOf xs, (endN xs a).2) :: (endUnits xs n).2)
  | _ => ([], [])
end

/-! ## The client -/

/-- The client: the state and the instantiated content. -/
structure World where
  S : St
  tree : N

/-- `mount` with the intro option `intro` (transition.intro.mount-option). -/
def mount (P : T) (vars : Nat → JV) (intro : Bool) : World :=
  let I := inst intro ⟨0, []⟩ ⟨vars, []⟩ none P
  ⟨I.1, I.2⟩

/-- What can happen: a flush after which the variables have the values `vars` (sec-flush), or the end of the
    outros `xs`. -/
inductive Op where
  | flush (vars : Nat → JV)
  | ends (xs : List (Nat × Nat))

/-- A flush. -/
def flush (W : World) (vars : Nat → JV) : World :=
  let A := upd W.S ⟨vars, []⟩ W.tree
  ⟨A.1, A.2⟩

/-- The end of the outros `xs`. -/
def ends (W : World) (xs : List (Nat × Nat)) : World :=
  ⟨W.S.emit (endN xs W.tree).1, (endN xs W.tree).2⟩

/-- One operation. -/
def step (W : World) : Op → World
  | .flush vars => flush W vars
  | .ends xs => ends W xs

/-- A sequence of operations. -/
def run (W : World) (ops : List Op) : World := ops.foldl step W

/-- The states after `mount` and any operations. -/
def Reach (W : World) : Prop := ∃ P vars intro ops, W = run (mount P vars intro) ops

end SvelteRender.Pkg09ControlFlow10
