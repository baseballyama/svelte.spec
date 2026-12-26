/-
  Annex D.6 (SvelteRender), work package 09-control-flow-07: the evaluation log of if and key blocks.

  The machine runs a template (`Tpl`) of text and attribute expressions, elements, component elements
  with `$effect.pre` and `$effect`, and if and key blocks, nested in any way. In contrast to the model of
  `Semantics.lean`, which evaluates every expression again at each update, it is incremental, as the
  algorithms of the specification are:

  * a signal has a value and a version (`Store`), which changes when the signal changes;
  * every effect (of an expression, of an `$effect`, of a block) keeps its last evaluation with the
    signals that it read and their versions (`Memo`), and a flush runs it only when one of them changed;
  * a block keeps the last evaluation of each of its tests ([[Test]] of sec-createifblock); a test that is
    reached and for which nothing changed is evaluated again or not as an arbitrary policy `pol` says
    (EvaluateIfTest, Annex E);
  * the content of a block is a branch slot (sec-createbranchslot): the list of the branches in the DOM, with
    the flag that a branch is outroing; `updS` is step 2 to 4 of UpdateBranchSlot;
  * everything that happens is recorded in a log (`Ev`): the run of a block, the evaluation of a test or of a
    key, the update of a text node or attribute, the run and the teardown of an effect, the instantiation of
    a component.

  Simplifications (Annex D.6): the content of a block consists of the parts named above; expressions,
  effects and teardowns write no state and do not throw, and all their reads are tracked; every effect has a
  teardown function; no effect is created inside an effect; a branch has outros when it contains an element
  with an outro that is not inside a nested block (sec-transitions: local transitions), and the end of its
  outros is an operation (`Op.finish`), at any time.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow05Values

namespace SvelteRender.Pkg09ControlFlow07

open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero strictEq typeOf)

/-! ## Signals and expressions -/

/-- The signals (sec-reactivity-signals): their values, and their versions, which change when the signal
    changes (if.test-reevaluation: "a signal has changed since"). -/
structure Store where
  val : Nat → JV
  ver : Nat → Nat

/-- An expression, or the function of an effect: what it does with the values of the signals that it reads
    (sec-get). Which signals it reads depends on the values that it has read, as in `a || b`. -/
inductive Ex where
  | ret (v : JV)
  | read (s : Nat) (k : JV → Ex)

/-- An evaluation: its value, and the signals read with their versions (sec-commitdependencies). -/
structure Memo where
  val : JV
  reads : List (Nat × Nat)

/-- The evaluation of an expression. -/
def Ex.run (σ : Store) : Ex → Memo
  | .ret v => ⟨v, []⟩
  | .read s k => let m := (k (σ.val s)).run σ; ⟨m.val, (s, σ.ver s) :: m.reads⟩

/-- A signal read by the evaluation has changed since (sec-isdirty, if.test-reevaluation). -/
def Memo.stale (σ : Store) (m : Memo) : Bool := m.reads.any fun p => σ.ver p.1 != p.2

/-! ## Templates -/

/-- The test of a branch of an if block, or the expression of a key block, with a name for the log. -/
structure Test where
  name : String
  e : Ex

/-- What selects the branch of a block: the tests of an if block with its `{:else if}` clauses in source
    order (sec-createifblock), or the expression of a key block in runes or legacy mode
    (sec-createkeyblock). -/
inductive Src where
  | ifs (ts : List Test)
  | key (legacy : Bool) (t : Test)

/-- A fragment. `dom` is a text expression (`none`) or an attribute of the enclosing element; `eff` is an
    `$effect.pre` or an `$effect` of the component; `comp name init body` is a component element, whose script
    evaluates `init` and whose script and template `body` can use the value; `block s has frag` is a block
    whose branch number `i` has the fragment `frag i` if `has i`. -/
inductive Tpl where
  | nil
  | seq (a b : Tpl)
  | dom (attr : Option String) (e : Ex)
  | elem (tag : String) (out : Bool) (kids : Tpl)
  | eff (pre : Bool) (name : String) (e : Ex)
  | comp (name : String) (init : Ex) (body : JV → Tpl)
  | block (s : Src) (has : Nat → Bool) (frag : Nat → Tpl)

/-- An if block (sec-if-block-client): its tests, the fragments of their branches, and its else fragment. -/
def Tpl.ifb (ts : List Test) (frag : Nat → Tpl) (els : Option Tpl) : Tpl :=
  .block (.ifs ts) (fun i => i < ts.length || els.isSome) (fun i => if i < ts.length then frag i else els.getD .nil)

/-- A key block (sec-key-block-client). -/
def Tpl.keyb (legacy : Bool) (t : Test) (body : Tpl) : Tpl := .block (.key legacy t) (fun _ => true) (fun _ => body)

/-! ## Branch keys -/

/-- A [[Key]] of a branch slot (sec-createbranchslot): the index of a branch of an if block, -1 for its else
    fragment, the key of a key block, or the new object of step 2.b of sec-createkeyblock (`fresh`). -/
inductive K where
  | idx (i : Nat)
  | els
  | val (v : JV)
  | fresh (r : Nat)

/-- SameValueZero of branch keys (step 1 of sec-updatebranchslot, key.equality). -/
def sameKey : K → K → Bool
  | .idx i, .idx j => i == j
  | .els, .els => true
  | .val a, .val b => sameValueZero a b
  | .fresh a, .fresh b => a == b
  | _, _ => false

/-- IsCallable (ECMA-262 7.2.3; key.legacy-object). -/
def callable : JV → Bool
  | .fn _ _ _ => true
  | .intr _ => true
  | .proxy _ t => callable t
  | _ => false

/-- An Object that is not callable (step 2.b of sec-createkeyblock). -/
def plainObject (v : JV) : Bool := typeOf v == .object && !callable v

/-- The key of a key block from the value of its expression (step 2.b of sec-createkeyblock,
    key.legacy-object); `r` identifies the new object. -/
def keyOf (legacy : Bool) (v : JV) (r : Nat) : K := if legacy && plainObject v then .fresh r else .val v

/-! ## The run of a block -/

/-- EvaluateIfTest (sec-createifblock): the previous evaluation when nothing that it read has changed and the
    implementation chooses to reuse it, otherwise a new one; and whether the test was evaluated. -/
def evalT (σ : Store) (reuse : Bool) (old : Option Memo) (e : Ex) : Memo × Bool :=
  match old with
  | some m => if !m.stale σ && reuse then (m, false) else (e.run σ, true)
  | none => (e.run σ, true)

/-- The result of steps 2.b to 2.d of sec-createifblock: the selected branch, the last evaluation of each
    test, and the evaluations made. -/
structure Chain where
  sel : Option Nat
  ms : List (Option Memo)
  evs : List (Nat × Memo)

/-- Step 2.b of sec-createifblock from test number `i` on (if.test-order, if.test-reevaluation). -/
def chain (σ : Store) (pol : Nat → Bool) : Nat → List Test → List (Option Memo) → Chain
  | _, [], ms => ⟨none, ms, []⟩
  | i, t :: ts, ms =>
    let p := evalT σ (pol i) ms.head?.join t.e
    let ev := if p.2 then [(i, p.1)] else []
    if toBool p.1.val then ⟨some i, some p.1 :: ms.tail, ev⟩
    else
      let r := chain σ pol (i + 1) ts ms.tail
      ⟨r.sel, some p.1 :: r.ms, ev ++ r.evs⟩

/-- The result of a run of a block effect up to UpdateBranchSlot: the key and the number of the selected
    branch, the last evaluations, and the evaluations made. -/
structure Run where
  key : K
  sel : Nat
  ms : List (Option Memo)
  evs : List (Nat × Memo)

/-- A run of a block effect up to UpdateBranchSlot (sec-createifblock, sec-createkeyblock); `r` is the
    identity of the run, for the new object of legacy mode. -/
def Src.run (σ : Store) (pol : Nat → Bool) (ms : List (Option Memo)) (r : Nat) : Src → Run
  | .ifs ts =>
    let c := chain σ pol 0 ts ms
    ⟨c.sel.elim .els .idx, c.sel.getD ts.length, c.ms, c.evs⟩
  | .key legacy t =>
    let m := t.e.run σ
    ⟨keyOf legacy m.val r, 0, [some m], [(0, m)]⟩

/-- The evaluations that the last run of a block used: those up to the first truthy one. What they read
    are the dependencies of the block effect (sec-createifblock). -/
def reach : List (Option Memo) → List Memo
  | some m :: ms => if toBool m.val then [m] else m :: reach ms
  | _ => []

/-- A dependency of the block effect has changed (sec-isdirty). -/
def dirty (σ : Store) (ms : List (Option Memo)) : Bool := (reach ms).any (·.stale σ)

/-! ## Instances and the log -/

mutual
/-- A rendered fragment. Every node, effect, component instance and branch has an identity (`id`). An
    effect has no evaluation before its first run. -/
inductive Inst where
  | nil
  | seq (a b : Inst)
  | dom (id : Nat) (attr : Option String) (e : Ex) (m : Memo)
  | elem (id : Nat) (tag : String) (out : Bool) (kids : Inst)
  | eff (id : Nat) (pre : Bool) (name : String) (e : Ex) (m : Option Memo)
  | comp (id : Nat) (name : String) (v : JV) (body : Inst)
  | block (id : Nat) (s : Src) (has : Nat → Bool) (frag : Nat → Tpl) (ms : List (Option Memo)) (slot : Slot)
/-- The [[Branches]] of a branch slot (sec-createbranchslot) in the order of their creation, which is the
    order of their content in the DOM: identity, [[Key]], [[Outroing]], content. -/
inductive Slot where
  | nil
  | cons (bid : Nat) (k : K) (out : Bool) (c : Inst) (rest : Slot)
end

/-- An event of the log: a block effect runs, test number `i` of a block (or its key, `i = 0`) is
    evaluated, a text node or an attribute is updated, an effect runs, its teardown runs, a component is
    instantiated. -/
inductive Ev where
  | begin (b : Nat)
  | eval (b i : Nat) (m : Memo)
  | write (id : Nat) (m : Memo)
  | run (id : Nat) (name : String) (m : Memo)
  | tear (id : Nat) (name : String)
  | init (id : Nat) (name : String) (v : JV)

/-- The identity of what the event is about. -/
def Ev.id : Ev → Nat
  | .begin b | .eval b _ _ => b
  | .write i _ | .run i _ _ | .tear i _ | .init i _ _ => i

/-- The log of a run of the block `b` with the evaluations `evs`. -/
def runLog (b : Nat) (evs : List (Nat × Memo)) : List Ev := .begin b :: evs.map fun p => .eval b p.1 p.2

/-- A rendered fragment, the next free identity, and the log. -/
structure Out where
  i : Inst
  n : Nat
  log : List Ev

/-! ## Mounting -/

/-- InstantiateFragment (sec-instantiatefragment) with the identities from `n` on. An `$effect.pre` runs at
    once (effect.pre.init); an `$effect` runs after the traversal (`post`). A block runs, and creates the
    branch that it selects. -/
def mount (σ : Store) : Tpl → Nat → Out
  | .nil, n => ⟨.nil, n, []⟩
  | .seq a b, n =>
    let r := mount σ a n
    let s := mount σ b r.n
    ⟨.seq r.i s.i, s.n, r.log ++ s.log⟩
  | .dom a e, n => ⟨.dom n a e (e.run σ), n + 1, [.write n (e.run σ)]⟩
  | .elem t o k, n => let r := mount σ k (n + 1); ⟨.elem n t o r.i, r.n, r.log⟩
  | .eff true nm e, n => ⟨.eff n true nm e (some (e.run σ)), n + 1, [.run n nm (e.run σ)]⟩
  | .eff false nm e, n => ⟨.eff n false nm e none, n + 1, []⟩
  | .comp nm i body, n =>
    let v := (i.run σ).val
    let r := mount σ (body v) (n + 1)
    ⟨.comp n nm v r.i, r.n, .init n nm v :: r.log⟩
  | .block s has frag, n =>
    let q := s.run σ (fun _ => false) [] (n + 1)
    if has q.sel then
      let r := mount σ (frag q.sel) (n + 2)
      ⟨.block n s has frag q.ms (.cons (n + 1) q.key false r.i .nil), r.n, runLog n q.evs ++ r.log⟩
    else ⟨.block n s has frag q.ms .nil, n + 2, runLog n q.evs⟩

/-! ## Destroying -/

mutual
/-- The teardowns of a fragment that is destroyed, in tree order (sec-destroyeffect). -/
def tears : Inst → List Ev
  | .nil => []
  | .seq a b => tears a ++ tears b
  | .dom .. => []
  | .elem _ _ _ k => tears k
  | .eff id _ nm _ m => if m.isSome then [.tear id nm] else []
  | .comp _ _ _ b => tears b
  | .block _ _ _ _ _ s => tearsS s
/-- The teardowns of all branches of a slot. -/
def tearsS : Slot → List Ev
  | .nil => []
  | .cons _ _ _ c r => tears c ++ tearsS r
end

/-- Whether the content of a branch has outro transitions that play when the branch is removed
    (sec-pauseeffect): not those inside a nested block. -/
def hasOut : Inst → Bool
  | .seq a b => hasOut a || hasOut b
  | .elem _ _ o k => o || hasOut k
  | .comp _ _ _ b => hasOut b
  | _ => false

/-! ## The traversal of a flush -/

/-- The branch whose key is SameValueZero to `k` (step 1 of sec-updatebranchslot). -/
def Slot.find (k : K) : Slot → Option Nat
  | .nil => none
  | .cons b k' _ _ r => if sameKey k' k then some b else r.find k

/-- Step 3.c of sec-updatebranchslot: a new branch goes to the end. -/
def Slot.snoc (b : Nat) (k : K) (c : Inst) : Slot → Slot
  | .nil => .cons b k false c .nil
  | .cons b' k' o c' r => .cons b' k' o c' (r.snoc b k c)

/-- A slot, the next free identity, the teardowns of the destroyed branches, and the log of the update of
    the selected branch. -/
structure OutS where
  s : Slot
  n : Nat
  tears : List Ev
  log : List Ev

mutual
/-- The traversal of a flush (sec-traverseeffecttree) over a rendered fragment, with the policy `pol` for
    the tests that need not be evaluated: a text node, an attribute or an `$effect.pre` is updated when what it
    read has changed; a block effect runs when what its tests read has changed, and performs UpdateBranchSlot;
    then the traversal goes on in the selected branch. -/
def upd (σ : Store) (pol : Nat → Nat → Bool) : Inst → Nat → Out
  | .nil, n => ⟨.nil, n, []⟩
  | .seq a b, n =>
    let r := upd σ pol a n
    let s := upd σ pol b r.n
    ⟨.seq r.i s.i, s.n, r.log ++ s.log⟩
  | .dom id a e m, n =>
    if m.stale σ then ⟨.dom id a e (e.run σ), n, [.write id (e.run σ)]⟩ else ⟨.dom id a e m, n, []⟩
  | .elem id t o k, n => let r := upd σ pol k n; ⟨.elem id t o r.i, r.n, r.log⟩
  | .eff id true nm e (some m), n =>
    if m.stale σ then ⟨.eff id true nm e (some (e.run σ)), n, [.tear id nm, .run id nm (e.run σ)]⟩
    else ⟨.eff id true nm e (some m), n, []⟩
  | .eff id p nm e m, n => ⟨.eff id p nm e m, n, []⟩
  | .comp id nm v b, n => let r := upd σ pol b n; ⟨.comp id nm v r.i, r.n, r.log⟩
  | .block id s has frag ms slot, n =>
    if dirty σ ms then
      let q := s.run σ (pol id) ms n
      match slot.find q.key with
      | some b =>
        let r := updS σ pol (some b) slot (n + 1)
        ⟨.block id s has frag q.ms r.s, r.n, runLog id q.evs ++ (r.tears ++ r.log)⟩
      | none =>
        if has q.sel then
          let c := mount σ (frag q.sel) (n + 1)
          let r := updS σ pol (some n) slot c.n
          ⟨.block id s has frag q.ms (r.s.snoc n q.key c.i), r.n, runLog id q.evs ++ (c.log ++ (r.tears ++ r.log))⟩
        else
          let r := updS σ pol (some n) slot (n + 1)
          ⟨.block id s has frag q.ms r.s, r.n, runLog id q.evs ++ (r.tears ++ r.log)⟩
    else
      let r := updS σ pol none slot n
      ⟨.block id s has frag ms r.s, r.n, r.tears ++ r.log⟩
/-- Steps 2 and 4 of sec-updatebranchslot when the block effect has run and selected the branch `some b`
    (a selected branch that is outroing is resumed; every other branch is paused, and destroyed at once if
    it has no outros), and the traversal of the selected branch. With `none` the block effect has not run: the
    traversal goes on in the branch that is not outroing. -/
def updS (σ : Store) (pol : Nat → Nat → Bool) (sel : Option Nat) : Slot → Nat → OutS
  | .nil, n => ⟨.nil, n, [], []⟩
  | .cons b k o c r, n =>
    if sel.elim (!o) (· == b) then
      let c' := upd σ pol c n
      let r' := updS σ pol sel r c'.n
      ⟨.cons b k false c'.i r'.s, r'.n, r'.tears, c'.log ++ r'.log⟩
    else
      let r' := updS σ pol sel r n
      if o then ⟨.cons b k true c r'.s, r'.n, r'.tears, r'.log⟩
      else if hasOut c then ⟨.cons b k true c r'.s, r'.n, r'.tears, r'.log⟩
      else ⟨r'.s, r'.n, tears c ++ r'.tears, r'.log⟩
end

/-! ## The user effects of a flush -/

mutual
/-- RunUserEffects (sec-runusereffects), after the traversal: each `$effect` that is not in an outroing
    branch and has not run, or read a signal that has changed, in tree order: its teardown, then its
    function. -/
def post (σ : Store) : Inst → Inst × List Ev
  | .nil => (.nil, [])
  | .seq a b => (.seq (post σ a).1 (post σ b).1, (post σ a).2 ++ (post σ b).2)
  | .dom id a e m => (.dom id a e m, [])
  | .elem id t o k => (.elem id t o (post σ k).1, (post σ k).2)
  | .eff id false nm e none => (.eff id false nm e (some (e.run σ)), [.run id nm (e.run σ)])
  | .eff id false nm e (some m) =>
    if m.stale σ then (.eff id false nm e (some (e.run σ)), [.tear id nm, .run id nm (e.run σ)])
    else (.eff id false nm e (some m), [])
  | .eff id true nm e m => (.eff id true nm e m, [])
  | .comp id nm v b => (.comp id nm v (post σ b).1, (post σ b).2)
  | .block id s has frag ms slot => (.block id s has frag ms (postS σ slot).1, (postS σ slot).2)
/-- The user effects of the branches that are not outroing. -/
def postS (σ : Store) : Slot → Slot × List Ev
  | .nil => (.nil, [])
  | .cons b k o c r =>
    if o then (.cons b k o c (postS σ r).1, (postS σ r).2)
    else (.cons b k o (post σ c).1 (postS σ r).1, (post σ c).2 ++ (postS σ r).2)
end

/-! ## The end of an outro -/

mutual
/-- The outro transitions of the branch `x` have finished: the branch, if it is outroing, is removed and
    destroyed (step 4.b.ii of sec-updatebranchslot). -/
def fin (x : Nat) : Inst → Inst × List Ev
  | .seq a b => (.seq (fin x a).1 (fin x b).1, (fin x a).2 ++ (fin x b).2)
  | .elem id t o k => (.elem id t o (fin x k).1, (fin x k).2)
  | .comp id nm v b => (.comp id nm v (fin x b).1, (fin x b).2)
  | .block id s has frag ms slot => (.block id s has frag ms (finS x slot).1, (finS x slot).2)
  | i => (i, [])
/-- The end of an outro in a slot. -/
def finS (x : Nat) : Slot → Slot × List Ev
  | .nil => (.nil, [])
  | .cons b k o c r =>
    if o && b == x then ((finS x r).1, tears c ++ (finS x r).2)
    else (.cons b k o (fin x c).1 (finS x r).1, (fin x c).2 ++ (finS x r).2)
end

/-! ## Runs of the machine -/

/-- The state of the machine: the rendered component, the signals, the next free identity, and everything
    that has happened. -/
structure World where
  i : Inst
  σ : Store
  n : Nat
  hist : List Ev

/-- Whether an assignment changes a signal (sec-internalset): not StrictlyEqual, and in legacy mode the
    comparison of `svelte/legacy` (every assignment of an object or function is a change, NaN is equal to
    NaN). -/
def changes (legacy : Bool) (old new : JV) : Bool :=
  if legacy then typeOf old == .object || !sameValueZero old new else !strictEq old new

/-- The assignment of a value to a signal: a new version if the signal changes (sec-internalset). -/
def Store.set (σ : Store) (legacy : Bool) (s : Nat) (v : JV) : Store :=
  if changes legacy (σ.val s) v then
    { val := fun x => if x = s then v else σ.val x, ver := fun x => if x = s then σ.ver s + 1 else σ.ver x }
  else σ

/-- What can happen: a source is assigned; the value of a derived is computed again; a flush, with a policy
    for the reuse of tests; the end of the outros of a branch. -/
inductive Op where
  | set (legacy : Bool) (s : Nat) (v : JV)
  | derive (legacy : Bool) (s : Nat) (e : Ex)
  | flush (pol : Nat → Nat → Bool)
  | finish (branch : Nat)

/-- The traversal of a flush of a state. -/
def World.trav (W : World) (pol : Nat → Nat → Bool) : Out := upd W.σ pol W.i W.n

/-- The log of a flush: the traversal, then the user effects. -/
def World.flushLog (W : World) (pol : Nat → Nat → Bool) : List Ev := (W.trav pol).log ++ (post W.σ (W.trav pol).i).2

/-- One step of the machine. -/
def World.step (W : World) : Op → World
  | .set l s v => { W with σ := W.σ.set l s v }
  | .derive l s e => { W with σ := W.σ.set l s (e.run W.σ).val }
  | .flush pol => ⟨(post W.σ (W.trav pol).i).1, W.σ, (W.trav pol).n, W.hist ++ W.flushLog pol⟩
  | .finish x => ⟨(fin x W.i).1, W.σ, W.n, W.hist ++ (fin x W.i).2⟩

/-- The component is mounted (sec-mount): it is instantiated, then its user effects run. -/
def boot (t : Tpl) (σ : Store) : World :=
  let r := mount σ t 0
  ⟨(post σ r.i).1, σ, r.n, r.log ++ (post σ r.i).2⟩

/-- A state that the machine reaches from the mount of the template `t` with the signals `σ`. -/
def Reach (t : Tpl) (σ : Store) (W : World) : Prop := ∃ ops : List Op, W = ops.foldl World.step (boot t σ)

/-! ## The server -/

/-- The tests of an if block on the server (sec-if-block-server): the selected branch and the evaluations,
    from test number `i` on. The server has no earlier evaluations. -/
def serverTests (σ : Store) (i : Nat) : List Test → Option Nat × List (Nat × Memo)
  | [] => (none, [])
  | t :: ts =>
    let m := t.e.run σ
    if toBool m.val then (some i, [(i, m)])
    else ((serverTests σ (i + 1) ts).1, (i, m) :: (serverTests σ (i + 1) ts).2)

/-- What server rendering of a template evaluates: the tests of its if blocks and the scripts of its
    components, but no key expression (key.server.no-evaluation) and no effect. The events carry the
    identity 0, except that a block is identified by its number in the order of rendering. -/
def server (σ : Store) : Tpl → Nat → Nat × List Ev
  | .nil, n => (n, [])
  | .seq a b, n => ((server σ b (server σ a n).1).1, (server σ a n).2 ++ (server σ b (server σ a n).1).2)
  | .dom _ e, n => (n, [.write 0 (e.run σ)])
  | .elem _ _ k, n => server σ k n
  | .eff _ _ _, n => (n, [])
  | .comp nm i body, n => ((server σ (body (i.run σ).val) n).1, .init 0 nm (i.run σ).val :: (server σ (body (i.run σ).val) n).2)
  | .block (.key _ _) _ frag, n => server σ (frag 0) (n + 1)
  | .block (.ifs ts) has frag, n =>
    let c := serverTests σ 0 ts
    let sel := c.1.getD ts.length
    if has sel then ((server σ (frag sel) (n + 1)).1, runLog n c.2 ++ (server σ (frag sel) (n + 1)).2)
    else (n + 1, runLog n c.2)

end SvelteRender.Pkg09ControlFlow07
