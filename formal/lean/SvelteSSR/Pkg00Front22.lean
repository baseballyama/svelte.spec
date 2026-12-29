/-
  Annex D.7 (SvelteSSR), work package 00-front-22: the machine for whole components without the limits of `App.ok`
  (conformance.runtime.client, conformance.profile.hydration).

  The machine runs the templates `Tm` of package 00-front-11, to which package 00-front-19 translates `Sx`. It has what
  decides in the document which effects run, and when:

  * the signals of `Pkg00Front22Store.lean`: deriveds and item variables with versions, arrays with identities;
  * the [[Status]] of each effect (`Eff.st`). The effects with another status than `clean` are the ones that are scheduled
    ([[Scheduled]]), and `Eff.nx` is the status that a write of a user effect gives an effect for the next batch
    ([[Unprocessed]], step 3 of sec-scheduleeffect);
  * the traversal as rounds (`round`): `resN` marks the branches with a scheduled effect (sec-resolveroots) and `stp` visits
    the effects in them, one after the other, in tree order; an `{#each}` without keys writes its item variables, which
    schedules effects, and then the batch traverses the tree again (`rounds`, step 5.d of sec-processbatch);
  * the [[Reactions]] of each signal (`Sto.ed`, `Sto.sync`), and eager blocks (`Eff.eag`, `eloop`): a block whose source a user effect
    writes runs again right after that effect, in the order in which MarkReactions finds the blocks in these lists (`Sto.walk`,
    sec-runeagerblocks). The branches that it deselects are skipped (`skip`) and stay in the document, new ones are not
    shown, and the commit of the next batch changes the document (`comN`).

  One operation on the tree finds the first effect to visit and says what the rest of the tree becomes when the writes are
  marked (`Res.n`). `Mk` is a change of the records of a tree, such as the marks of MarkReactions (`markM`).

  Simplifications: see spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg00Front22Store
import Std.Data.HashSet.Lemmas

namespace SvelteSSR.Pkg00Front22

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front23

set_option autoImplicit false

deriving instance DecidableEq for CAct
deriving instance DecidableEq for Spec

/-! ## Effects -/

/-- [[Status]] (sec-reactivity-reactions). -/
inductive Stat where
  | clean | maybe | dirty
deriving DecidableEq, Repr, Inhabited

/-- What the scheduling knows of an effect: its status, the status that the next batch gives it, its dependencies,
    whether the traversal still has to visit it, and whether it is in EagerBlocks (`some 1`, or `some 0` if RunEagerBlocks has reached it). -/
structure Eff where
  st : Stat
  nx : Option Stat := none
  deps : Deps := []
  todo : Bool := false
  eag : Option Nat := none
deriving Repr, Inhabited

/-- A template effect or a block effect: a name (of an attribute), an expression, and its value at the last run. -/
structure Rec where
  name : String := ""
  e : CE
  x : Eff
  v : V
deriving Repr, Inhabited

/-- The promise in the expression of the block for what a component creates after a `$effect.pre` (package 00-front-26). No program has it. -/
def restP : Nat := 4294967291

/-- The block for what a component creates after a `$effect.pre`. It is no block of the program: its content is in the branch around it, and is created with that. -/
def isRest : CE → Bool
  | .eq _ (.cond _ _ (.lit (.prom n))) => n = restP
  | _ => false

/-- Another effect. A user effect that has not run is `dirty`. -/
structure ENd where
  spec : Spec
  ran : Bool
  x : Eff
deriving Repr

/-- The kind of a block: `{#if}` with its two branches (keys 0 and 1), `{#each}` with its body. -/
inductive Blk where
  | ifb (a b : List Tm)
  | each (keyed : Bool) (body : List Tm)
deriving Repr, Inhabited

/-- The keys of the branches that a block selects for a value. -/
def Blk.keys : Blk → Val → List Nat
  | .ifb _ _, v => [if v.truthy then 0 else 1]
  | .each keyed _, v => keysOf keyed v

/-- The fragment of a branch. -/
def Blk.body : Blk → Nat → List Tm
  | .ifb a b, k => if k = 0 then a else b
  | .each _ body, _ => body

/-- The scope of a branch of the block at `L` with the expression `e`. -/
def Blk.env : Blk → Path → Env → CE → Nat → Env
  | .ifb _ _, _, env, _, _ => env
  | .each keyed _, L, env, e, k => env ++ [itemOf L keyed e k]

/-- The item variable of a branch, if it is a source that the block writes. -/
def Blk.var : Blk → Path → CE → Nat → Option CE
  | .each false _, L, e, k => some (.memo (L ++ [k], 0) (.nth e k))
  | _, _, _, _ => none

/-- A node of the mounted component. `born` is WriteVersion when it was created. A block has [[CommitActions]] in the
    current batch if `pend`; a branch (`item`) is in the document if `shown`, and skipped by the current batch if `skip`. -/
inductive Nd where
  | text (r : Rec)
  | el (tag : EName) (as : List Rec) (click : List (Hnd (List CAct))) (kids : List Nd)
  | blk (b : Blk) (L : Path) (env : Env) (born : Nat) (pend : Bool) (r : Rec) (items : List Nd)
  | item (k born : Nat) (shown skip : Bool) (kids : List Nd)
  | inst (L : Path) (born : Nat) (pres : List ENd) (tpl : List Nd) (lates : List ENd)

/-- The expressions of a function as one expression. -/
def fnExp : List CAct → CE
  | [] => .lit .undef
  | .log _ e :: as => .cat e (fnExp as)
  | .set _ e :: as => .cat e (fnExp as)
  | .skip :: as => fnExp as

/-- The expression of an effect. -/
def ENd.e (x : ENd) : CE := fnExp x.spec.fn

/-! ## Marks -/

/-- A change of the records of a tree. -/
structure Mk where
  r : Rec → Rec
  b : Rec → Rec
  e : ENd → ENd

mutual
/-- The change at each record. -/
def Nd.map (m : Mk) : Nd → Nd
  | .text r => .text (m.r r)
  | .el tag as click kids => .el tag (as.map m.r) click (mapL m kids)
  | .blk b L env n p r items => .blk b L env n p (m.b r) (mapL m items)
  | .item k n s h kids => .item k n s h (mapL m kids)
  | .inst L n pres tpl lates => .inst L n (pres.map m.e) (mapL m tpl) (lates.map m.e)

/-- `Nd.map` of each node. -/
def mapL (m : Mk) : List Nd → List Nd
  | [] => []
  | n :: ns => n.map m :: mapL m ns
end

/-- When a write is made: outside of a flush, during a traversal (by a block), or while the batch commits (by a user
    effect or a block that it re-runs). -/
inductive Phase where
  | out | trav | user
deriving DecidableEq, Repr

/-- The status `old` after a mark with `s`, which does not weaken it. -/
def Stat.up (s : Stat) (old : Stat) : Stat := if old = .dirty ∨ s = .clean then old else s

/-- MarkReactions (sec-markreactions) with ScheduleEffect (sec-scheduleeffect) for one effect that the writes `ws`
    reach:
    * outside of a flush it becomes `maybe-dirty` (step 4 of ScheduleEffect);
    * during the traversal it gets the status of the change;
    * while a batch commits, the status is for the next batch (step 3.b of ScheduleEffect); a block effect also gets it now
      and is then in EagerBlocks (step 1.d.i of MarkReactions); `Sto.walk` gives the order. -/
def Eff.mark (p : Phase) (blk : Bool) (S : Sto) (ws : List CE) (e : CE) (x : Eff) : Eff :=
  if hits S ws e x.deps then
    let s : Stat := if x.deps.any (fun d => ws.contains d.1) then .dirty else .maybe
    match p with
    | .out => { x with st := Stat.up .maybe x.st }
    | .trav => { x with st := Stat.up s x.st }
    | .user =>
      if x.st = .dirty then x
      else { x with nx := some (Stat.up .maybe (x.nx.getD .clean)), st := if blk then s else x.st, eag := if blk then x.eag.or (some 1) else x.eag }
  else x

/-- The marks that the writes `ws` make, for the state `S` before them. -/
def markM (p : Phase) (S : Sto) (ws : List CE) : Mk :=
  ⟨fun r => { r with x := r.x.mark p false S ws r.e }, fun r => { r with x := r.x.mark p true S ws r.e },
    fun x => { x with x := x.x.mark p false S ws x.e }⟩

mutual
/-- Some record has the property. -/
def Nd.any (f : CE → Eff → Bool) : Nd → Bool
  | .text r => f r.e r.x
  | .el _ as _ kids => as.any (fun r => f r.e r.x) || anyL f kids
  | .blk _ _ _ _ _ r items => f r.e r.x || anyL f items
  | .item _ _ _ _ kids => anyL f kids
  | .inst _ _ pres tpl lates => pres.any (fun x => f x.e x.x) || anyL f tpl || lates.any (fun x => f x.e x.x)

/-- `Nd.any` of some node. -/
def anyL (f : CE → Eff → Bool) : List Nd → Bool
  | [] => false
  | n :: ns => n.any f || anyL f ns
end

/-! ## The reactions of the signals -/

/-- The pairs of the lists of reactions that belong to an effect with the expression `e` and the dependencies `ds`, or its deriveds. -/
abbrev Edges := List (CE × Rn)

/-- What the reads of an effect connect (step 3 of sec-get): the deriveds that it read. -/
def touchE (S : Sto) (e : CE) (ds : Deps) : Edges := ds.flatMap fun d => (List.lookup d.1 (conT S e)).getD []

/-- What CommitDependencies adds for an effect with the name `r` (sec-commitdependencies). -/
def linkE (r : Rn) (ds : Deps) : Edges := ds.map fun d => (d.1, r)

/-- Both for the effects of a list, with their numbers from `j`. -/
def edgesOf {α : Type} (S : Sto) (L : Path) (born : Nat) (f : α → CE × Eff) : Nat → List α → Edges
  | _, [] => []
  | j, x :: xs => touchE S (f x).1 (f x).2.deps ++ linkE (.eff L born j) (f x).2.deps ++ edgesOf S L born f (j + 1) xs

mutual
/-- The pairs of all effects of the node at `L`, in the order in which its creation appends them, and those of the template effects,
    which come after the other nodes of the fragment. A block adds itself when its content is there, at the end of its run. `born` is
    that of the branch or instance around the node. -/
def Nd.edges (S : Sto) (L : Path) (born : Nat) : Nd → Edges × Edges
  | .text r => ([], edgesOf S L born (fun r : Rec => (r.e, r.x)) 0 [r])
  | .el _ as _ kids => let k := edgesL S L born 0 kids; (k.1, edgesOf S L born (fun r : Rec => (r.e, r.x)) 0 as ++ k.2)
  | .blk _ L' _ n _ r items => (touchE S r.e r.x.deps ++ edgesI S L' items ++ linkE (.blk (L', n)) r.x.deps, [])
  | .item k n _ _ kids => let w := edgesL S (L ++ [k]) n 0 kids; (w.1 ++ w.2, [])
  | .inst L' n pres tpl lates =>
    let w := edgesL S L' n 0 tpl
    (edgesOf S L' n (fun x : ENd => (x.e, x.x)) 0 pres ++ w.1 ++ w.2 ++ edgesOf S L' n (fun x : ENd => (x.e, x.x)) pres.length lates, [])

/-- `Nd.edges` of a fragment from position `i`. -/
def edgesL (S : Sto) (L : Path) (born : Nat) : Nat → List Nd → Edges × Edges
  | _, [] => ([], [])
  | i, n :: ns => let x := n.edges S (L ++ [i]) born; let y := edgesL S L born (i + 1) ns; (x.1 ++ y.1, x.2 ++ y.2)

/-- `Nd.edges` of the branches of the block at `L`. -/
def edgesI (S : Sto) (L : Path) : List Nd → Edges
  | [] => []
  | n :: ns => let x := n.edges S L 0; x.1 ++ x.2 ++ edgesI S L ns
end

/-- All pairs that a tree needs. -/
def Nd.links (S : Sto) (n : Nd) : Edges := (n.edges S [] 0).1 ++ (n.edges S [] 0).2

/-- CommitDependencies and RemoveReaction (sec-commitdependencies, sec-removereaction) for what a step did to the tree: the pairs that
    are still needed stay, in their order; new ones are appended, first those of deriveds that were connected before and ran again, then
    the others in the order of `Nd.edges`. -/
def Sto.sync (S : Sto) (n : Nd) : Sto :=
  let w := n.links S
  let kept := S.ed.filter (w.contains ·)
  let new := (w.filter (!kept.contains ·)).eraseDups
  let old : CE × Rn → Bool := fun e => match e.2 with | .der d => S.ed.any (·.1 == d) | _ => false
  { S with ed := kept ++ (new.filter old ++ new.filter (!old ·)) }

/-- A hash of an expression, for the sets of `Sto.syncFast`. Most expressions are sources. -/
def hashCE : CE → UInt64
  | .get s => mixHash (hash s) 3
  | .memo s _ => mixHash (hash s) 5
  | .prop e => mixHash (hashCE e) 7
  | .nth e i => mixHash (hashCE e) (hash i)
  | .un _ e => mixHash (hashCE e) 11
  | .add a b => mixHash (hashCE a) (hashCE b)
  | .cat a b => mixHash (hashCE a) (hashCE b)
  | .eq a b => mixHash (hashCE a) (hashCE b)
  | .cond c a b => mixHash (hashCE c) (mixHash (hashCE a) (hashCE b))
  | .lit _ => 13

/-- A hash of a pair of a list of [[Reactions]]. -/
def hashEd (e : CE × Rn) : UInt64 := mixHash (hashCE e.1) (match e.2 with
  | .eff L b j => mixHash (hash L) (mixHash (hash b) (hash j))
  | .der d => mixHash (hashCE d) 17
  | .blk n => mixHash (hash n) 19)

instance : Hashable (CE × Rn) := ⟨hashEd⟩

/-- `Sto.sync` with sets instead of lists. -/
def Sto.syncFast (S : Sto) (n : Nd) : Sto :=
  let w := n.links S
  let ws := Std.HashSet.ofList w
  let kept := S.ed.filter (ws.contains ·)
  let ks := Std.HashSet.ofList kept
  let new := (w.filter (!ks.contains ·)).eraseDups
  let old : CE × Rn → Bool := fun e => match e.2 with | .der d => S.ed.any (·.1 == d) | _ => false
  { S with ed := kept ++ (new.filter old ++ new.filter (!old ·)) }

/-- The compiled program uses the sets: the result is the same. -/
@[csimp] theorem sync_fast : @Sto.sync = @Sto.syncFast := by
  funext S n
  simp only [Sto.sync, Sto.syncFast, Std.HashSet.contains_ofList]

/-! ## Functions -/

/-- The result of a function: the state, the logs, the dependencies, the sources written. -/
structure FOut where
  S : Sto
  evs : List Ev
  deps : Deps
  ws : List CE

/-- The statements of a function. Only with `w` does it write; an assigned value is read in `untrack`. -/
def runFn (t : Option Tag) (w : Bool) : List CAct → Sto → FOut
  | [], S => ⟨S, [], [], []⟩
  | .log l e :: as, S =>
    let q := run e S
    let r := runFn t w as q.1
    ⟨r.S, .log t l q.2.1.v :: r.evs, q.2.2 ++ r.deps, r.ws⟩
  | .set s e :: as, S =>
    if w then
      let q := run e S
      let p := q.1.set (.get s) q.2.1
      let r := runFn t w as p.1
      ⟨r.S, r.evs, r.deps, p.2 ++ r.ws⟩
    else runFn t w as S
  | .skip :: as, S => runFn t w as S

/-- The teardown of an effect that has run (sec-runteardown), and the callback of `onDestroy`. -/
def ENd.stop (x : ENd) : List Ev :=
  if x.ran && (x.spec.td || x.spec.k == .destroy) then [.stop x.spec.t x.spec.l] else []

/-- The function of a `pre` effect runs. -/
def runP (s : Spec) (S : Sto) : Sto × List Ev × ENd :=
  let r := runFn (some s.t) false s.fn S
  (r.S, .pre s.t s.l :: r.evs, ⟨s, true, ⟨.clean, none, r.deps, false, none⟩⟩)

/-! ## Creation -/

/-- The result of creating content: the state, the side effects, the content, and the sources that got a value. -/
structure Made (α : Type) where
  S : Sto
  evs : List Ev
  n : α
  ws : List CE

/-- A template effect or a block effect after its first run. -/
def newRec (name : String) (e : CE) (S : Sto) : Sto × Rec :=
  let q := run e S
  (q.1, ⟨name, e, ⟨.clean, none, q.2.2, false, none⟩, q.2.1⟩)

/-- The attributes of a new element. -/
def newAs (env : Env) : List (String × Exp) → Sto → Sto × List Rec
  | [], S => (S, [])
  | a :: as, S =>
    let x := newRec a.1 (a.2.close env) S
    let y := newAs env as x.1
    (y.1, x.2 :: y.2)

/-- The effects that a script has created. -/
abbrev Effs := List ENd × List ENd

/-- The instance script of the instance at `L` from statement `j` (sec-instantiatecomponent). The value of a `$state`
    variable is a write that marks whoever has read it, which nobody has. -/
def runSc (L : Path) : Nat → Env → List Stmt → Sto → Made Effs
  | _, _, [], S => ⟨S, [], ([], []), []⟩
  | j, env, s :: ss, S =>
    let env' := s.bind L env
    match s with
    | .state e =>
      let q := run (e.close env) S
      let r := runSc L (j + 1) env' ss (q.1.put (.get (L, env.length)) q.2.1)
      { r with ws := .get (L, env.length) :: r.ws }
    | .derived _ => runSc L (j + 1) env' ss S
    | .log l e =>
      let q := run (e.close env) S
      let r := runSc L (j + 1) env' ss q.1
      { r with evs := .log (some (L, j)) l q.2.1.v :: r.evs }
    | .eff .pre l fn td =>
      let x := runP (specOf L j env .pre l fn td) S
      let r := runSc L (j + 1) env' ss x.1
      { r with evs := x.2.1 ++ r.evs, n := ((markM .trav x.1 r.ws).e x.2.2 :: r.n.1, r.n.2) }
    | .eff k l fn td =>
      let r := runSc L (j + 1) env' ss S
      { r with n := (r.n.1, ⟨specOf L j env k l fn td, false, ⟨.dirty, none, [], false, none⟩⟩ :: r.n.2) }

/-- Do `f` for each key, in order. What a later one writes marks the earlier ones. -/
def mkKeys (f : Nat → Sto → Made Nd) : List Nat → Sto → Made (List Nd)
  | [], S => ⟨S, [], [], []⟩
  | k :: ks, S =>
    let x := f k S
    let y := mkKeys f ks x.S
    ⟨y.S, x.evs ++ y.evs, x.n.map (markM .trav x.S y.ws) :: y.n, x.ws ++ y.ws⟩

/-- The first value of the item variable of a branch. -/
def putVar (o : Option CE) (v : V) (k : Nat) (S : Sto) : Sto × List CE :=
  match o with
  | some c => (S.put c ⟨v.v.nth k, none⟩, [c])
  | none => (S, [])

mutual
/-- The creation of a template node at `L` (sec-instantiatefragment). -/
def inst : Tm → Path → Env → Sto → Made Nd
  | .text e, _, env, S => let x := newRec "" (e.close env) S; ⟨x.1, [], .text x.2, []⟩
  | .el tag as click kids, L, env, S =>
    let a := newAs env as S
    let r := instL kids L 0 env a.1
    ⟨r.S, r.evs, .el (tag.name env) (a.2.map (markM .trav a.1 r.ws).r) (closeOn env click) r.n, r.ws⟩
  | .ifb c a b, L, env, S =>
    let x := newRec "" (c.close env) S
    let k := if x.2.v.v.truthy then 0 else 1
    let r := if x.2.v.v.truthy then instL a (L ++ [0]) 0 env x.1 else instL b (L ++ [1]) 0 env x.1
    ⟨r.S, r.evs, .blk (.ifb a b) L env S.now false ((markM .trav x.1 r.ws).b x.2) [.item k S.now true false r.n], r.ws⟩
  | .each keyed c body, L, env, S =>
    let e := c.close env
    let x := newRec "" e S
    let r := mkKeys (fun k S =>
      let p := putVar ((Blk.each keyed body).var L e k) x.2.v k S
      let r := instL body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) p.1
      ⟨r.S, r.evs, .item k S.now true false r.n, p.2 ++ r.ws⟩) (keysOf keyed x.2.v.v) x.1
    ⟨r.S, r.evs, .blk (.each keyed body) L env S.now false ((markM .trav x.1 r.ws).b x.2) r.n, r.ws⟩
  | .comp props script body, L, env, S =>
    let penv := propEnv env props
    let x := runSc L 0 penv script S
    let r := instL body L 0 (scriptEnv L penv script) x.S
    let m := markM .trav x.S r.ws
    ⟨r.S, x.evs ++ r.evs, .inst L S.now (x.n.1.map m.e) r.n (x.n.2.map m.e), x.ws ++ r.ws⟩

/-- The nodes of a fragment at `L` from position `i`. -/
def instL : List Tm → Path → Nat → Env → Sto → Made (List Nd)
  | [], _, _, _, S => ⟨S, [], [], []⟩
  | t :: ts, L, i, env, S =>
    let x := inst t (L ++ [i]) env S
    let y := instL ts L (i + 1) env x.S
    ⟨y.S, x.evs ++ y.evs, x.n.map (markM .trav x.S y.ws) :: y.n, x.ws ++ y.ws⟩
end

/-- The branch with key `k` of a block, for the value `v` of its expression. -/
def mkItem (b : Blk) (L : Path) (env : Env) (e : CE) (v : V) (shown : Bool) (k : Nat) (S : Sto) : Made Nd :=
  let p := putVar (b.var L e k) v k S
  let r := instL (b.body k) (L ++ [k]) 0 (b.env L env e k) p.1
  ⟨r.S, r.evs, .item k S.now shown false r.n, p.2 ++ r.ws⟩

/-! ## The document -/

mutual
/-- The DOM nodes of a node, without comments; the special elements stand at their places (`domN` of package 00-front-11). A
    branch that is not shown is outside of the document. -/
def Nd.dom : Nd → List (DNode Unit)
  | .text r => stripList (leaf r.e r.v.v.text)
  | .el tag as _ kids => [.element tag.ns tag.name.toList (attrsDom (as.map fun r => (r.name, r.v.v))) [] (domL kids)]
  | .blk _ _ _ _ _ _ items => domL items
  | .item _ _ s _ kids => if s then domL kids else []
  | .inst _ _ _ tpl _ => domL tpl

/-- `Nd.dom` of a list, in order. -/
def domL : List Nd → List (DNode Unit)
  | [] => []
  | n :: ns => n.dom ++ domL ns
end

mutual
/-- DestroyEffect of the effects of a node, in tree order (sec-destroyeffect). -/
def Nd.stop : Nd → List Ev
  | .text _ => []
  | .el _ _ _ kids => stopL kids
  | .blk _ _ _ _ _ _ items => stopL items
  | .item _ _ _ _ kids => stopL kids
  | .inst _ _ pres tpl lates => pres.flatMap ENd.stop ++ stopL tpl ++ lates.flatMap ENd.stop

/-- `Nd.stop` of a list. -/
def stopL : List Nd → List Ev
  | [] => []
  | n :: ns => n.stop ++ stopL ns
end

mutual
/-- The effects that are not `pre` effects, in tree order. -/
def Nd.specs : Nd → List Spec
  | .text _ => []
  | .el _ _ _ kids => specsL kids
  | .blk _ _ _ _ _ _ items => specsL items
  | .item _ _ _ _ kids => specsL kids
  | .inst _ _ _ tpl lates => specsL tpl ++ lates.map (·.spec)

/-- `Nd.specs` of a list. -/
def specsL : List Nd → List Spec
  | [] => []
  | n :: ns => n.specs ++ specsL ns
end

/-! ## Branches of a block -/

/-- The key of a branch. -/
def Nd.key : Nd → Nat
  | .item k _ _ _ _ => k
  | _ => 0

/-- The branch is skipped. -/
def Nd.skipped : Nd → Bool
  | .item _ _ _ h _ => h
  | _ => false

/-- The branch in the document and selected (`show`), or selected or not without a change of the document. -/
def Nd.show : Nd → Nd
  | .item k n _ _ kids => .item k n true false kids
  | n => n

/-- The branch becomes skipped, or no longer. -/
def Nd.skipIf (h : Bool) : Nd → Nd
  | .item k n s _ kids => .item k n s h kids
  | n => n

/-- The branches for the keys `ks`, in this order, all in the document. -/
def pick (ks : List Nat) (items : List Nd) : List Nd := ks.filterMap fun k => (items.find? fun n => n.key = k).map Nd.show

/-- The item variables of the branches that stay get their values (step 3.d.v of sec-createeachblock). -/
def setVars (b : Blk) (L : Path) (e : CE) (v : V) : List Nat → Sto → Sto × List CE
  | [], S => (S, [])
  | k :: ks, S =>
    let p := match b.var L e k with
      | some c => S.set c ⟨v.v.nth k, none⟩
      | none => (S, [])
    let r := setVars b L e v ks p.1
    (r.1, p.2 ++ r.2)

/-- What a visit gives: the state, the side effects, the tree when the marks of the writes are made in what is not new,
    the sources written, whether a branch that was skipped is selected again (sec-unskipbranch), and the user effects that
    are collected. -/
structure Res (α : Type) where
  S : Sto
  evs : List Ev
  n : Mk → α
  ws : List CE
  again : Bool
  tags : List Spec

/-- The function of a block effect: the new value selects branches (sec-updatebranchslot, sec-createeachblock). In an
    `eager` re-run (sec-runeagerblocks), after which `ea` is its mark in EagerBlocks, the document stays, and the branches that are not selected are skipped. Otherwise
    the new branches are created, then those that are not selected are destroyed. -/
def runB (eager : Bool) (ea : Option Nat) (b : Blk) (L : Path) (env : Env) (born : Nat) (r : Rec) (items : List Nd) (S : Sto) : Res Nd :=
  let q := run r.e S
  let ks := b.keys q.2.1.v
  let has := fun k => items.any fun n => n.key = k
  let w := setVars b L r.e q.2.1 (ks.filter has) q.1
  let c := mkKeys (mkItem b L env r.e q.2.1 (!eager)) (ks.filter fun k => !has k) w.1
  let gone := items.filter fun n => !ks.contains n.key
  let r' : Rec := { r with x := ⟨.clean, r.x.nx, q.2.2, false, ea⟩, v := q.2.1 }
  { S := c.S, ws := w.2 ++ c.ws
    evs := c.evs ++ if eager then [] else stopL gone
    n := fun m =>
      let old := mapL m items
      let me := (markM .trav q.1 (w.2 ++ c.ws)).b r'
      if eager then .blk b L env born true me (old.map (fun n => n.skipIf (!ks.contains n.key)) ++ c.n)
      else .blk b L env born false me (pick ks (old ++ c.n))
    again := !eager && items.any fun n => n.skipped && ks.contains n.key
    tags := if eager then [] else specsL c.n }

/-! ## Visits -/

/-- IsDirty (sec-isdirty). -/
def dec (e : CE) (x : Eff) (S : Sto) : Sto × Bool :=
  match x.st with
  | .clean => (S, false)
  | .dirty => (S, true)
  | .maybe => chk (subs e) x.deps S

/-- The effect is not dirty: it is clean and has been visited. -/
def Eff.calm (x : Eff) : Eff := { x with st := .clean, todo := false }

/-- The visit of a template effect (step 2.e of sec-traverseeffecttree). -/
def visR (S : Sto) (r : Rec) : Sto × Rec :=
  let d := dec r.e r.x S
  if d.2 then
    let q := run r.e d.1
    (q.1, { r with x := ⟨.clean, r.x.nx, q.2.2, false, none⟩, v := q.2.1 })
  else (d.1, { r with x := r.x.calm })

/-- The visit of a `pre` effect: its teardown, then its function (sec-runeffect). -/
def visP (S : Sto) (x : ENd) : Sto × List Ev × ENd :=
  let d := dec x.e x.x S
  if d.2 then
    let r := runP x.spec d.1
    (r.1, x.stop ++ r.2.1, r.2.2)
  else (d.1, [], { x with x := x.x.calm })

/-- The first element with a property. -/
def split {α : Type} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | a :: as => if p a then some ([], a, as) else (split p as).map fun r => (a :: r.1, r.2)

mutual
/-- The names of the blocks in EagerBlocks that RunEagerBlocks still has to reach, outside of the branches that are skipped. -/
def Nd.eags : Nd → List BName
  | .text _ => []
  | .el _ _ _ kids => eagsL kids
  | .blk _ L _ born _ r items => (if r.x.eag = some 1 then [(L, born)] else []) ++ eagsL items
  | .item _ _ _ h kids => if h then [] else eagsL kids
  | .inst _ _ _ tpl _ => eagsL tpl

/-- `Nd.eags` of a list. -/
def eagsL : List Nd → List BName
  | [] => []
  | n :: ns => n.eags ++ eagsL ns
end

/-- With `some k`: the block with the name `b` is in EagerBlocks, and is `k` or contains `k` (the chain of step 1.b of
    sec-runeagerblocks). -/
def aims (g : Option BName) (b : BName) (r : Rec) (items : List Nd) : Bool := match g with
  | none => false
  | some k => r.x.eag.isSome && ((b == k && r.x.eag == some 1) || (eagsL items).contains k)

/-- The mark of a block after its eager re-run: it stays in EagerBlocks, but an ancestor of the block `k` is removed. -/
def aimed (g : Option BName) (b : BName) : Option Nat := if some b == g then some 0 else none

mutual
/-- One step of TraverseEffectTree (sec-traverseeffecttree): the visit of the first effect of the tree that waits for it.
    With `g = some k`, one step of RunEagerBlocks (sec-runeagerblocks) for the block `k`: the re-run of its outermost ancestor in
    EagerBlocks, or of the block itself. Branches that are skipped are not entered. -/
def stp (g : Option BName) (S : Sto) : Nd → Option (Res Nd)
  | .text r => if g.isNone && r.x.todo then let q := visR S r; some ⟨q.1, [], fun _ => .text q.2, [], false, []⟩ else none
  | .el tag as click kids =>
    match if g.isSome then none else split (fun r => r.x.todo) as with
    | some (a, r, c) =>
      let q := visR S r
      some ⟨q.1, [], fun m => .el tag (a.map m.r ++ q.2 :: c.map m.r) click (mapL m kids), [], false, []⟩
    | none => (stpL g S kids).map fun q => { q with n := fun m => .el tag (as.map m.r) click (q.n m) }
  | .blk b L env born p r items =>
    if aims g (L, born) r items then some (runB true (aimed g (L, born)) b L env born r items S)
    else if g.isNone && r.x.todo then
      let d := dec r.e r.x S
      if d.2 then some (runB false none b L env born r items d.1)
      else some ⟨d.1, [], fun m => .blk b L env born p { r with x := r.x.calm } (mapL m items), [], false, []⟩
    else (stpL g S items).map fun q => { q with n := fun m => .blk b L env born p (m.b r) (q.n m) }
  | .item k born s h kids =>
    if h then none else (stpL g S kids).map fun q => { q with n := fun m => .item k born s h (q.n m) }
  | .inst L born pres tpl lates =>
    match if g.isSome then none else split (fun x => x.x.todo) pres with
    | some (a, x, c) =>
      let q := visP S x
      some ⟨q.1, q.2.1, fun m => .inst L born (a.map m.e ++ q.2.2 :: c.map m.e) (mapL m tpl) (lates.map m.e), [], false, []⟩
    | none => match stpL g S tpl with
      | some q => some { q with n := fun m => .inst L born (pres.map m.e) (q.n m) (lates.map m.e) }
      | none => match if g.isSome then none else split (fun x => x.x.todo) lates with
        | some (a, x, c) =>
          some ⟨S, [], fun m => .inst L born (pres.map m.e) (mapL m tpl)
            (a.map m.e ++ { x with x := { x.x with todo := false } } :: c.map m.e), [], false, [x.spec]⟩
        | none => none

/-- `stp` in a list: the first node that has one. -/
def stpL (g : Option BName) (S : Sto) : List Nd → Option (Res (List Nd))
  | [] => none
  | n :: ns => match stp g S n with
    | some q => some { q with n := fun m => q.n m :: mapL m ns }
    | none => (stpL g S ns).map fun q => { q with n := fun m => n.map m :: q.n m }
end

/-! ## Rounds -/

/-- The effect is scheduled in the current batch. -/
def Eff.busy (x : Eff) : Bool := x.st != .clean

/-- Sets the mark of the traversal. -/
def todoM (on : Bool) : Mk :=
  ⟨fun r => { r with x := { r.x with todo := on } }, fun r => { r with x := { r.x with todo := on } },
    fun x => { x with x := { x.x with todo := on } }⟩

mutual
/-- ResolveRoots (sec-resolveroots): the traversal enters a branch if an effect in it is scheduled, and then visits its
    effects. `on` says it for the branch around the node. -/
def resN (on : Bool) : Nd → Nd
  | .text r => .text ((todoM on).r r)
  | .el tag as click kids => .el tag (as.map (todoM on).r) click (resL on kids)
  | .blk b L env n p r items => .blk b L env n p ((todoM on).b r) (resL on items)
  | .item k n s h kids => .item k n s h (resL (anyL (fun _ x => x.busy) kids) kids)
  | .inst L n pres tpl lates => .inst L n (pres.map (todoM on).e) (resL on tpl) (lates.map (todoM on).e)

/-- `resN` of each node. -/
def resL (on : Bool) : List Nd → List Nd
  | [] => []
  | n :: ns => resN on n :: resL on ns
end

/-- The machine between two steps: the signals and the tree. -/
structure M where
  S : Sto
  t : Nd

/-- What a traversal has done: the machine, the side effects, CollectedEffects, and whether effects were scheduled. -/
structure TOut where
  m : M
  evs : List Ev
  coll : List Spec
  again : Bool

/-- The visits of a round, at most `n`. An effect that is already in CollectedEffects is not collected again (step 2.d). -/
def visits : Nat → TOut → TOut
  | 0, o => o
  | n + 1, o => match stp none o.m.S o.m.t with
    | none => o
    | some q =>
      let t := q.n (markM .trav o.m.S q.ws)
      visits n ⟨⟨q.S.sync t, t⟩, o.evs ++ q.evs, o.coll ++ q.tags.filter (!o.coll.contains ·),
          o.again || q.again || o.m.t.any fun e x => hits o.m.S q.ws e x.deps && x.st != .dirty⟩

mutual
/-- The number of effects. -/
def Nd.size : Nd → Nat
  | .text _ => 1
  | .el _ as _ kids => as.length + sizeL kids
  | .blk _ _ _ _ _ _ items => 1 + sizeL items
  | .item _ _ _ _ kids => sizeL kids
  | .inst _ _ pres tpl lates => pres.length + sizeL tpl + lates.length

/-- `Nd.size` of a list. -/
def sizeL : List Nd → Nat
  | [] => 0
  | n :: ns => n.size + sizeL ns
end

/-- One iteration of step 5 of ProcessBatch (sec-processbatch). Every visit takes one effect that existed when it started. -/
def round (m : M) : TOut :=
  visits m.t.size ⟨⟨m.S, resN (m.t.any fun _ x => x.busy) m.t⟩, [], [], false⟩

mutual
/-- An effect that is not a user effect, or a block, is scheduled, outside of the branches that are skipped. -/
def Nd.waitT : Nd → Bool
  | .text r => r.x.busy
  | .el _ as _ kids => as.any (·.x.busy) || waitTL kids
  | .blk _ _ _ _ _ r items => r.x.busy || waitTL items
  | .item _ _ _ h kids => !h && waitTL kids
  | .inst _ _ pres tpl _ => pres.any (·.x.busy) || waitTL tpl

/-- `Nd.waitT` of some node. -/
def waitTL : List Nd → Bool
  | [] => false
  | n :: ns => n.waitT || waitTL ns
end

/-- Step 5 of ProcessBatch: rounds until no effect is scheduled, at most `n` (batch.depth-limit). The last component says
    whether they ended. The user effects are those that the last round collected (step 5.d). -/
def rounds : Nat → M → TOut × Bool
  | 0, m => (⟨m, [], [], false⟩, false)
  | n + 1, m =>
    let o := round m
    if o.again || o.m.t.waitT then
      let r := rounds n o.m
      ({ r.1 with evs := o.evs ++ r.1.evs }, r.2)
    else (o, true)

mutual
/-- The [[CommitActions]] (step 8 of sec-processbatch): the document gets the branches that the block selected, and the
    others are destroyed. -/
def comN : Nd → List Ev × Nd
  | .text r => ([], .text r)
  | .el tag as click kids => let q := comL kids; (q.1, .el tag as click q.2)
  | .blk b L env n p r items =>
    let q := comL items
    if p then
      let ks := b.keys r.v.v
      (stopL (items.filter fun n => !ks.contains n.key) ++ q.1, .blk b L env n false r (pick ks q.2))
    else (q.1, .blk b L env n p r q.2)
  | .item k n s h kids => if h then ([], .item k n s h kids) else let q := comL kids; (q.1, .item k n s h q.2)
  | .inst L n pres tpl lates => let q := comL tpl; (q.1, .inst L n pres q.2 lates)

/-- `comN` of each node. -/
def comL : List Nd → List Ev × List Nd
  | [] => ([], [])
  | n :: ns => let x := comN n; let y := comL ns; (x.1 ++ y.1, x.2 :: y.2)
end

/-! ## User effects -/

mutual
/-- The effect with this specification, outside of the branches that are skipped (step 1.b of sec-runusereffects). -/
def Nd.find (s : Spec) : Nd → Option ENd
  | .text _ => none
  | .el _ _ _ kids => findL s kids
  | .blk _ _ _ _ _ _ items => findL s items
  | .item _ _ _ h kids => if h then none else findL s kids
  | .inst _ _ _ tpl lates => (findL s tpl).or (lates.find? fun x => decide (x.spec = s))

/-- `Nd.find` in a list. -/
def findL (s : Spec) : List Nd → Option ENd
  | [] => none
  | n :: ns => (n.find s).or (findL s ns)
end

/-- For each derived in an expression whether it is up to date. -/
def freshT (S : Sto) : CE → List (CE × Bool)
  | .lit _ | .get _ => []
  | .memo s e => if isSrc (.memo s e) then [] else
    let T := freshT S e
    (.memo s e, match S.dd (.memo s e) with
      | none => false
      | some ds => ds.all fun d => decide (S.ver d.1 = d.2) && (isSrc d.1 || (List.lookup d.1 T).getD false)) :: T
  | .prop e | .nth e _ | .un _ e => freshT S e
  | .add a b | .cat a b | .eq a b => freshT S a ++ freshT S b
  | .cond c a b => freshT S c ++ freshT S a ++ freshT S b

/-- The status of an effect after its own run, for the next batch (ScheduleSelfInvalidation, step 7 of sec-updatereaction):
    `dirty` if the run wrote a source that it read, or if a signal has another version than the run read; `maybe-dirty` if a
    derived that it read is not up to date. -/
def selfNx (S : Sto) (e : CE) (ds : Deps) (ws : List CE) : Option Stat :=
  if ds.any fun d => ws.contains d.1 || S.ver d.1 != d.2 then some .dirty
  else if ds.all fun d => isSrc d.1 || (List.lookup d.1 (freshT S e)).getD false then none
  else some .maybe

/-- The mark for the next batch after an effect's own run: one that the next batch has for it already stays (step 3.b of
    sec-scheduleeffect), because the run does not take the effect out of that batch. -/
def keepNx : Option Stat → Option Stat → Option Stat
  | none, y => y
  | x, none => x
  | some a, some b => some (b.up a)

/-- The marks of a user effect, and the new record of the effect itself. -/
def withE (m : Mk) (s : Spec) (ran : Bool) (x : Eff) : Mk :=
  { m with e := fun y => if y.spec = s then ⟨s, ran, x⟩ else m.e y }

/-- No change. -/
def Mk.id : Mk := ⟨fun r => r, fun r => r, fun x => x⟩

/-- Clears EagerBlocks (step 1.d.iv of sec-runusereffects). -/
def calmM : Mk :=
  ⟨fun r => { r with x := { r.x with eag := none } }, fun r => { r with x := { r.x with eag := none } },
    fun x => { x with x := { x.x with eag := none } }⟩

/-- The next block of RunEagerBlocks: the first one of EagerBlocks that is still to run, with the rest of the list. One that is skipped
    is passed over (step 1.a of sec-runeagerblocks). -/
def nextE (n : Nd) : List BName → Option (BName × List BName)
  | [] => none
  | k :: ks => if n.eags.contains k then some (k, ks) else nextE n ks

/-- RunEagerBlocks (sec-runeagerblocks), at most `n` re-runs: the blocks of the list `o` in the order in which MarkReactions appended
    them (`Sto.eager`), each after its ancestors in EagerBlocks. What a re-run writes appends blocks at the end. -/
def eloop : Nat → List BName → M → M × List Ev
  | 0, _, m => (m, [])
  | n + 1, o, m => match nextE m.t o with
    | none => (m, [])
    | some (k, ks) => match stp (some k) m.S m.t with
      | none => (m, [])
      | some q =>
        let t := q.n (markM .user m.S q.ws)
        let r := eloop n (k :: ks ++ m.S.eager q.ws) ⟨q.S.sync t, t⟩
        (r.1, q.evs ++ r.2)

/-- The turn of a user effect (step 1 of sec-runusereffects): it runs if it is dirty now. Then the blocks that it
    invalidated run again. The function of `onDestroy` is only its teardown, and `onMount` and actions have no
    dependencies. -/
def turn (m : M) (s : Spec) : M × List Ev :=
  match m.t.find s with
  | none => (m, [])
  | some x =>
    let d := dec x.e x.x m.S
    if d.2 then
      if s.k = .destroy then (⟨d.1, m.t.map (withE .id s true ⟨.clean, none, [], false, none⟩)⟩, [])
      else
        let S := d.1.sync m.t
        let r := runFn (some s.t) true s.fn S
        let ds := if s.k = .user then r.deps else []
        let t := m.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)
        let l := eloop ((t.size + 1) * (t.size + 1)) (S.eager r.ws) ⟨r.S.sync t, t⟩
        (⟨l.1.S, l.1.t.map calmM⟩, x.stop ++ .run s.t s.l m.t.dom :: r.evs ++ l.2)
    else (⟨d.1, m.t.map (withE .id s x.ran { x.x with st := .clean })⟩, [])

/-- RunUserEffects (sec-runusereffects). -/
def turns : List Spec → M → M × List Ev
  | [], m => (m, [])
  | s :: ss, m =>
    let x := turn m s
    let y := turns ss x.1
    (y.1, x.2 ++ y.2)

/-! ## Flushes -/

/-- The effect with the status that the batch has for it. -/
def Eff.next (x : Eff) : Eff := match x.nx with
  | none => x
  | some s => { x with st := Stat.up s x.st, nx := none }

/-- Steps 1 to 3 of ProcessBatch: each effect gets the status that the batch has for it. -/
def openM : Mk :=
  ⟨fun r => { r with x := r.x.next }, fun r => { r with x := r.x.next }, fun x => { x with x := x.x.next }⟩

mutual
/-- A block has [[CommitActions]] in the current batch. -/
def Nd.pends : Nd → Bool
  | .text _ => false
  | .el _ _ _ kids => pendsL kids
  | .blk _ _ _ _ p _ items => p || pendsL items
  | .item _ _ _ _ kids => pendsL kids
  | .inst _ _ _ tpl _ => pendsL tpl

/-- `Nd.pends` of some node. -/
def pendsL : List Nd → Bool
  | [] => false
  | n :: ns => n.pends || pendsL ns
end

/-- There is a batch: an effect is scheduled in it, or it has [[CommitActions]]. -/
def Nd.waits (n : Nd) : Bool := n.any (fun _ x => x.busy || x.nx.isSome) || n.pends

/-- ProcessBatch (sec-processbatch): the rounds, at most `k`, then the commit, then the user effects. The last component says
    whether the rounds ended; if not, the flush throws `effect_update_depth_exceeded`, which this model does not follow. -/
def batch (k : Nat) (m : M) : (M × List Ev) × Bool :=
  let o := rounds k ⟨m.S, m.t.map openM⟩
  if o.2 then
    let c := comN o.1.m.t
    let u := turns o.1.coll ⟨o.1.m.S.sync c.2, c.2⟩
    ((u.1, o.1.evs ++ c.1 ++ u.2), true)
  else ((o.1.m, o.1.evs), false)

/-- The rounds that `rounds n` does. -/
def used : Nat → M → Nat
  | 0, _ => 0
  | n + 1, m => let o := round m; if o.again || o.m.t.waitT then used n o.m + 1 else 1

/-- FlushBatch (sec-flushbatch): batches until there is none, at most `k`, with at most `r` rounds in all of them together (step 5.a of
    sec-processbatch). The last component says whether they ended. -/
def flush : Nat → Nat → M → (M × List Ev) × Bool
  | _, 0, m => ((m, []), !m.t.waits)
  | r, k + 1, m =>
    if m.t.waits then
      let b := batch r m
      if b.2 then
        let y := flush (r - used r ⟨m.S, m.t.map openM⟩) k b.1.1
        ((y.1.1, b.1.2 ++ y.1.2), y.2)
      else b
    else ((m, []), true)

/-! ## Events and operations -/

mutual
/-- The elements in document order, each with its handlers, below its ancestors (`up`), from the inside out
    (sec-event-attributes-client); also those that an `{@html}` tag inserts. -/
def Nd.handlers (up : Row (List CAct)) : Nd → List (Row (List CAct))
  | .text r => rowsL up (leaf r.e r.v.v.text)
  | .el tag _ click kids => ((tag, click) :: up) :: handlersL ((tag, click) :: up) kids
  | .blk _ _ _ _ _ _ items => handlersL up items
  | .item _ _ _ _ kids => handlersL up kids
  | .inst _ _ _ tpl _ => handlersL up tpl

/-- `Nd.handlers` of a list. -/
def handlersL (up : Row (List CAct)) : List Nd → List (Row (List CAct))
  | [] => []
  | n :: ns => n.handlers up ++ handlersL up ns
end

/-- The comments of the document that hydration adopted, at the two ends of the content of the block, item or instance at
    a place that was created at a version. What the client creates later has none. -/
abbrev Cms := List ((Path × Nat) × List Str × List Str)

/-- The comments at the ends of a node. -/
def Cms.at (C : Cms) (L : Path) (born : Nat) : List Str × List Str := (List.lookup (L, born) C).getD ([], [])

mutual
/-- The DOM nodes of the node at `L`, with the comments. -/
def Nd.doc (C : Cms) (L : Path) : Nd → List (DNode Unit)
  | .text r => leaf r.e r.v.v.text
  | .el tag as _ kids => [.element tag.ns tag.name.toList (attrsDom (as.map fun r => (r.name, r.v.v))) [] (docL C L 0 kids)]
  | .blk _ _ _ born _ _ items => (C.at L born).1.map .comment ++ (docI C L items ++ (C.at L born).2.map .comment)
  | .item _ born s _ kids => if s then docL C L 0 kids ++ (C.at L born).2.map .comment else []
  | .inst _ born _ tpl _ => (C.at L born).1.map .comment ++ (docL C L 0 tpl ++ (C.at L born).2.map .comment)

/-- `Nd.doc` of a fragment from position `i`. -/
def docL (C : Cms) (L : Path) (i : Nat) : List Nd → List (DNode Unit)
  | [] => []
  | n :: ns => n.doc C (L ++ [i]) ++ docL C L (i + 1) ns

/-- `Nd.doc` of the branches of the block at `L`. -/
def docI (C : Cms) (L : Path) : List Nd → List (DNode Unit)
  | [] => []
  | n :: ns => n.doc C (L ++ [n.key]) ++ docI C L ns
end

/-- The state of a mounted or hydrated component: the signals, the tree (none after `unmount`), the comments that
    hydration adopted, and the nodes of the target around the component. -/
structure St where
  S : Sto
  tree : Option Nd
  cms : Cms := []
  before : List (DNode Unit) := []
  after : List (DNode Unit) := []

/-- The children of the target. -/
def St.dom (s : St) : List (DNode Unit) :=
  s.before ++ (match s.tree with | some n => n.doc s.cms [] | none => []) ++ s.after

/-- An event: the functions of the handlers that it calls run one after the other (`dispatch`,
    sec-dispatching-delegated-handlers). -/
def Nd.fire (e : Event) (n : Nd) (S : Sto) : FOut := runFn none true (dispatch e (n.handlers [])).flatten S

/-- An operation (`Op` of package 00-front-11): the new state, the side effects, and whether it ended. The writes mark the
    effects that they reach, and run none. -/
def opRun (o : Op) (s : St) : (St × List Ev) × Bool :=
  match s.tree with
  | none => match o with
    | .write x v => (({ s with S := (s.S.set (.get x) ⟨v, none⟩).1 }, []), true)
    | _ => ((s, []), true)
  | some n => match o with
    | .click i =>
      let r := n.fire ⟨.el i, "click", true⟩ s.S
      (({ s with S := r.S, tree := some (n.map (markM .out s.S r.ws)) }, r.evs), true)
    | .event e =>
      let r := n.fire e s.S
      (({ s with S := r.S, tree := some (n.map (markM .out s.S r.ws)) }, r.evs), true)
    | .write x v =>
      let r := s.S.set (.get x) ⟨v, none⟩
      (({ s with S := r.1, tree := some (n.map (markM .out s.S r.2)) }, []), true)
    | .flush k =>
      let r := flush k k ⟨s.S, n⟩
      (({ s with S := r.1.1.S, tree := some r.1.1.t }, r.1.2), r.2)
    | .unmount => (({ s with tree := none }, n.stop), true)

/-- The operations one after the other: for each one the side effects and the children of the target after it. It stops
    (`false`) when a flush does not end within its bound. -/
def runOps : List Op → St → (St × Trace) × Bool
  | [], s => ((s, []), true)
  | o :: os, s =>
    let r := opRun o s
    if r.2 then
      let y := runOps os r.1.1
      ((y.1.1, (r.1.2, r.1.1.dom) :: y.1.2), y.2)
    else ((r.1.1, []), false)

/-- `mount(component, { target, props })` (sec-mount) on an empty target. -/
def mountApp (p : App) : St × List Ev :=
  let r := inst p.tm [] [] .empty
  ({ S := r.S.sync r.n, tree := some r.n }, r.evs)

/-- A component on the client: `mount`, then the operations. -/
def runClient (p : App) (ops : List Op) : (St × Trace) × Bool :=
  let m := mountApp p
  let r := runOps ops m.1
  ((r.1.1, (m.2, m.1.dom) :: r.1.2), r.2)

/-! ## The server -/

/-- The server output of each item, in order. -/
def srvKeys (f : Nat → Sto → Sto × List (DNode Unit)) : List Nat → Sto → Sto × List (List (DNode Unit))
  | [], S => (S, [])
  | k :: ks, S =>
    let x := f k S
    let y := srvKeys f ks x.1
    (y.1, x.2 :: y.2)

/-- The attributes in the server output. -/
def srvAs (as : List Rec) : List (Str × Str) := attrsDom (as.map fun r => (r.name, r.v.v))

mutual
/-- Server rendering of a template node (sec-renderinstance): the script runs and the expressions are evaluated once, but
    no effect runs (effect.server). As `srv` of package 00-front-11, on the signals of this machine. -/
def srv (M : Markers) : Tm → Path → Env → Sto → Sto × List (DNode Unit)
  | .text e, _, env, S =>
    let x := newRec "" (e.close env) S
    (x.1, srvLeaf M (e.close env) x.2.v.v.text)
  | .el tag as _ kids, L, env, S =>
    let a := newAs env as S
    let r := srvL M kids L 0 env a.1
    (r.1, [.element (tag.name env).ns (tag.name env).name.toList (srvAs a.2) [] (inTag M (tag.name env) r.2)])
  | .ifb c a b, L, env, S =>
    let x := newRec "" (c.close env) S
    if x.2.v.v.truthy then let r := srvL M a (L ++ [0]) 0 env x.1; (r.1, blk1 M .ifT r.2)
    else let r := srvL M b (L ++ [1]) 0 env x.1; (r.1, blk1 M .ifF r.2)
  | .each keyed c body, L, env, S =>
    let e := c.close env
    let x := newRec "" e S
    let r := srvKeys (fun k S =>
      srvL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) (putVar ((Blk.each keyed body).var L e k) x.2.v k S).1)
      (keysOf keyed x.2.v.v) x.1
    (r.1, rootOut M .each (itemsOut M r.2))
  | .comp props script body, L, env, S =>
    let penv := propEnv env props
    let x := runSc L 0 penv script S
    let r := srvL M body L 0 (scriptEnv L penv script) x.S
    (r.1, blk1 M .comp r.2)

/-- `srv` of a fragment. -/
def srvL (M : Markers) : List Tm → Path → Nat → Env → Sto → Sto × List (DNode Unit)
  | [], _, _, _, S => (S, [])
  | t :: ts, L, i, env, S =>
    let x := srv M t (L ++ [i]) env S
    let y := srvL M ts L (i + 1) env x.1
    (y.1, x.2 ++ y.2)
end

/-- The server output: the component between the markers of the root, with the elements of `<svelte:head>` at their places. -/
def outNodes (M : Markers) (p : App) : List (DNode Unit) := rootOut M .root (srv M p.tm [] [] .empty).2

/-- The nodes of the body, with the nodes of the `{@html}` tags. -/
def bodyNodes (M : Markers) (p : App) : List (DNode Unit) := liveL true (outNodes M p)

/-- The contents of the `<svelte:head>` elements in the head (svelte-head.server.order). -/
def headPieces (M : Markers) (p : App) : List (List (DNode Unit)) := piecesL true (outNodes M p)

/-- `render(component, { props }).body` (sec-render): the HTML text. -/
def render (M : Markers) (p : App) : Str := serList (liveL false (outNodes M p))

/-- `render(component, { props }).head` (svelte-head.server): the HTML text. -/
def renderHead (M : Markers) (p : App) : Str := serList (piecesL false (outNodes M p)).flatten

/-! ## Hydration -/

/-- What hydration made: as `Made`, with the comments that it adopted and where it is then. -/
structure HOut (α : Type) where
  m : Made α
  cms : Cms
  rest : Cur

/-- Hydrate the item of each key, in order; the comment that ends an item is claimed with it. -/
def hydKeys (M : Markers) (f : Nat → Sto → Cur → Option (HOut Nd)) : List Nat → Sto → Cur → Option (HOut (List Nd))
  | [], S, c => some ⟨⟨S, [], [], []⟩, [], c⟩
  | k :: ks, S, c => do
    let x ← f k S c
    let c ← x.rest.claim M.sep
    let y ← hydKeys M f ks x.m.S c
    pure ⟨⟨y.m.S, x.m.evs ++ y.m.evs, x.m.n.map (markM .trav x.m.S y.m.ws) :: y.m.n, x.m.ws ++ y.m.ws⟩, x.cms ++ y.cms, y.rest⟩

/-- Claim the content between the opening marker of a branch and the markers of its end, and note these comments for the
    node at `L`. -/
def claimBlk {α : Type} (M : Markers) (b : Branch) (L : Path) (born : Nat) (f : Cur → Option (HOut α)) (c : Cur) :
    Option (HOut α) := do
  let c ← c.claim (M.opening b)
  let r ← f c
  let c ← r.rest.claim M.sep
  let c ← c.claim M.close
  pure ⟨r.m, ((L, born), [M.opening b], [M.sep, M.close]) :: r.cms, c⟩

/-- Hydrate an element with the content `f`, as `hydTag` of package 00-front-11: a DOM element claims an element with its name
    and its attributes, the content of `<svelte:head>` claims the next content in `document.head` (svelte-head.hydrate), and the
    other special elements claim nothing. -/
def hydTag (M : Markers) (tag : EName) (as : List (Str × Str)) (f : Cur → Option (HOut (List Nd))) (c : Cur) :
    Option (HOut (List Nd)) :=
  if tag.name = headTag then match c.heads with
    | p :: hs => do
      let p ← claimC (M.opening .head) p
      let r ← f ⟨p, hs⟩
      let q ← claimC M.close r.rest.here
      if q.isEmpty then pure { r with rest := ⟨c.here, r.rest.heads⟩ } else none
    | [] => none
  else if special tag.name.toList then f c
  else match c.here with
    | .element ns name at' _ cs :: rest =>
      if ns = tag.ns ∧ name = tag.name.toList ∧ at' = as then do
        let r ← f ⟨cs, c.heads⟩
        if r.rest.here.isEmpty then pure { r with rest := ⟨rest, r.rest.heads⟩ } else none
      else none
    | _ => none

mutual
/-- Hydration of a template node (sec-hydrateroot): as `inst`, but the DOM nodes are taken from the target and from
    `document.head`, in order (`hydLeaf` of package 00-front-11, `hydTag`). -/
def hyd (M : Markers) : Tm → Path → Env → Sto → Cur → Option (HOut Nd)
  | .text e, _, env, S, c =>
    let x := newRec "" (e.close env) S
    (hydLeaf M (e.close env) x.2.v.v.text c).map fun c => ⟨⟨x.1, [], .text x.2, []⟩, [], c⟩
  | .el tag as click kids, L, env, S, c => do
    let a := newAs env as S
    let r ← hydTag M (tag.name env) (srvAs a.2) (hydL M kids L 0 env a.1) c
    pure ⟨⟨r.m.S, r.m.evs, .el (tag.name env) (a.2.map (markM .trav a.1 r.m.ws).r) (closeOn env click) r.m.n, r.m.ws⟩, r.cms,
      r.rest⟩
  | .ifb c a b, L, env, S, ns => do
    let x := newRec "" (c.close env) S
    let k := if x.2.v.v.truthy then 0 else 1
    let r ← if x.2.v.v.truthy then claimBlk M .ifT L S.now (hydL M a (L ++ [0]) 0 env x.1) ns
      else claimBlk M .ifF L S.now (hydL M b (L ++ [1]) 0 env x.1) ns
    pure ⟨⟨r.m.S, r.m.evs, .blk (.ifb a b) L env S.now false ((markM .trav x.1 r.m.ws).b x.2) [.item k S.now true false r.m.n],
      r.m.ws⟩, r.cms, r.rest⟩
  | .each keyed c body, L, env, S, ns => do
    let e := c.close env
    let x := newRec "" e S
    let ns ← ns.claim (M.opening .each)
    let r ← hydKeys M (fun k S ns => do
      let p := putVar ((Blk.each keyed body).var L e k) x.2.v k S
      let r ← hydL M body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]) p.1 ns
      pure ⟨⟨r.m.S, r.m.evs, .item k S.now true false r.m.n, p.2 ++ r.m.ws⟩, ((L ++ [k], S.now), [], [M.sep]) :: r.cms, r.rest⟩)
      (keysOf keyed x.2.v.v) x.1 ns
    let ns ← r.rest.claim M.close
    pure ⟨⟨r.m.S, r.m.evs, .blk (.each keyed body) L env S.now false ((markM .trav x.1 r.m.ws).b x.2) r.m.n, r.m.ws⟩,
      ((L, S.now), [M.opening .each], [M.close]) :: r.cms, ns⟩
  | .comp props script body, L, env, S, ns => do
    let penv := propEnv env props
    let x := runSc L 0 penv script S
    let r ← claimBlk M .comp L S.now (hydL M body L 0 (scriptEnv L penv script) x.S) ns
    let m := markM .trav x.S r.m.ws
    pure ⟨⟨r.m.S, x.evs ++ r.m.evs, .inst L S.now (x.n.1.map m.e) r.m.n (x.n.2.map m.e), x.ws ++ r.m.ws⟩, r.cms, r.rest⟩

/-- `hyd` of a fragment. -/
def hydL (M : Markers) : List Tm → Path → Nat → Env → Sto → Cur → Option (HOut (List Nd))
  | [], _, _, _, S, ns => some ⟨⟨S, [], [], []⟩, [], ns⟩
  | t :: ts, L, i, env, S, ns => do
    let x ← hyd M t (L ++ [i]) env S ns
    let y ← hydL M ts L (i + 1) env x.m.S x.rest
    pure ⟨⟨y.m.S, x.m.evs ++ y.m.evs, x.m.n.map (markM .trav x.m.S y.m.ws) :: y.m.n, x.m.ws ++ y.m.ws⟩, x.cms ++ y.cms, y.rest⟩
end

/-- `hydrate(component, { target, props })` (sec-hydrate) on a target with the children `ns`; `none` if they are not the
    server output of the component. The markers of the root stay. `hs` are the contents of the `<svelte:head>` elements in
    `document.head`. -/
def hydrateApp (M : Markers) (p : App) (ns : List (DNode Unit)) (hs : List (List (DNode Unit)) := []) : Option (St × List Ev) := do
  let r ← findRoot M ns
  let x ← hyd M p.tm [] [] .empty ⟨r.2, hs⟩
  let rest ← claimC M.close x.rest.here
  pure (⟨x.m.S.sync x.m.n, some x.m.n, x.cms, r.1 ++ [.comment (M.opening .root)], .comment M.close :: rest⟩, x.m.evs)

/-- A component that is hydrated: `hydrate`, then the operations. -/
def runHydrate (M : Markers) (p : App) (ns : List (DNode Unit)) (ops : List Op) (hs : List (List (DNode Unit)) := []) :
    Option ((St × Trace) × Bool) :=
  (hydrateApp M p ns hs).map fun h =>
    let r := runOps ops h.1
    ((r.1.1, (h.2, h.1.dom) :: r.1.2), r.2)

end SvelteSSR.Pkg00Front22
