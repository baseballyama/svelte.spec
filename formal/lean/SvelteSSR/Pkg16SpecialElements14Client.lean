/-
  Annex D.7 (SvelteSSR), package 16-special-elements-14: boundaries in hydration (sec-svelte-boundary-hydration,
  sec-hydrate, sec-hydrateroot, sec-async-hydration).

  `claim` hydrates a template (`C`) over a list of server-rendered nodes, whatever they are, and `mk` creates it. Both give
  an instance (`Inst`), whose nodes in the document (`doc`) say whether the server or the client made them. An exception of
  the content of a boundary is taken by the boundary, if it can handle errors; a hydration mismatch (`Claim.mis`) is taken
  by no boundary.

  What a boundary still has to do is in its state (`St`): to call `onerror` after its `failed` snippet was hydrated (`onerr`), to create the
  content whose `pending` snippet was hydrated (`load`), to show content that no longer waits (`apart`), and to handle an exception
  (`fail`). `round` performs these tasks for every boundary that has one when it starts, in the order in which they were queued, which is
  the document order, with the tasks in a hydrated `pending` snippet before that of its boundary; tasks that it adds are for the next round. Microtasks and `flushSync()` (sec-flush) perform rounds (`drain`), and
  `hydrate` performs none.

  `hydrate` is the algorithm `Api.hydrateApi` of sec-hydrate over `claim` and `mk`.

  The theorems are in `Pkg16SpecialElements14Hydrate.lean`.
-/
import SvelteSSR.Pkg16SpecialElements14

namespace SvelteSSR.Pkg16SpecialElements14

open SvelteSSR (DNode Str)
open SvelteSSR.Api (Exc hydrateApi)

set_option linter.unusedSectionVars false

/-! ## Templates and instances -/

/-- The properties of a boundary on the client: their values (undefined when it has none), which do not change here, and the names
    of the parameters of its `failed` snippets. -/
structure CProps (V : Type) where
  onerror : V
  failed : V
  pending : V
  x : Nat := 0
  r : Nat := 1

/-- A template on the client (see `T`). `expr true x` is `{await x}`. -/
inductive C (X V : Type) where
  | nil
  | seq (a b : C X V)
  | text (s : Str)
  | expr (aw : Bool) (x : X)
  | ifb (x : X) (c a : C X V)
  | el (tag : Str) (cs : C X V)
  | bnd (b : CProps V) (snips : Nat → C X V) (cs : C X V)

/-- A boundary of an instance: its properties, its snippets, its content and its environment. -/
structure Bnd (X V : Type) where
  b : CProps V
  snips : Nat → C X V
  cs : C X V
  ρ : Nat → V

/-- What a boundary shows, and its task (see the header):
    * `main`: its content;
    * `onerr v r`: its hydrated `failed` snippet, with the value `v` and the reset function `r`; it has to call `onerror`;
    * `load`: its hydrated `pending` snippet; it has to create its content;
    * `apart`: its `pending` snippet, while its content is apart from the document;
    * `fail e`: nothing; it took the exception `e` and has to handle it;
    * `failed r`: its `failed` snippet, or nothing. -/
inductive St (V : Type) where
  | main
  | onerr (v : V) (r : Nat)
  | load
  | apart
  | fail (e : V)
  | failed (r : Nat)

/-- An instance. `old` says that the server rendered the node. `run old s w` is the text `s` of an async expression whose value `w` has not
    settled (an exception of its evaluation is a rejection). `grp o c` is a block between the marker `o` and the end marker. `bnd d st on off`: `on` is what the
    boundary shows, `off` its content when that is apart. -/
inductive Inst (X V : Type) where
  | nil
  | seq (a b : Inst X V)
  | text (old : Bool) (s : Str)
  | run (old : Bool) (s : Str) (w : Except V V)
  | el (old : Bool) (tag : Str) (c : Inst X V)
  | grp (o : Str) (c : Inst X V)
  | bnd (d : Bnd X V) (st : St V) (on off : Inst X V)

variable {X V : Type}

/-- Whether the content of a boundary has pending async work (sec-async-pending); work in content that is apart belongs to the boundary that
    has it apart. -/
def waits : Inst X V → Bool
  | .nil | .text .. => false
  | .seq a b => waits a || waits b
  | .run .. => true
  | .el _ _ c | .grp _ c => waits c
  | .bnd _ _ on _ => waits on

/-- A node of the document, and whether the server rendered it. -/
inductive N where
  | text (old : Bool) (s : Str)
  | el (old : Bool) (tag : Str) (cs : List N)

/-- The nodes of an instance in the document, without comments. -/
def doc : Inst X V → List N
  | .nil => []
  | .seq a b => doc a ++ doc b
  | .text old s => [.text old s]
  | .run old s _ => [.text old s]
  | .el old t c => [.el old t (doc c)]
  | .grp _ c => doc c
  | .bnd _ _ on _ => doc on

/-! ## Creating content -/

/-- Whether a boundary is able to handle errors (svelte-boundary.able). -/
def Host.able (H : Host X V) (b : CProps V) : Bool := H.truthy b.onerror || H.truthy b.failed

/-- An exception reaches the boundary `d` (sec-boundaryhandleerror): it takes it, and shows nothing until its task runs, or the exception
    goes on. -/
def takes (H : Host X V) (d : Bnd X V) (e : V) : Except V (Inst X V) :=
  if H.able d.b then .ok (.bnd d (.fail e) .nil .nil) else .error e

/-- What creating gives: what user code did, the next number of a reset function, and the instance or the exception. -/
abbrev Mk (X V : Type) := List (Ev V) × Nat × Except V (Inst X V)

/-- The snippet that a property gives, or the TypeError of its call. -/
def callP (H : Host X V) (pv : PVal V) (snip : Nat → Nat → Mk X V) (n : Nat) : Mk X V :=
  match pv with
  | .absent => ([], n, .ok .nil)
  | .snip i => snip i n
  | .junk v => ([], n, .error (H.notFn v))

/-- Creates an instance (sec-createboundary, sec-createboundarycontent). -/
def mk (H : Host X V) : C X V → (Nat → V) → Nat → Mk X V
  | .nil, _, n => ([], n, .ok .nil)
  | .seq a b, ρ, n => match mk H a ρ n with
    | (l, n1, .error e) => (l, n1, .error e)
    | (l, n1, .ok i) => match mk H b ρ n1 with
      | (l', n2, .error e) => (l ++ l', n2, .error e)
      | (l', n2, .ok i') => (l ++ l', n2, .ok (.seq i i'))
  | .text s, _, n => ([], n, .ok (.text false s))
  | .expr false x, ρ, n => match H.eval x ρ with
    | (l, .error e) => (says l, n, .error e)
    | (l, .ok v) => match H.text v with
      | .error e => (says l, n, .error e)
      | .ok t => (says l, n, .ok (.text false t.toList))
  | .expr true x, ρ, n => (says (H.eval x ρ).1, n, .ok (.run false [] (H.eval x ρ).2))
  | .ifb x c a, ρ, n => match H.eval x ρ with
    | (l, .error e) => (says l, n, .error e)
    | (l, .ok v) =>
      let r := if H.truthy v then mk H c ρ n else mk H a ρ n
      (says l ++ r.1, r.2.1, r.2.2.map (.grp (if H.truthy v then mC else mP)))
  | .el t cs, ρ, n => ((mk H cs ρ n).1, (mk H cs ρ n).2.1, (mk H cs ρ n).2.2.map (.el false t))
  | .bnd b snips cs, ρ, n => match mk H cs ρ n with
    | (l, n1, .error e) => (l, n1, takes H ⟨b, snips, cs, ρ⟩ e)
    | (l, n1, .ok c) => match waits c, H.prop b.pending with
      | false, _ => (l, n1, .ok (.bnd ⟨b, snips, cs, ρ⟩ .main c .nil))
      | true, .absent => (l, n1, .ok (.bnd ⟨b, snips, cs, ρ⟩ .main c .nil))
      | true, pv => match callP H pv (fun i => mk H (snips i) ρ) n1 with
        | (l', n2, .error e) => (l ++ l', n2, takes H ⟨b, snips, cs, ρ⟩ e)
        | (l', n2, .ok s) => (l ++ l', n2, .ok (.bnd ⟨b, snips, cs, ρ⟩ .apart s c))

/-! ## Claiming server-rendered nodes -/

/-- What hydrating gives: an instance and the nodes after it, a hydration mismatch, or a user exception. -/
inductive Claim (X V : Type) where
  | ok (i : Inst X V) (rest : List (DNode Unit))
  | mis
  | thr (e : V)

/-- The same instance in something, when the next node is the end marker, which it takes. -/
def Claim.close (f : Inst X V → Inst X V) : Claim X V → Claim X V
  | .ok i (.comment m :: rest) => if m = mE then .ok (f i) rest else .mis
  | .ok _ _ => .mis
  | .mis => .mis
  | .thr e => .thr e

/-- The nodes after the end marker of a block, `d` blocks deep. -/
def skip (H : Host X V) : Nat → List (DNode Unit) → Option (List (DNode Unit))
  | _, [] => none
  | d, .comment m :: Y =>
    if m = mC ∨ m = mP ∨ (H.parse m).isSome then skip H (d + 1) Y
    else if m = mE then match d with
      | 0 => some Y
      | d + 1 => skip H d Y
    else skip H d Y
  | d, _ :: Y => skip H d Y

/-- Hydrates a text with the data `s`: the next Text node is adopted, and gets this data (sec-hydration-repairs). The server writes no node for an
    empty text. -/
def claimText (mkI : Bool → Inst X V) (empty : Bool) : List (DNode Unit) → Claim X V
  | .text _ :: Y => .ok (mkI true) Y
  | Y => if empty then .ok (mkI false) Y else .mis

/-- What hydrating gives, with what user code did and the next number of a reset function. -/
abbrev Cl (X V : Type) := List (Ev V) × Nat × Claim X V

/-- What happens to a boundary whose content, starting at the nodes `Y`, throws during hydration (svelte-boundary.catch.render): when it takes the exception, the rest of its server nodes is
    removed. -/
def claimTakes (H : Host X V) (d : Bnd X V) (Y : List (DNode Unit)) : Claim X V → Claim X V
  | .thr e => match takes H d e, skip H 0 Y with
    | .ok i, some rest => .ok i rest
    | .ok _, none => .mis
    | .error e, _ => .thr e
  | r => r

/-- `callP` for hydration. When the server rendered a snippet that the client does not have, that is a mismatch. -/
def claimP (H : Host X V) (pv : PVal V) (snip : Nat → Cl X V) (n : Nat) : Cl X V :=
  match pv with
  | .absent => ([], n, .mis)
  | .snip i => snip i
  | .junk v => ([], n, .thr (H.notFn v))

/-- The environment of a `failed` snippet with the value `v` and the reset function `r`. -/
def Host.failedEnv (H : Host X V) (b : CProps V) (ρ : Nat → V) (v : V) (r : Nat) : Nat → V := upd (upd ρ b.x v) b.r (H.reset r)

/-- Hydrates a template over the nodes at the cursor (sec-hydrateroot, sec-svelte-boundary-hydration). A boundary looks at its marker: its content, its `pending` snippet
    (async.hydrate.pending), or its `failed` snippet with the value that the marker has. -/
def claim (H : Host X V) : C X V → (Nat → V) → List (DNode Unit) → Nat → Cl X V
  | .nil, _, Y, n => ([], n, .ok .nil Y)
  | .seq a b, ρ, Y, n => match claim H a ρ Y n with
    | (l, n1, .ok i Y1) => match claim H b ρ Y1 n1 with
      | (l', n2, .ok i' Y2) => (l ++ l', n2, .ok (.seq i i') Y2)
      | (l', n2, r) => (l ++ l', n2, r)
    | (l, n1, r) => (l, n1, r)
  | .text s, _, Y, n => ([], n, claimText (.text · s) s.isEmpty Y)
  | .expr false x, ρ, Y, n => match H.eval x ρ with
    | (l, .error e) => (says l, n, .thr e)
    | (l, .ok v) => match H.text v with
      | .error e => (says l, n, .thr e)
      | .ok t => (says l, n, claimText (.text · t.toList) t.toList.isEmpty Y)
  | .expr true x, ρ, Y, n => (says (H.eval x ρ).1, n, claimText (.run · (match Y with
      | .text s :: _ => s
      | _ => []) (H.eval x ρ).2) true Y)
  | .ifb x c a, ρ, Y, n => match H.eval x ρ with
    | (l, .error e) => (says l, n, .thr e)
    | (l, .ok v) => match Y with
      | .comment m :: Y1 =>
        if m = (if H.truthy v then mC else mP) then
          let r := if H.truthy v then claim H c ρ Y1 n else claim H a ρ Y1 n
          (says l ++ r.1, r.2.1, r.2.2.close (.grp m))
        else (says l, n, .mis)
      | _ => (says l, n, .mis)
  | .el t cs, ρ, .element _ t' _ _ Z :: Y, n =>
    if t' = t then ((claim H cs ρ Z n).1, (claim H cs ρ Z n).2.1, match (claim H cs ρ Z n).2.2 with
      | .ok i [] => .ok (.el true t i) Y
      | .ok _ _ => .mis
      | r => r)
    else ([], n, .mis)
  | .el _ _, _, _, n => ([], n, .mis)
  | .bnd b snips cs, ρ, .comment m :: Y, n =>
    if m = mC then
      ((claim H cs ρ Y n).1, (claim H cs ρ Y n).2.1, claimTakes H ⟨b, snips, cs, ρ⟩ Y ((claim H cs ρ Y n).2.2.close (.bnd ⟨b, snips, cs, ρ⟩ .main · .nil)))
    else if m = mP then
      let r := claimP H (H.prop b.pending) (fun i => claim H (snips i) ρ Y n) n
      (r.1, r.2.1, claimTakes H ⟨b, snips, cs, ρ⟩ Y (r.2.2.close (.bnd ⟨b, snips, cs, ρ⟩ .load · .nil)))
    else match H.parse m with
      | none => ([], n, .mis)
      | some v =>
        let r := claimP H (H.prop b.failed) (fun i => claim H (snips i) (H.failedEnv b ρ v n) Y (n + 1)) (n + 1)
        (r.1, r.2.1, r.2.2.close (.bnd ⟨b, snips, cs, ρ⟩ (.onerr v n) · .nil))
  | .bnd .., _, _, n => ([], n, .mis)

/-! ## Tasks -/

/-- What a round of tasks does: what user code did, the next number of a reset function, the instance, and the exceptions that no boundary in it took. -/
structure Rd (X V : Type) where
  log : List (Ev V)
  n : Nat
  inst : Inst X V
  exc : List V

/-- The call of `onerror` (sec-boundaryfail step 4), if it is neither undefined nor null: what happens, and the exception. -/
def callOnerror (H : Host X V) (f v : V) (r : Nat) : List (Ev V) × Option V :=
  if H.nullish f then ([], none)
  else match H.call f with
    | none => ([], some (H.notFn f))
    | some g => (.onerror f v r :: says (g v (H.reset r)).1, (g v (H.reset r)).2)

/-- The boundary `d` when what it shows, or its content that is apart, has thrown (sec-boundaryhandleerror): it takes the exception or lets it pass. -/
def own (H : Host X V) (d : Bnd X V) (r : Rd X V) (f : Inst X V → Inst X V) : Rd X V :=
  match r.exc, H.able d.b with
  | e :: _, true => ⟨r.log, r.n, .bnd d (.fail e) .nil .nil, []⟩
  | _, _ => ⟨r.log, r.n, f r.inst, r.exc⟩

/-- A boundary handles the exception `e` that it took (sec-boundaryhandleerrornow step 3, sec-boundaryfail; `transformError` returns no thenable here). -/
def handle (H : Host X V) (tf : V → Except V V) (d : Bnd X V) (e : V) (n : Nat) : Rd X V :=
  match tf e with
  | .error e' => ⟨[.transform e], n + 1, .bnd d (.failed n) .nil .nil, [e']⟩
  | .ok v => match callOnerror H d.b.onerror v n with
    | (l, some e') => ⟨.transform e :: l, n + 1, .bnd d (.failed n) .nil .nil, [e']⟩
    | (l, none) => match callP H (H.prop d.b.failed) (fun i => mk H (d.snips i) (H.failedEnv d.b d.ρ v n)) (n + 1) with
      | (l', n', .ok s) => ⟨.transform e :: l ++ l', n', .bnd d (.failed n) s .nil, []⟩
      | (l', n', .error e') => ⟨.transform e :: l ++ l', n', .bnd d (.failed n) .nil .nil, [e']⟩

/-- One round of tasks (see the header). `able` says that a boundary around the instance is able to handle errors: it then destroys the instance at the first
    exception, and with it the tasks after it. Otherwise they stay queued. -/
def round (H : Host X V) (tf : V → Except V V) : Bool → Inst X V → Nat → Rd X V
  | _, .nil, n => ⟨[], n, .nil, []⟩
  | _, .text o s, n => ⟨[], n, .text o s, []⟩
  | _, .run o s w, n => ⟨[], n, .run o s w, []⟩
  | able, .seq a b, n =>
    let ra := round H tf able a n
    if able && !ra.exc.isEmpty then ⟨ra.log, ra.n, .seq ra.inst b, ra.exc⟩
    else
      let rb := round H tf able b ra.n
      ⟨ra.log ++ rb.log, rb.n, .seq ra.inst rb.inst, ra.exc ++ rb.exc⟩
  | able, .el o t c, n => let r := round H tf able c n; ⟨r.log, r.n, .el o t r.inst, r.exc⟩
  | able, .grp o c, n => let r := round H tf able c n; ⟨r.log, r.n, .grp o r.inst, r.exc⟩
  | able, .bnd d .main on _, n => own H d (round H tf (able || H.able d.b) on n) (.bnd d .main · .nil)
  | able, .bnd d (.failed r) on _, n => own H d (round H tf (able || H.able d.b) on n) (.bnd d (.failed r) · .nil)
  | able, .bnd d (.onerr v r) on _, n =>
    match callOnerror H d.b.onerror v r, able with
    | (l, some e), true => ⟨l, n, .bnd d (.failed r) on .nil, [e]⟩
    | (l, e), _ =>
      let r1 := own H d (round H tf (able || H.able d.b) on n) (.bnd d (.failed r) · .nil)
      ⟨l ++ r1.log, r1.n, r1.inst, e.toList ++ r1.exc⟩
  | _, .bnd d (.fail e) _ _, n => handle H tf d e n
  | able, .bnd d .load on _, n =>
    let r := round H tf able on n
    if able && !r.exc.isEmpty then ⟨r.log, r.n, .bnd d .load r.inst .nil, r.exc⟩
    else match mk H d.cs d.ρ r.n with
      | (l, n1, .error e) => match takes H d e with
        | .ok i => ⟨r.log ++ l, n1, i, r.exc⟩
        | .error e => ⟨r.log ++ l, n1 + 1, .bnd d (.failed n1) r.inst .nil, r.exc ++ [e]⟩
      | (l, n1, .ok c) => ⟨r.log ++ l, n1, if waits c then .bnd d .apart r.inst c else .bnd d .main c .nil, r.exc⟩
  | able, .bnd d .apart on off, n =>
    let r := round H tf (able || H.able d.b) off n
    match r.exc, H.able d.b with
    | e :: _, true => ⟨r.log, r.n, .bnd d (.fail e) .nil .nil, []⟩
    | _, _ =>
      if able && !r.exc.isEmpty then ⟨r.log, r.n, .bnd d .apart on r.inst, r.exc⟩
      else if waits r.inst then
        let r1 := round H tf able on r.n
        ⟨r.log ++ r1.log, r1.n, .bnd d .apart r1.inst r.inst, r.exc ++ r1.exc⟩
      else ⟨r.log, r.n, .bnd d .main r.inst .nil, r.exc⟩

/-! ## Settlements -/

/-- The value of an async expression whose promise has settled: its text, or the exception. -/
def settled (H : Host X V) (old : Bool) (s : Str) (w : Except V V) : Inst X V × List V :=
  let value (u : V) : Inst X V × List V := match H.text u with
    | .ok t => (.text old t.toList, [])
    | .error e => (.text old s, [e])
  match w with
  | .error e => (.text old s, [e])
  | .ok v => match H.thn v with
    | .none => value v
    | .promise .never | .other .never => (.run old s w, [])
    | .promise (.done (.ok u)) | .other (.done (.ok u)) => value u
    | .promise (.done (.error e)) | .other (.done (.error e)) => (.text old s, [e])

/-- `own` for settlements. -/
def ownS (H : Host X V) (d : Bnd X V) (r : Inst X V × List V) (f : Inst X V → Inst X V) : Inst X V × List V :=
  match r.2, H.able d.b with
  | e :: _, true => (.bnd d (.fail e) .nil .nil, [])
  | _, _ => (f r.1, r.2)

/-- The promises settle that async expressions whose values satisfy `p` wait for (sec-async-settle). A rejection is an exception of the expression. -/
def settle (H : Host X V) (p : V → Bool) : Inst X V → Inst X V × List V
  | .nil => (.nil, [])
  | .text o s => (.text o s, [])
  | .run o s w => if (match w with
      | .ok v => p v
      | .error _ => true) then settled H o s w else (.run o s w, [])
  | .seq a b => (.seq (settle H p a).1 (settle H p b).1, (settle H p a).2 ++ (settle H p b).2)
  | .el o t c => (.el o t (settle H p c).1, (settle H p c).2)
  | .grp o c => (.grp o (settle H p c).1, (settle H p c).2)
  | .bnd d .load on off => (.bnd d .load (settle H p on).1 off, (settle H p on).2)
  | .bnd d .apart on off => match ownS H d (settle H p off) (.bnd d .apart (settle H p on).1) with
    | (i, es) => (i, es ++ (settle H p on).2)
  | .bnd d st on off => ownS H d (settle H p on) (.bnd d st · off)

/-! ## `hydrate` and what follows it -/

/-- The state of a mounted component: the instance, the next number of a reset function, what happened, and the exceptions that left the component. -/
structure State (X V : Type) where
  inst : Inst X V
  n : Nat
  log : List (Ev V) := []
  uncaught : List V := []

/-- One round of tasks. -/
def State.round (H : Host X V) (tf : V → Except V V) (s : State X V) : State X V :=
  let r := Pkg16SpecialElements14.round H tf false s.inst s.n
  ⟨r.inst, r.n, s.log ++ r.log, s.uncaught ++ r.exc⟩

/-- `k` rounds of tasks: what a microtask checkpoint and `flushSync()` do. They go on until no task is left; the theorems hold for every `k` above 0. -/
def drain (H : Host X V) (tf : V → Except V V) : Nat → State X V → State X V
  | 0, s => s
  | k + 1, s => drain H tf k (s.round H tf)

/-- What happens after `hydrate` has returned: `k + 1` rounds of tasks, because microtasks run or because `flushSync()` is called; promises settle; the component is
    unmounted. -/
inductive Op (V : Type) where
  | micro (k : Nat)
  | flush (k : Nat)
  | settle (p : V → Bool)
  | unmount

/-- An operation. -/
def step (H : Host X V) (tf : V → Except V V) (s : State X V) : Op V → State X V
  | .micro k | .flush k => drain H tf (k + 1) s
  | .settle p => { s with inst := (settle H p s.inst).1, uncaught := s.uncaught ++ (settle H p s.inst).2 }
  | .unmount => { s with inst := .nil }

/-- Operations in order. -/
def runOps (H : Host X V) (tf : V → Except V V) (s : State X V) (ops : List (Op V)) : State X V := ops.foldl (step H tf) s

/-- HydrateRoot (sec-hydrateroot) for the nodes after the root marker: every node up to the end marker belongs to the component. -/
def rootOf : Claim X V → Api.HRoot (Inst X V) V
  | .ok i rest => match rest with
    | [.comment m] => if m = mE then .ok i else .mismatch
    | _ => .mismatch
  | .mis => .mismatch
  | .thr e => .user e

/-- The environment of a component without props. -/
def Host.env0 (H : Host X V) : Nat → V := fun _ => H.undef

/-- `mount` (sec-mount), when the next reset function has the number `n`. -/
def mountC (H : Host X V) (t : C X V) (n : Nat) : Except (Exc V) (Inst X V) :=
  match (mk H t H.env0 n).2.2 with
  | .ok i => .ok i
  | .error e => .error (.user e)

/-- What `hydrate` does: what happens until it returns, the next number of a reset function, and its outcome. -/
structure Hyd (X V : Type) where
  log : List (Ev V)
  n : Nat
  out : Api.HOut (Inst X V) V

/-- `hydrate(component, { target, recover })` (sec-hydrate) over the nodes of the target: `Api.hydrateApi` with the outcome of `claim` as HydrateRoot. After a failure the component is mounted, if
    `recover` is not false, and the log goes on with that of the mount. -/
def hydrate (H : Host X V) (recover : Option Bool) (t : C X V) (nodes : List (DNode Unit)) : Hyd X V :=
  let c : Bool × Cl X V := match nodes with
    | .comment m :: Y => if m = mC then (true, claim H t H.env0 Y 0) else (false, [], 0, .mis)
    | _ => (false, [], 0, .mis)
  let out := hydrateApi recover none c.1 (rootOf c.2.2.2) fun _ => mountC H t c.2.2.1
  match rootOf c.2.2.2, decide (recover = some false) with
  | .ok _, _ => ⟨c.2.1, c.2.2.1, out⟩
  | _, true => ⟨c.2.1, c.2.2.1, out⟩
  | _, false => ⟨c.2.1 ++ (mk H t H.env0 c.2.2.1).1, (mk H t H.env0 c.2.2.1).2.1, out⟩

end SvelteSSR.Pkg16SpecialElements14
