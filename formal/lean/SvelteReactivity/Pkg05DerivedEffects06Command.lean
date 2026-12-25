/-
  Annex D.1, package 05-derived-effects-06: the command `svelte-model pkg-05-derived-effects-06`
  (sec-annex-d-core-executable), which runs the definitions of the theorems of the package on a
  program given as JSON. The field "mode" chooses the machine.

  "effects": the base machine with the flush of `Pkg05DerivedEffects06Flush.lean`, and its history
  (`flushW`, `Pkg05DerivedEffects06Teardown.lean`), with integer values.
    { "src": [v...], "der": [{"reads": [sig...]}...], "eff": [E...], "ops": [O...], "limit": n? }
  Effect 0 is an `$effect.root` without parent; the effects of "eff" are numbered from 1 in tree
  order, `{"parent": p, "kind": "user" | "pre", "body": [S...], "td": [S...]?}`. A signal is
  {"s": i} or {"d": j}; a statement S is {"read": sig}, {"readU": sig} (inside `untrack`),
  {"write": [i, X]} or {"throw": true}, where the expressions X are those of `svelte-model machine`
  (`{"v": k}` is the k-th value read). A run performs its body, then creates its children. A derived
  is the sum of its reads. An operation O is {"set": [i, v]}, {"flush": true} or {"destroy": e}.
  Output: for each flush or destruction, the result ("ok", "depth", "error"), the runs and
  teardown calls with the instance of the effect, the values that the teardowns read ("tdr"), the
  writes of effect functions that changed a source ("uw"), the values of the sources, and the signals
  that the last run of each live effect read with the values it saw ("deps").

  "roots": the extended machine (`MachineEffects.lean`), with the program format of
  `svelte-model machine`. Output: for each operation, the creations, starts and ends of runs, and
  teardown calls, in order, and whether an effect is active after it.

  "proxy": the machine with state proxies (`StateExt`). { "init": json, "eff": [R...], "ops": [O...] }
  where `x = $state(init)` and `n = $state.raw(0)`, `d0` is a derived that returns a new object
  each time `n` changes, and `d1` one that returns 1 whenever `n` is positive. A read R is
  {"var": true} (the variable x), {"key": k} (`x[k]`) or {"der": j}; an operation is
  {"set": [k, json]} (`x[k] = v`), {"delete": k} (`delete x[k]`), {"assign": json} (`x = json`), {"n": v} or {"flush": true}. Output:
  the effects that each flush runs.
-/
import SvelteReactivity.Pkg05DerivedEffects06Teardown
import SvelteReactivity.Pkg05DerivedEffects06Granularity
import SvelteReactivity.Rows0507OnceCommand
import SvelteReactivity.StateExtCommand

namespace SvelteReactivity.Pkg05DerivedEffects06.Cmd

open Lean SvelteReactivity SvelteReactivity.XM.Cmd

/-- The function of an effect or a teardown (sec-createeffect, sec-runteardown): its statements in
  order; `env` holds the values read so far. -/
def mkEff : List Json → List Int → Eff Int
  | [], _ => .done
  | j :: rest, env =>
    if let .ok s := j.getObjVal? "read" then .read (parseSig s) (fun v => mkEff rest (env ++ [v]))
    else if let .ok s := j.getObjVal? "readU" then .readU (parseSig s) (fun v => mkEff rest (env ++ [v]))
    else if let .ok a := j.getObjVal? "write" then
      .write ((idx a 0).getNat?.toOption.getD 0) ((parseEx (idx a 1)).eval env) (mkEff rest env)
    else if (j.getObjVal? "throw").isOk then .throw
    else mkEff rest env

/-- The function of a derived (sec-createderived): the sum of its reads. -/
def mkDer : List Sig → Int → Prog Int
  | [], acc => .pure acc
  | s :: rest, acc => .read s (fun v => mkDer rest (acc + v))

/-- The graph of a program of the mode "effects" (sec-annex-d-core-executable). -/
def graphOf (j : Json) : Graph Int :=
  let effs := (arr (j.getObjValD "eff")).toArray
  let ders := (arr (j.getObjValD "der")).toArray
  let at' := fun (e : Nat) => effs.getD (e - 1) Json.null
  { fn := fun k => mkDer ((arr ((ders.getD k Json.null).getObjValD "reads")).map parseSig) 0,
    eff := fun e => if e = 0 then .done else mkEff (arr ((at' e).getObjValD "body")) [],
    nEff := effs.size + 1,
    parent := fun e => if e = 0 then none else some (((at' e).getObjValAs? Nat "parent").toOption.getD 0),
    kind := fun e => if e = 0 then .root else
      match ((at' e).getObjValAs? String "kind").toOption.getD "user" with
      | "pre" => .pre
      | _ => .user,
    teardown := fun e _ => if e = 0 then none else
      match (at' e).getObjVal? "td" with
      | .ok t => some (mkEff (arr t) [])
      | .error _ => none }

/-- A signal in the output (sec-annex-d-core-executable). -/
def sigJson : Sig → Json
  | .src i => Json.str s!"s{i}"
  | .der j => Json.str s!"d{j}"

/-- The sources whose value the step from `a` to `b` changed (step 5 of sec-internalset). -/
def written (n : Nat) (a b : St Int) : List Nat :=
  (List.range n).filter (fun i => decide (a.src.ver i ≠ b.src.ver i))

/-- The user effects that each batch of a flush collects although they are clean (`userRunQ`), from
  the state `st` at the start of a round: pairs of the number of events when the traversal ended and
  the effects. `m` is the number of sources, `q` the effects in the [[Unprocessed]] list of the
  batch being processed, and `d` those among all user effects whose status is `dirty` in the
  specification, which are not scheduled again by a further write (step 1.d of sec-markreactions):

  * a write by a user effect `x` puts the other user effects that depend on the source in the list
    of the next batch (step 3 of sec-scheduleeffect), with the status `maybe-dirty`, unless they are
    in `d` and have not run yet;
  * a write in the traversal makes the direct dependents `dirty`, and so does an effect that
    invalidates itself (sec-scheduleselfinvalidation).

  The dependents of a write are those before the visit that makes the write. -/
def queued (g : Graph Int) (m : Nat) : Nat → St Int → List Nat → List Nat → List (Nat × List Nat)
  | 0, _, _, _ => []
  | fuel + 1, st, q, d =>
    if settled st then [] else
    let users := userList g
    let (p, d) := (travList g).foldl (fun (a, d) x =>
      let b := visit g a x
      let w := written m a b
      (b, d ++ users.filter (fun y => w.any (fun i => directEff a (.src i) y))))
      ({ st with sched := [], again := false }, d)
    if p.exc then [] else
    if p.again then queued g m fuel { p with mid := true } q d else
    let run := userRunQ g (fun _ => q) p
    let (_, q', d') := run.foldl (fun (a, q', d') x =>
      let b := visitC g (gen p) a x
      let w := written m a b
      (b, q' ++ users.filter (fun y => decide (y ≠ x) && !(decide (x < y) && d.contains y) &&
              w.any (fun i => affEff a (.src i) y)),
        if b.effStatus x = .dirty then x :: d' else d'))
      ({ p with prev := fun _ => none }, [], [])
    let st' := commit g (fun _ => q) p
    if st'.exc then [] else (p.ev.length, q) :: queued g m fuel st' q' d'

/-- A table of `queued` as a function of the state. -/
def queueOf (tab : List (Nat × List Nat)) (s : St Int) : List Nat :=
  ((tab.find? (fun x => x.1 == s.ev.length)).map (·.2)).getD []

/-- The mode "effects" (sec-annex-d-core-executable). -/
def runEffects (j : Json) : Json :=
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
  let g := graphOf j
  let n := g.nEff
  let st0 := SvelteReactivity.init g (fun i => src.getD i 0)
  let cnt0 : Array Nat := (List.range n).toArray.map (fun e => if e = 0 then 1 else 0)
  let step := fun (acc : List Json × St Int × Array Nat) (p : Json × Nat) =>
    let (out, st, cnt) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      (out, SvelteReactivity.set g st ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0), cnt)
    else
      let (res, st', h) : String × St Int × List (HE Int) :=
        if let .ok e := o.getObjValAs? Nat "destroy" then
          ("ok", destroyTop g e st, (destroyH g e st).2)
        else
          let tab := (queued g src.length limit (flushStart st) [] []).filter (fun x => !x.2.isEmpty)
          let Q := queueOf tab
          let h := (flushW g Q limit 100 st).flatMap (fun p => match p with | .trav l => l | .commit l => l)
          match Pkg05DerivedEffects06.flush g Q limit 100 st with
          | .ok s => ("ok", s, h)
          | .depthExceeded s => ("depth", s, h)
          | .error s => ("error", s, h)
      let (cnt', ev) := Once.Cmd.obs cnt (st'.ev.drop st.ev.length)
      let deps := (List.range n).filterMap (fun e =>
        if st'.live e && st'.effRan e && e != 0 then
          some (Json.arr #[toJson e, Json.arr ((st'.effDeps e).map (fun d => Json.arr #[sigJson d.sig, toJson d.val])).toArray])
        else none)
      (out ++ [Json.mkObj [("op", toJson k), ("result", Json.str res), ("events", Json.arr ev.toArray),
        ("tdr", Json.arr (h.filterMap (fun x => match x with | .rd _ v => some (toJson v) | _ => none)).toArray),
        ("uw", Json.arr (h.filterMap (fun x => match x with | .uw i v => some (Json.arr #[toJson i, toJson v]) | _ => none)).toArray),
        ("src", Json.arr ((List.range src.length).map (fun i => toJson (st'.src.val i))).toArray),
        ("deps", Json.arr deps.toArray)]], st', cnt')
  let (out, _, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], st0, cnt0)
  Json.mkObj [("steps", Json.arr out.toArray)]

/-- The events of the mode "roots" (sec-createeffect, sec-updatereaction, sec-runteardown). -/
def evJson : XM.MEv Unit → Option Json
  | .create e t _ => some (Json.arr #[Json.str "create", toJson e, toJson t])
  | .start e _ => some (Json.arr #[Json.str "start", toJson e])
  | .stop e _ _ => some (Json.arr #[Json.str "end", toJson e])
  | .teardown e => some (Json.arr #[Json.str "td", toJson e])
  | _ => none

/-- The mode "roots" (sec-annex-d-core-executable). -/
def runRoots (j : Json) : Json :=
  let src := (arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)
  let effs := (arr (j.getObjValD "eff")).toArray
  let fuel := 200000
  let x : XM.XGraph Int Nat Unit :=
    { fn := fun _ => .ret 0, strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  let g : XM.MG Int Nat Unit :=
    { x := x,
      kind := fun t => if h : t < effs.size then (parseEff effs[t]).1 else .user,
      prog := fun t => if h : t < effs.size then (parseEff effs[t]).2 else .done none,
      limit := 1000 }
  let step := fun (acc : List Json × XM.MS Int Nat Unit) (p : Json × Nat) =>
    let (out, st) := acc
    let (o, k) := p
    let (op, exc) : XM.TopOp Int × Bool :=
      if let .ok a := o.getObjVal? "set" then
        (.set ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0), false)
      else if let .ok t := o.getObjValAs? Nat "mount" then (.mount t fuel, (XM.go g fuel (.spawn t) st).exc)
      else if let .ok e := o.getObjValAs? Nat "destroy" then (.destroy e fuel, (XM.go g fuel (.destroyE e) st).exc)
      else (.flush fuel, (XM.go g fuel .flush st).exc)
    let st' := op.run g st
    (out ++ [Json.mkObj [("op", toJson k), ("error", Json.bool exc),
      ("events", Json.arr ((st'.ev.drop st.ev.length).filterMap evJson).toArray),
      ("active", Json.bool (XM.topEff st').isSome)]], st')
  let (out, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step
    ([], (XM.MS.init (fun i => src.getD i 0) : XM.MS Int Nat Unit))
  Json.mkObj [("steps", Json.arr out.toArray)]

/-! ### The mode "proxy" -/

section proxy
open SvelteReactivity.StateExt SvelteReactivity.StateExt.Cmd

/-- The environment of the mode "proxy": %Object.prototype% and %Array.prototype% without
  properties, no user function (sec-annex-d-lean-state-ext). -/
def E : Env XP :=
  let o : ObjD := ⟨.other, none, true, [], none, [], false, 0, none⟩
  envN [o, o] [] 2

/-- The memory before the program (sec-annex-d-lean-state-ext). -/
def h0 : H XP := ⟨[], [], 1, none, 0, false, [], [], [], []⟩

/-- The declarations `let x = $state(init), n = $state.raw(0)` (sec-state-variables): the sources
  of the two variables. -/
def decl (init : Json) : M XP (Nat × Nat) :=
  M.bind (allocLit 8 init) (fun v => M.bind (stateVar E false v) (fun x =>
    M.bind (stateVar E true (.prim (.int 0))) (fun n => M.pure (x, n))))

/-- The Number of a source of integers. -/
def intOf (h : H XP) (n : Nat) (v : SV XP) : Int :=
  match readSrc h (fun _ => v) n with | .prim (.int k) => k | _ => 0

/-- The mode "proxy" (sec-annex-d-core-executable). -/
def runProxy (j : Json) : Json :=
  let effs := (arr (j.getObjValD "eff")).toArray
  let eq : Nat → SV XP → SV XP → Bool := fun _ => svEq O
  let σ0 : Nat → SV XP := fun i => if i = cell then .mem h0 else .unset
  let r0 := (decl (j.getObjValD "init") h0).exec eq σ0
  let (x, n, h1) := match r0.1 with | .ok (x, n) h => (x, n, h) | .err _ h => (0, 0, h)
  let g : Graph (SV XP) :=
    { fn := fun k => .read (.src n) (fun v =>
        -- `d0`: each value of `n` gives another object; `d1`: 1 whenever `n` is positive
        if k = 0 then .pure (.js (.ho (1000 + (intOf h1 n v).toNat)))
        else .pure (.js (.prim (.int (if intOf h1 n v > 0 then 1 else 0))))),
      eff := fun e =>
        let r := effs.getD e Json.null
        if let .ok k := r.getObjValAs? Nat "der" then .read (.der k) (fun _ => .done)
        else if let .ok k := r.getObjVal? "key" then react .effect (readsProp E x (keyOf k))
        else react .effect (readsVar x),
      nEff := effs.size,
      srcEq := some eq }
  let st0 := topRun g (top (M.bind (decl (j.getObjValD "init")) (fun _ => M.pure ()))) (SvelteReactivity.init g σ0)
  let step := fun (acc : List Json × St (SV XP)) (p : Json × Nat) =>
    let (out, st) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      (out, topRun g (top (M.bind (allocLit 8 (idx a 1)) (fun w =>
        M.bind (getVar x) (fun v => vSet E v (keyOf (idx a 0)) w)))) st)
    else if let .ok k := o.getObjVal? "delete" then
      (out, topRun g (top (M.bind (getVar x) (fun v => vDelete E v (keyOf k)))) st)
    else if let .ok a := o.getObjVal? "assign" then
      (out, topRun g (top (M.bind (allocLit 8 a) (fun v => setVar E x false v))) st)
    else if let .ok a := o.getObjVal? "n" then (out, topRun g (top (setVar E n true (valOf a))) st)
    else
      let (res, st') : String × St (SV XP) := match Pkg05DerivedEffects06.flush g (fun _ => []) 1000 100 st with  -- no effect writes
        | .ok s => ("ok", s)
        | .depthExceeded s => ("depth", s)
        | .error s => ("error", s)
      (out ++ [Json.mkObj [("op", toJson k), ("result", Json.str res),
        ("runs", Json.arr ((runs (st'.ev.drop st.ev.length)).map (fun e => toJson e)).toArray)]], st')
  let (out, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], st0)
  Json.mkObj [("steps", Json.arr out.toArray)]

end proxy

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  match (j.getObjValAs? String "mode").toOption.getD "effects" with
  | "effects" => .ok (runEffects j)
  | "roots" => .ok (runRoots j)
  | "proxy" => .ok (runProxy j)
  | m => .error s!"unknown mode {m}"

/-- The command of the package 05-derived-effects-06 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-05-derived-effects-06",
     summary := "run a program of effects that write, of effect roots, or of effects that read state proxies, with the rounds, the teardown reads and the dependencies of each effect (Annex D.1, package 05-derived-effects-06)",
     run := run }]

end SvelteReactivity.Pkg05DerivedEffects06.Cmd
