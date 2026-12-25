/-
  Annex D.9 (SvelteAsync), work package 08-async-06: the command `pkg-08-async-06` of `svelte-model`.

  A program with the field `mode` is one of:
  * `"run"`: a program of `async-ext` (sec-annex-d-async-ext-executable) with the fields `syn` (the numbers of the
    expressions that are synchronous deriveds), `drvs` (`{unit, expr}`) and `reactions` (`{kind, d, late,
    unit, gate, sig, expr}`), and inputs as those of `pkg-08-async-03`, and `{"destroy": [reaction, ...]}`. It runs
    `xstart` and `xstep` of `Pkg08Async06.lean`, and writes after every input the DOM, the values of the
    `expr` reactions, the runs `[reaction, number, value]` and aborts `[reaction, number]` of the others in their
    order, the aborted signals of evaluations of expressions, and the pending calls;
  * `"script"`: `scripts` (lists of `"await"` and `[kind, id]`) and `events`; it runs `gstep` of
    `Pkg08Async06Script.lean` and writes the declarations made with their contexts;
  * `"order"`: `async`, `sources`, `tree` and `updates`; it runs `mountT` and `flushT` of
    `Pkg08Async06Order.lean` and writes the runs of the effects.
-/
import SvelteAsync.Pkg08Async06Script
import SvelteAsync.Pkg08Async06Order
import SvelteAsync.Pkg08Async03Exe

namespace SvelteAsync.Full.Pkg08Async06

open SvelteCore
open SvelteAsync (Rid)
open SvelteAsync.Full.Pkg08Async03 (Comp FEvent PInput pinputOfJson fpending)
open Lean (Json)

/-! ## Running reactions -/

/-- An expression: what a reaction can read, integers, sums, products and conditionals. -/
inductive REx where
  | key (k : RKey)
  | lit (n : Int)
  | add (a b : REx)
  | mul (a b : REx)
  | ite (c a b : REx)

def REx.prog : REx → (Int → RP Int) → RP Int
  | .key k, c => .read k c
  | .lit n, c => c n
  | .add a b, c => a.prog (fun x => b.prog (fun y => c (x + y)))
  | .mul a b, c => a.prog (fun x => b.prog (fun y => c (x * y)))
  | .ite d a b, c => d.prog (fun x => if x ≠ 0 then a.prog c else b.prog c)

/-- The value of an expression that reads only sources. -/
def REx.eval (s : Nat → Int) : REx → Int
  | .key (.key (.sig (.src i))) => s i
  | .key _ => 0
  | .lit n => n
  | .add a b => a.eval s + b.eval s
  | .mul a b => a.eval s * b.eval s
  | .ite c a b => if c.eval s ≠ 0 then a.eval s else b.eval s

def REx.ofJson : Nat → Json → Except String REx
  | 0, _ => .error "expression too deep"
  | n + 1, .arr #[.str op, a] => do
    match op with
    | "src" => return .key (.key (.sig (.src (← a.getNat?))))
    | "asy" => return .key (.key (.asy (← a.getNat?)))
    | "pend" => return .key (.pend (← a.getNat?))
    | "drv" => return .key (.drv (← a.getNat?))
    | "lit" => return .lit (← a.getInt?)
    | _ => throw s!"invalid expression {op} at depth {n}"
  | n + 1, .arr #[.str "add", a, b] => do return .add (← REx.ofJson n a) (← REx.ofJson n b)
  | n + 1, .arr #[.str "mul", a, b] => do return .mul (← REx.ofJson n a) (← REx.ofJson n b)
  | n + 1, .arr #[.str "ite", c, a, b] => do return .ite (← REx.ofJson n c) (← REx.ofJson n a) (← REx.ofJson n b)
  | _, j => .error s!"invalid expression {j.compress}"

def arrOf (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjValD k with
  | .null => return #[]
  | v => v.getArr?

def natOf (j : Json) (k : String) : Except String Nat :=
  match j.getObjValD k with
  | .null => return 0
  | v => v.getNat?

def boolOf (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok (.bool b) => b | _ => false

def rxOfJson (j : Json) : Except String (Rx Int) := do
  let k ← match j.getObjValD "kind" with
    | .str "pre" => pure Kind.pre
    | .str "expr" => pure Kind.expr
    | .str "user" => pure Kind.user
    | .str "der" => pure (Kind.der (← natOf j "d") (boolOf j "late"))
    | _ => throw s!"invalid kind {j.compress}"
  let e := (← REx.ofJson 32 (j.getObjValD "expr")).prog .pure
  return { kind := k, unit := ← natOf j "unit", gate := ← (← arrOf j "gate").toList.mapM (·.getNat?),
           body := if boolOf j "sig" then .signal e else e }

def progOfJson (j : Json) : Except String (Prog Int) := do
  let A ← extAppOfJson j
  let syn ← (← arrOf j "syn").toList.mapM (·.getNat?)
  let ds ← (← arrOf j "drvs").mapM (fun d => do return (← natOf d "unit", ← REx.ofJson 32 (d.getObjValD "expr")))
  let rs ← (← arrOf j "reactions").mapM rxOfJson
  return { P := { A := A, nE := 0, ep := fun _ => .pure 0 }, syn := fun k => syn.contains k, num := fun n => n,
           drv := fun d => match ds[d]? with | some (_, e) => e.prog .pure | none => .pure 0,
           du := fun d => (ds[d]?.map Prod.fst).getD 0, nR := rs.size,
           rx := fun i => (rs[i]?).getD { kind := .user, body := .pure 0 } }

theorem settleSyn_succ (Q : Prog Int) : ∀ (n : Nat) (x : XSt Int), settleSyn Q n (settleSyn Q 1 x) = settleSyn Q (n + 1) x
  | 0, _ => rfl
  | n + 1, x => by
    cases h : synPending Q x.t.s with
    | nil => simp only [settleSyn, h]
    | cons r l => simp only [settleSyn, h]

/-- The requests of the runs that have been pending. -/
abbrev Seen := List (Rid × Int)

def see (s : Pkg08Async03.FSt Int) (l : Seen) : Seen :=
  (fpending s).foldl (fun acc r => if acc.any (fun y => y.1 == r.rid) then acc else acc ++ [(r.rid, r.req)]) l

/-- `settleSyn`, noting the requests. -/
def settleSee (Q : Prog Int) : Nat → XSt Int × Seen → XSt Int × Seen
  | 0, p => (p.1, see p.1.t.s p.2)
  | n + 1, p => settleSee Q n (settleSyn Q 1 p.1, see p.1.t.s p.2)

/-- Noting the requests changes nothing. -/
theorem settleSee_fst (Q : Prog Int) : ∀ (n : Nat) (p : XSt Int × Seen), (settleSee Q n p).1 = settleSyn Q n p.1
  | 0, _ => rfl
  | n + 1, p => by simp only [settleSee]; rw [settleSee_fst Q n]; exact settleSyn_succ Q n p.1

/-- The evaluations of synchronous deriveds that one input can cause are settled with this fuel. -/
def fuel : Nat := 64

/-- The state of the executable. -/
structure XX where
  x : XSt Int
  seen : Seen := []
  old : Nat := 0
  gone : List Rid := []

def XX.obs (Q : Prog Int) (a : XX) (o : Option (Nat × Int × Int)) : Json :=
  let x := a.x
  let st := x.t.s.st
  let new := x.log.drop a.old
  let ab := (Pkg08Async05.aborts x.t).eraseDups.filter (fun r => !a.gone.contains r)
  Json.mkObj [("dom", match dom Q.P.A st with | none => .null | some l => domJson l),
    ("exprs", .arr (((List.range Q.nR).filter (fun i => (Q.rx i).kind = .expr)).filterMap (fun i =>
      (x.cur i).map (fun c => Json.arr #[nat i, int c.val]))).toArray),
    ("log", .arr (new.filterMap (fun e => match e with
      | .run r => if (Q.rx r.i).kind = .expr then none else some (Json.arr #[nat r.i, nat r.gen, int r.val])
      | .abort i g => some (Json.arr #[nat i, nat g]))).toArray),
    ("signals", .arr ((ab.filter (fun r => Q.P.A.sig r.expr)).filterMap (fun r =>
      (a.seen.find? (fun y => y.1 == r)).map (fun y => Json.arr #[nat r.expr, int y.2]))).toArray),
    ("pending", .arr (((fpending x.t.s).filter (fun r => !Q.syn r.rid.expr)).map (fun r => Json.arr #[nat r.rid.expr, int r.req])).toArray),
    ("shown", .arr (st.rev.map nat).toArray),
    ("synLeft", .bool (!(synPending Q x.t.s).isEmpty)),
    ("resolved", match o with | some (j, q, v) => .arr #[nat j, int q, int v] | none => .null)]

/-- The events of the machine that an input of the executable stands for. -/
def eventsOf (Q : Prog Int) (x : XSt Int) : PInput → List (FEvent Int) × Option (Nat × Int × Int)
  | .f (.update t ws) => ([.input (.update t ws)], none)
  | .f (.resolveAll j q v) => (((fpending x.t.s).filter (fun r => r.rid.expr == j && r.req == q)).map (fun r => .input (.resolve r.rid v)), some (j, q, v))
  | .f (.pick k) =>
    let ps := (fpending x.t.s).filter (fun r => !Q.syn r.rid.expr)
    match ps[k % (max ps.length 1)]? with
    | some r => ((ps.filter (fun s => s.rid.expr == r.rid.expr && s.req == r.req)).map (fun s => .input (.resolve s.rid (answerF r.rid.expr r.req))),
        some (r.rid.expr, r.req, answerF r.rid.expr r.req))
    | none => ([], none)
  | .stale _ => ([], none)
  | .fork t ws => ([.fork t ws], none)
  | .commit t => ([.commitFork t], none)
  | .discard t => ([.discard t], none)

/-- An input: its events, the values of synchronous deriveds, and the microtask of the counts. For one event it is
  `xstep` (`doInput_one`). -/
def doInput (Q : Prog Int) (es : List (FEvent Int)) (p : XSt Int × Seen) : XSt Int × Seen :=
  let q := settleSee Q fuel (es.foldl (xin Q) p.1, p.2)
  (tick Q q.1, q.2)

theorem doInput_one (Q : Prog Int) (e : FEvent Int) (p : XSt Int × Seen) : (doInput Q [e] p).1 = xstep Q fuel p.1 e := by
  simp only [doInput, settleSee_fst]; rfl

def runRun (j : Json) : Except String Json := do
  let Q ← progOfJson j
  let inputs ← arrOf j "inputs"
  let m := settleSee Q fuel (xmount Q, [])
  let a0 : XX := { x := tick Q m.1, seen := m.2 }
  let mut a := a0
  let mut out : List Json := []
  for (i, n) in inputs.toList.zipIdx do
    let start : XX := { a with old := a.x.log.length, gone := Pkg08Async05.aborts a.x.t }
    match i.getObjVal? "destroy" with
    | .ok l =>
      let is ← (← l.getArr?).toList.mapM (·.getNat?)
      a := { start with x := tick Q (destroy a.x is) }
      out := out ++ [a.obs Q none]
    | .error _ =>
      let (es, o) := eventsOf Q a.x (← pinputOfJson n i)
      let p := doInput Q es (a.x, a.seen)
      a := { start with x := p.1, seen := p.2 }
      out := out ++ [a.obs Q o]
  return Json.mkObj [("mount", a0.obs Q none), ("steps", .arr out.toArray)]

/-! ## Scripts -/

def dkOf : String → Except String DKind
  | "user" => return .user
  | "pre" => return .pre
  | "derived" => return .derived
  | s => throw s!"invalid declaration {s}"

def ctxJson (c : Ctx) : Json := .arr #[nat c.comp, nat c.eff]

def runScript (j : Json) : Except String Json := do
  let ps ← (← arrOf j "scripts").mapM (fun s => do
    (← s.getArr?).toList.mapM (fun c => do
      match c with
      | .str "await" => return Cmd.await
      | .arr #[.str k, id] => return Cmd.decl (← dkOf k) (← id.getNat?)
      | _ => throw s!"invalid statement {c.compress}"))
  let es ← (← arrOf j "events").toList.mapM (fun e => do
    match e with
    | .arr #[.str "init", c, a, b] => return GEv.init (← c.getNat?) ⟨← a.getNat?, ← b.getNat?⟩
    | .arr #[.str "settle", c] => return GEv.settle (← c.getNat?)
    | .arr #[.str "destroy", c] => return GEv.destroy (← c.getNat?)
    | .arr #[.str "other", a, b] => return GEv.other (some ⟨← a.getNat?, ← b.getNat?⟩)
    | .arr #[.str "other"] => return GEv.other none
    | _ => throw s!"invalid event {e.compress}")
  let (_, out) := es.foldl (fun (p : G × List Json) e =>
    let g := gstep p.1 e
    (g, p.2 ++ [Json.arr ((g.made.drop p.1.made.length).map (fun m => Json.arr #[nat m.by_, nat m.id, ctxJson m.ctx])).toArray]))
    (ginit (fun c => (ps[c]?).getD []), [])
  return .arr out.toArray

/-! ## The order of a flush -/

/-- A list of effects: `{id, comp, kind, expr, odd, even, key}`; a block shows `odd` or `even`, and with `key` it creates its
  content again for every new value. -/
def treeOfJson : Nat → List Json → Except String (ET Int)
  | 0, _ => .error "tree too deep"
  | _ + 1, [] => return .nil
  | n + 1, j :: js => do
    let k ← match j.getObjValD "kind" with
      | .str "block" => pure EK.block
      | .str "render" => pure EK.render
      | .str "pre" => pure EK.pre
      | .str "user" => pure EK.user
      | _ => throw s!"invalid effect {j.compress}"
    let e ← REx.ofJson 32 (j.getObjValD "expr")
    let odd ← treeOfJson n (← arrOf j "odd").toList
    let even ← treeOfJson n (← arrOf j "even").toList
    let key := boolOf j "key"
    return .node (← natOf j "id") (← natOf j "comp") k (fun s => e.eval s) none (fun v => if key then v else v % 2)
      (fun v => if v % 2 ≠ 0 then odd else even) .nil (← treeOfJson n js)

def runOrder (j : Json) : Except String Json := do
  let init ← (← arrOf j "sources").mapM (·.getInt?)
  let t ← treeOfJson 64 (← arrOf j "tree").toList
  let ups ← (← arrOf j "updates").mapM fwritesOfJson
  let show_ (l : List (ERun Int)) : Json := .arr (l.map (fun r => Json.arr #[nat r.id, int r.val, .bool r.fresh])).toArray
  let s0 : Nat → Int := fun i => init.getD i 0
  let m := mountT s0 t
  let (_, _, out) := ups.foldl (fun (p : (Nat → Int) × ET Int × List Json) ws =>
    let s := ws.foldl (fun (s : Nat → Int) w => fun i => if i = w.1 then w.2 else s i) p.1
    let r := flushT (boolOf j "async") s p.2.1
    (s, r.1, p.2.2 ++ [show_ r.2])) (s0, m.1, [])
  return Json.mkObj [("mount", show_ m.2), ("steps", .arr out.toArray)]

/-! ## The command -/

def runOne (j : Json) : Except String Json :=
  match j.getObjValD "mode" with
  | .str "run" => runRun j
  | .str "script" => runScript j
  | .str "order" => runOrder j
  | m => .error s!"invalid mode {m.compress}"

def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runOne)
  | _ => runOne j

/-- The commands of the package. -/
def pkg08Async06Commands : List Command :=
  [{ name := "pkg-08-async-06",
     summary := "effects, abort signals and $effect.pending() in async mode, scripts with awaits, and the order of a flush (sec-annex-d-async)",
     run := runMany }]

end SvelteAsync.Full.Pkg08Async06
