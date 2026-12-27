/-
  Annex D.9 (SvelteAsync), work package 08-async-11: the command `pkg-08-async-11` of `svelte-model`.

  A program has `sources` (integers), `nodes` (`{kind: "sync" | "asy" | "block" | "eff", expr, sig, par: [block,
  value]}`), and `inputs`: `{"update": [[i, v], ...]}`, `{"fork": [[i, v], ...]}`, `{"commit": i}` and
  `{"discard": i}` (the number of the fork, in the order of their creation) and `{"pick": k, "value": v}` (the k-th
  pending evaluation settles; without `value`, with `1000 * (node + 1) + request`). The command runs `mount` and
  `step` of `Pkg08Async11.lean` and writes, after the mount and after every input, the evaluations started and those
  aborted, as `[node, number, value, signal]`, the pending ones, the values of the real world, and the number of open
  batches.
-/
import SvelteAsync.Pkg08Async11

namespace SvelteAsync.Pkg08Async11.Exe

open SvelteCore
open Lean (Json)

/-- An expression of the programs of the command. -/
inductive Ex where
  | src (i : Nat)
  | nod (k : Nat)
  | lit (n : Int)
  | add (a b : Ex)
  | mul (a b : Ex)
  | ite (c a b : Ex)

def Ex.prog : Ex → (Int → Body Int) → Body Int
  | .src i, c => .src i c
  | .nod k, c => .nod k c
  | .lit n, c => c n
  | .add a b, c => a.prog fun x => b.prog fun y => c (x + y)
  | .mul a b, c => a.prog fun x => b.prog fun y => c (x * y)
  | .ite d a b, c => d.prog fun x => if x ≠ 0 then a.prog c else b.prog c

def Ex.ofJson : Nat → Json → Except String Ex
  | 0, _ => .error "expression too deep"
  | n + 1, .arr #[.str op, a] => do
    match op with
    | "src" => return .src (← a.getNat?)
    | "nod" => return .nod (← a.getNat?)
    | "lit" => return .lit (← a.getInt?)
    | _ => throw s!"invalid expression {op} at depth {n}"
  | n + 1, .arr #[.str "add", a, b] => do return .add (← Ex.ofJson n a) (← Ex.ofJson n b)
  | n + 1, .arr #[.str "mul", a, b] => do return .mul (← Ex.ofJson n a) (← Ex.ofJson n b)
  | n + 1, .arr #[.str "ite", c, a, b] => do return .ite (← Ex.ofJson n c) (← Ex.ofJson n a) (← Ex.ofJson n b)
  | _, j => .error s!"invalid expression {j.compress}"

def arrOf (j : Json) (k : String) : Except String (Array Json) :=
  match j.getObjValD k with
  | .null => return #[]
  | v => v.getArr?

structure Node where
  kind : Kind
  body : Body Int
  par : Option (Nat × Int)

def nodeOfJson (j : Json) : Except String Node := do
  let k ← match j.getObjValD "kind" with
    | .str "sync" => pure Kind.sync
    | .str "asy" => pure Kind.asy
    | .str "block" => pure Kind.block
    | .str "eff" => pure Kind.eff
    | k => throw s!"invalid kind {k.compress}"
  let b := (← Ex.ofJson 32 (j.getObjValD "expr")).prog .ret
  let par ← match j.getObjValD "par" with
    | .arr #[p, v] => pure (some (← p.getNat?, ← v.getInt?))
    | _ => pure none
  return ⟨k, if j.getObjValD "sig" == .bool true then .sig b else b, par⟩

def progOfJson (j : Json) : Except String (Prog Int) := do
  let ss ← (← arrOf j "sources").mapM (·.getInt?)
  let ns ← (← arrOf j "nodes").mapM nodeOfJson
  return { nS := ss.size, init := fun s => ss.getD s 0, n := ns.size,
           kind := fun k => (ns[k]?.map Node.kind).getD .sync,
           body := fun k => (ns[k]?.map Node.body).getD (.ret 0),
           par := fun k => ns[k]?.bind Node.par }

/-- An input of the command. -/
inductive CIn where
  | plain (x : Input Int)
  | commit (k : Nat)
  | discard (k : Nat)
  | pick (k : Nat) (v : Option Int)

def writes (j : Json) : Except String (List (Nat × Int)) := do
  (← j.getArr?).toList.mapM fun
    | .arr #[i, v] => do return (← i.getNat?, ← v.getInt?)
    | w => throw s!"invalid write {w.compress}"

def cinOfJson (j : Json) : Except String CIn := do
  match j.getObjVal? "update" with
  | .ok ws => return .plain (.update (← writes ws))
  | _ => match j.getObjVal? "fork" with
  | .ok ws => return .plain (.fork (← writes ws))
  | _ => match j.getObjVal? "commit" with
  | .ok k => return .commit (← k.getNat?)
  | _ => match j.getObjVal? "discard" with
  | .ok k => return .discard (← k.getNat?)
  | _ => match j.getObjVal? "pick" with
  | .ok k => return .pick (← k.getNat?) ((j.getObjVal? "value").toOption.bind (·.getInt?.toOption))
  | _ => throw s!"invalid input {j.compress}"

/-- The starts of the evaluations that have not settled and are not obsolete, the oldest first. -/
def pending (P : Prog Int) (st : St Int) : List (Start Int) :=
  (st.log.filter fun s => (owner P st s.ev.id).isSome).reverse

/-- The input of the machine, with the numbers of the forks made so far. -/
def input (P : Prog Int) (st : St Int) (forks : List Nat) : CIn → Input Int
  | .plain x => x
  | .commit k => .commit (forks.getD k st.next)
  | .discard k => .discard (forks.getD k st.next)
  | .pick k v => match (pending P st)[k]? with
    | some s => .settle s.ev.id (v.getD (1000 * (s.node + 1) + s.ev.val))
    | none => .settle st.next 0

def startJson (s : Start Int) : Json :=
  .arr #[Lean.toJson s.node, Lean.toJson s.ev.id, Lean.toJson s.ev.val, .bool s.ev.sig, .bool s.spec]

def report (P : Prog Int) (st st' : St Int) (inp : Json) : Json :=
  let new := (st'.log.take (st'.log.length - st.log.length)).reverse
  let ab := st'.log.reverse.filter fun s => s.ev.sig && st'.ab.contains s.ev.id && !st.ab.contains s.ev.id
  let v := st'.com.view P
  let shown := st'.bs.all (·.id != 0)
  .mkObj [("input", inp), ("starts", .arr (new.map startJson).toArray), ("aborts", .arr (ab.map startJson).toArray),
    ("pending", .arr ((pending P st').map startJson).toArray), ("batches", Lean.toJson st'.bs.length),
    ("shown", .bool shown),
    ("values", .arr ((List.range P.n).map fun j =>
      if shown && alive P v j then (match P.kind j with
        | .eff => (match st'.com.ev j with | some e => Lean.toJson e.val | none => .null)
        | _ => (match den P v j with | some x => Lean.toJson x | none => .null)) else .null).toArray)]

def inputJson (P : Prog Int) (st : St Int) (forks : List Nat) (c : CIn) : Json :=
  match input P st forks c, c with
  | .settle id v, .pick _ _ => match st.log.find? (·.ev.id == id) with
    | some s => .arr #[Lean.toJson s.node, Lean.toJson s.ev.id, Lean.toJson s.ev.val, Lean.toJson v]
    | none => .null
  | _, _ => .null

def go (P : Prog Int) : List CIn → St Int → List Nat → List Json
  | [], _, _ => []
  | c :: cs, st, forks =>
    let x := input P st forks c
    let st' := step P st x
    let forks' := match x with | .fork _ => forks ++ [st.next] | _ => forks
    report P st st' (inputJson P st forks c) :: go P cs st' forks'

def runOne (j : Json) : Except String Json := do
  let P ← progOfJson j
  let is ← (← arrOf j "inputs").toList.mapM cinOfJson
  return .arr (report P start0 (mount P) .null :: go P is (mount P) []).toArray

def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runOne)
  | _ => runOne j

/-- The command of the package. -/
def command : Command :=
  { name := "pkg-08-async-11",
    summary := "evaluations of all kinds of reactions and their abort signals across batches and forks (sec-annex-d-async)",
    run := runMany }

end SvelteAsync.Pkg08Async11.Exe
