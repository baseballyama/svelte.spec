/-
  Annex D.1, package 07-reactivity-07: the command `svelte-model pkg-07-reactivity-07`
  (sec-annex-d-core-executable), which runs the machine of the theorems (`mount`, `runOp`,
  `Pkg07Reactivity07Machine.lean`) on a component (`compile`, `Pkg07Reactivity07Comp.lean`) given as JSON, with
  integer values.

    { "src": [v...], "der": [{ "reads": [R...], "ret": E }...], "comp": C, "ops": [O...] }

  Signals, expressions E and reads R of deriveds are those of `svelte-model machine`; `null` is the text of an
  element that is not in the document. A component C is
  { "pre": [F...], "els": [[n, sig]...], "items": [I...], "tn": t, "users": [F...] }; an item I is { "child": C },
  { "if": sig, "nm": n, "of": [C, C?] } (key 0 if the value is not 0, key 1 otherwise) or
  { "each": [sig...], "nm": n, "of": [C...] } (the keys k whose signal is not 0). An effect F is
  { "nm": n, "body": [S...], "td": [sig...]? }: its teardown logs -1 and the signals. A statement S is
  {"read": sig}, {"readU": sig}, {"look": n}, {"write": [i, E]}, {"when": [E, [S...]]} (if E is not 0),
  {"effect": F}, {"pre": F} or {"say": true}, which logs the values read so far. An operation O is
  {"set": [i, v]} or {"flush": true}.

  Output: { "log": [[[nm, v...]...]...], "text": [[...]...] }: what the mount and each operation log, and the texts
  of the elements 0, 1, ... "els" after them. A program that runs out of fuel gives an error.
-/
import SvelteReactivity.Pkg07Reactivity07Comp
import SvelteReactivity.MachineCommand

namespace SvelteReactivity.Pkg07Reactivity07.Cmd

open Lean SvelteReactivity SvelteReactivity.XM SvelteReactivity.XM.Cmd

mutual
/-- A statement of the function of an effect. -/
inductive S where
  | read (s : Sig)
  | readU (s : Sig)
  | look (n : Nat)
  | write (i : Nat) (e : Ex)
  | when (e : Ex) (l : Ss)
  | effect (pre : Bool) (nm : Nat) (body : Ss) (td : Option (List Sig))
  | say
/-- A list of statements. -/
inductive Ss where
  | nil
  | cons (s : S) (l : Ss)
end

def ints (env : List (Option Int)) : List Int := env.map (·.getD 0)

/-- A teardown that logs -1 and the values of the signals. -/
def tdOf : List Sig → List (Option Int) → Td Int Nat
  | [], env => .say (some (-1) :: env) .done
  | s :: l, env => .read s (fun r => tdOf l (env ++ [r.toOption]))

mutual
/-- The function of a statement, in continuation-passing style. -/
def runS : S → List (Option Int) → (List (Option Int) → UFn Int Nat) → UFn Int Nat
  | .read s, env, k => .read s (fun r => k (env ++ [r.toOption]))
  | .readU s, env, k => .readU s (fun r => k (env ++ [r.toOption]))
  | .look n, env, k => .look n (fun r => k (env ++ [r]))
  | .write i e, env, k => .write i (e.eval (ints env)) (k env)
  | .when e l, env, k => if e.eval (ints env) = 0 then k env else runSs l env k
  | .effect p nm body td, env, k =>
    .effect p nm (runSs body [] (fun _ => .ret (match td with | none => .done | some l => tdOf l []))) (k env)
  | .say, env, k => .say env (k env)
def runSs : Ss → List (Option Int) → (List (Option Int) → UFn Int Nat) → UFn Int Nat
  | .nil, env, k => k env
  | .cons s l, env, k => runS s env (fun env => runSs l env k)
end

def natF (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0

def natAt (j : Json) (i : Nat) : Nat := (idx j i).getNat?.toOption.getD 0

mutual
/-- Statements, read to a depth of `n`. -/
def parseS : Nat → Json → S
  | 0, _ => .say
  | n + 1, j =>
    if let .ok s := j.getObjVal? "read" then .read (parseSig s)
    else if let .ok s := j.getObjVal? "readU" then .readU (parseSig s)
    else if let .ok k := j.getObjValAs? Nat "look" then .look k
    else if let .ok a := j.getObjVal? "write" then .write (natAt a 0) (parseEx (idx a 1))
    else if let .ok a := j.getObjVal? "when" then .when (parseEx (idx a 0)) (parseSs n (arr (idx a 1)))
    else if let .ok f := j.getObjVal? "effect" then
      .effect false (natF f "nm") (parseSs n (arr (f.getObjValD "body"))) (tdSigs f)
    else if let .ok f := j.getObjVal? "pre" then
      .effect true (natF f "nm") (parseSs n (arr (f.getObjValD "body"))) (tdSigs f)
    else .say
def parseSs : Nat → List Json → Ss
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | n + 1, j :: l => .cons (parseS n j) (parseSs n l)
def tdSigs (f : Json) : Option (List Sig) := (f.getObjVal? "td").toOption.map (fun a => (arr a).map parseSig)
end

/-- An effect of a script. -/
def parseF (j : Json) : Nat × UFn Int Nat :=
  (natF j "nm", runSs (parseSs 200 (arr (j.getObjValD "body"))) []
    (fun _ => .ret (match tdSigs j with | none => .done | some l => tdOf l [])))

/-- The expression of an `{#each}`: the keys whose signal is not 0. -/
def eachTest : List Sig → Nat → List Nat → BFn Int Nat
  | [], _, ks => .keys ks
  | s :: l, i, ks => .read s (fun r => eachTest l (i + 1) (if r.toOption.getD 0 = 0 then ks else ks ++ [i]))

mutual
/-- A component, read to a depth of `n`. -/
def parseC : Nat → Json → Comp Int Nat
  | 0, _ => .mk [] [] .nil 0 []
  | n + 1, j => .mk ((arr (j.getObjValD "pre")).map parseF)
      ((arr (j.getObjValD "els")).map (fun p => (natAt p 0, parseSig (idx p 1))))
      (parseI n (arr (j.getObjValD "items"))) (natF j "tn") ((arr (j.getObjValD "users")).map parseF)
def parseI : Nat → List Json → Items Int Nat
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | n + 1, j :: l =>
    if let .ok c := j.getObjVal? "child" then .child (parseC n c) (parseI n l)
    else
      let cs := (arr (j.getObjValD "of")).toArray
      let content := fun k => parseC n (cs.getD k Json.null)
      if let .ok s := j.getObjVal? "if" then
        .block (natF j "nm") (.read (parseSig s) (fun r => .keys [if r.toOption.getD 0 = 0 then 1 else 0])) content (parseI n l)
      else .block (natF j "nm") (eachTest ((arr (j.getObjValD "each")).map parseSig) 0 []) content (parseI n l)
end

/-- An operation. -/
def parseOp (j : Json) : Op Int :=
  match j.getObjVal? "set" with
  | .ok a => .set (natAt a 0) ((idx a 1).getInt?.toOption.getD 0)
  | .error _ => .flush

def valJ : Option Int → Json
  | some v => toJson v
  | none => .null

/-- What the state logged after the first `n` events. -/
def logJ (st : St Int Nat) (n : Nat) : Json :=
  Json.arr ((st.log.drop n).filterMap (fun e => match e with
    | .run _ => none
    | .say e l => some (Json.arr (toJson (st.effs e).nm :: l.map valJ).toArray))).toArray

def fuel : Nat := 2000

/-- Runs a program (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  let ders := (arr (j.getObjValD "der")).toArray
  let g : XGraph Int Nat Unit :=
    { fn := fun d => if h : d < ders.size then parseDer ders[d] else .ret 0,
      strictEq := fun a b => decide (a = b), stale := (), isError := fun _ => true }
  let src := ((arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)).toArray
  let ne := natF j "els"
  let texts := fun (st : St Int Nat) => Json.arr ((List.range ne).map (fun n => valJ (look st n))).toArray
  let st0 := mount g (toFn (compile (parseC 60 (j.getObjValD "comp")))) (St.init (fun i => src.getD i 0))
  let r := (arr (j.getObjValD "ops")).foldl (fun (a : St Int Nat × List Json × List Json) o =>
    let st := runOp g fuel a.1 (parseOp o)
    (st, a.2.1 ++ [logJ st a.1.log.length], a.2.2 ++ [texts st])) (st0, [logJ st0 0], [texts st0])
  if r.1.stuck then .error "out of fuel"
  else .ok (Json.mkObj [("log", Json.arr r.2.1.toArray), ("text", Json.arr r.2.2.toArray)])

/-- The command. -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-07", summary := "order of the effects of a component in a flush (package 07-reactivity-07)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity07.Cmd
