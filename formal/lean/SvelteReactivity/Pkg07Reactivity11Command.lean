/-
  Annex D.1, package 07-reactivity-11: the command `svelte-model pkg-07-reactivity-11`
  (sec-annex-d-core-executable), which runs the machine of `Pkg07Reactivity11Machine.lean` on a program
  given as JSON.

    { "src": [v...], "der": [D...], "eff": [E...], "ops": [O...], "limit": n? }

  The format is the one of `svelte-model pkg-07-reactivity-02`, with one more statement in the body of an
  effect: {"flush": true} calls `flushSync()`. A statement of a body can have `"if": k`: it is performed
  only if the `k`-th value that the body has read is not 0. A derived reads sources and deriveds with a
  smaller number (reads of others are left out). `limit` is the round limit (1000 if it is absent).
  Output: for each flush or destruction, whether it returned normally, the runs and the teardown calls
  with the instance of the effect, the values that the teardowns read ("tdr", in order), and the values
  of the sources. The values that the teardowns read are the `rd` events of the history that the theorems
  of `Pkg07Reactivity11Reqs.lean` are about.
-/
import SvelteReactivity.Pkg07Reactivity11Machine
import SvelteReactivity.Pkg07Reactivity02Command

namespace SvelteReactivity.Pkg07Reactivity11.Cmd

open Lean SvelteReactivity SvelteReactivity.XM.Cmd

/-- The program of derived `k` without its reads of deriveds that are not before it. -/
def cut (k : Nat) : Prog Int → Prog Int
  | .pure v => .pure v
  | .read (.src i) f => .read (.src i) (fun v => cut k (f v))
  | .read (.der j) f => if j < k then .read (.der j) (fun v => cut k (f v)) else .pure 0

theorem cut_below (k : Nat) : ∀ p : Prog Int, (cut k p).Below k
  | .pure _ => trivial
  | .read (.src i) f => ⟨fun _ h => (by cases h), fun v => cut_below k (f v)⟩
  | .read (.der j) f => by
    unfold cut
    split
    · rename_i h; exact ⟨fun _ e => (by cases e; exact h), fun v => cut_below k (f v)⟩
    · trivial

/-- The signals of a program. -/
def prgOf (j : Json) : Prg Int :=
  let src := ((arr (j.getObjValD "src")).map (fun v => v.getInt?.toOption.getD 0)).toArray
  let ders := (arr (j.getObjValD "der")).toArray
  { g := { fn := fun k => cut k (Pkg07Reactivity02.Cmd.der (ders.getD k Json.null)), eff := fun _ => .done, nEff := 0 }
    vals := fun i => src.getD i 0
    limit := (j.getObjValAs? Nat "limit").toOption.getD 1000
    acyclic := fun _ => cut_below _ _
    std := ⟨rfl, fun _ _ _ h _ _ => by simpa [Graph.derEquals] using h⟩ }

/-- The function of a teardown; `env` holds the values read so far. -/
def tdOf : List Json → List Int → Td Int
  | [], _ => .done
  | s :: rest, env =>
    match s.getObjVal? "read", s.getObjVal? "readU", s.getObjVal? "write" with
    | .ok x, _, _ => .read (parseSig x) (fun v => tdOf rest (env ++ [v]))
    | _, .ok x, _ => .read (parseSig x) (fun v => tdOf rest (env ++ [v]))
    | _, _, .ok w => .write ((idx w 0).getNat?.toOption.getD 0) ((parseEx (idx w 1)).eval env) (tdOf rest env)
    | _, _, _ => tdOf rest env

/-- The function of an effect: the statements, then `k`. -/
def fnOf (k : Fn Int) : List Json → List Int → Fn Int
  | [], _ => k
  | s :: rest, env =>
    let on := match s.getObjValAs? Nat "if" with
      | .ok n => decide (env.getD n 0 ≠ 0)
      | .error _ => true
    match s.getObjVal? "read", s.getObjVal? "readU", s.getObjVal? "write", s.getObjVal? "flush" with
    | .ok x, _, _, _ => .read (parseSig x) (fun v => fnOf k rest (env ++ [v]))
    | _, .ok x, _, _ => .readU (parseSig x) (fun v => fnOf k rest (env ++ [v]))
    | _, _, .ok w, _ =>
      if on then .write ((idx w 0).getNat?.toOption.getD 0) ((parseEx (idx w 1)).eval env) (fnOf k rest env)
      else fnOf k rest env
    | _, _, _, .ok _ => if on then .flush (fun ok => if ok then fnOf k rest env else .throw) else fnOf k rest env
    | _, _, _, _ => fnOf k rest env

/-- The function of the effect `e`: its body, then the creation of its children. `n` bounds the depth. -/
def bodyOf (eff : Array Json) : Nat → Nat → Fn Int
  | 0, _ => .done
  | n + 1, e =>
    let j := eff.getD e Json.null
    let kids := (List.range eff.size).filter (fun c =>
      ((eff.getD c Json.null).getObjValAs? Nat "parent").toOption = some e)
    let fin : Fn Int := match j.getObjVal? "td" with
      | .ok t => .ret (tdOf (arr t) [])
      | .error _ => .done
    let mk := kids.foldr (fun c (k : Fn Int) => .spawn (kindOf (eff.getD c Json.null)) c (bodyOf eff n c) (fun _ => k)) fin
    fnOf mk (arr (j.getObjValD "body")) []
where
  kindOf (j : Json) : Kind := match (j.getObjValAs? String "kind").toOption.getD "user" with
    | "root" => .root
    | "pre" => .pre
    | _ => .user

/-- The values that the teardowns read in a history. -/
def readsOf (l : List (Ev Int)) : List Int := l.filterMap (fun e => match e with | .rd _ v => some v | _ => none)

/-- An observation as [kind, effect, instance]. -/
def obsJson : Obs → Json
  | .run n i => Json.arr #["run", toJson n, toJson i]
  | .td n i => Json.arr #["td", toJson n, toJson i]

/-- The command (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json :=
  let P := prgOf j
  let nSrc := (arr (j.getObjValD "src")).length
  let eff := (arr (j.getObjValD "eff")).toArray
  let fuel := 10000000
  let ex := fun (f : Fn Int) (m : M P) => go P fuel (.exec f) m
  -- the effect roots, in order
  let start : M P × Array Nat := (List.range eff.size).foldl (fun (m, ids) e =>
    if ((eff.getD e Json.null).getObjValAs? String "kind").toOption = some "root" then
      let r := ex (.spawn .root e (bodyOf eff (eff.size + 1) e) (fun _ => .done)) m
      (r.1, ids.push r.1.last)
    else (m, ids.push 0)) (M.init P, #[])
  let step := fun (acc : List Json × M P × Nat × Nat) (p : Json × Nat) =>
    let (out, m, nObs, nLog) := acc
    let (o, k) := p
    if let .ok a := o.getObjVal? "set" then
      (out, (ex (.write ((idx a 0).getNat?.toOption.getD 0) ((idx a 1).getInt?.toOption.getD 0) .done) m).1, nObs, nLog)
    else
      let f := fun (k : Bool → Fn Int) => match o.getObjValAs? Nat "destroy" with
        | .ok e => .stop (start.2.getD e 0) k
        | .error _ => .flush k
      let r := ex (f (fun ok => if ok then .done else .throw)) m
      let m := r.1
      let log := m.c.1.log
      (out ++ [Json.mkObj [("op", toJson k), ("ok", Json.bool (r.2 && !m.oof)),
        ("events", Json.arr ((m.obs.drop nObs).map obsJson).toArray),
        ("tdr", toJson (readsOf (log.drop nLog))),
        ("src", toJson ((List.range nSrc).map m.c.1.src.val))]], m, m.obs.length, log.length)
  let (out, _) := (arr (j.getObjValD "ops")).zipIdx.foldl step ([], start.1, 0, 0)
  .ok (Json.mkObj [("steps", Json.arr out.toArray)])

/-- The command of the package 07-reactivity-11 (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-07-reactivity-11",
     summary := "run a program of effects that call flushSync(), whose teardowns read and write, and print what every teardown read (Annex D.1, package 07-reactivity-11)",
     run := run }]

end SvelteReactivity.Pkg07Reactivity11.Cmd
