/-
  Annex D.1, package 10-template-tags-14: the executable (`svelte-model pkg-10-template-tags-14`).

  It runs a component with debug tags: its script (`setup`), the instantiation of the tags that are there from the start (`tags`), and then groups of steps (`ops`), each followed by a flush. It also renders the template on the server (`server`).

  Input: {"dev"?: true, "legacy"?: true, "host": [H...], "realm": {...}, "fns": [F...], "known": [[name, a]...], "setup": [D...], "tags": [T...], "ops": [[O...]...], "server": [N...]}, where
    H, F, S, E are those of `Pkg04State11Command.lean`; `known` are the objects that are printed as their names
    D ::= S | {"derived": [x, y, z]} (`const x = $derived(y === z)`)
    T ::= [[name, x]...]: a debug tag with these arguments, each the value of the variable x
    O ::= {"run": S} | {"mount": T} | {"unmount": i} (the fragment with the debug tag number i, in the order of their instantiation, is destroyed)
    N ::= {"text": s} | {"el": [tag, N...]} | {"if": [x, [N...], [N...]]} | {"each": [x, y, [N...], [N...]]} (`{#each x as y}...{:else}...{/each}`, for an array `x`) | {"debug": T}
  In legacy mode {"state": [x, E]} declares a variable of the component, and {"asg": [x, E]} and {"set": [{"var": x}, key, E]} are an assignment to it and to a property of its value.
  Output: {"log": [[text...]...], "warnings": [...], "server": [text...], "calls": [text...], "html": text}: the calls of `console.log` until the end of the first flush, and in each group with its flush, each printed by `dump`; the runtime warnings; what the server
  logs, the same with "debugger" for each `debugger` statement, and its markup.
-/
import SvelteReactivity.Pkg10TemplateTags14
import SvelteReactivity.Pkg04State11Command

namespace SvelteReactivity.Pkg10TemplateTags14.Cmd

open Lean SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State07 SvelteReactivity.Pkg04State11
open SvelteReactivity.Pkg10TemplateTags14
open SvelteReactivity.Pkg04State05.Cmd (PV)
open SvelteReactivity.Pkg04State07.Cmd (arr natOf exOf h0 σ0)
open SvelteReactivity.Pkg04State11.Cmd (Obj Fn objOf fnOf stmOf ctxOf jsOf dump)

/-- A statement of a script or an event handler: one of runes mode; the declaration of a variable, an assignment, and the assignment of a property of its value in legacy mode. -/
inductive Line where
  | runes (s : Stm PV)
  | decl (x : Nat) (e : Ex PV)
  | asg (x : Nat) (e : Ex PV)
  | mutate (x : Nat) (k : PKey) (e : Ex PV)

section program
variable (C : Ctx PV) (J : Js PV)

/-- The evaluation of a statement: the bindings after it. An assignment in legacy mode is a Set with SafeEquals (sec-safeequals), and so is one to a property of the value of a variable, with the same value. -/
def evalLine (ρ : Bds PV) : Line → M PV (Bds PV)
  | .runes s => evalStm C J (fun _ _ _ => "") [] s ρ
  | .decl x e => M.bind (evalE C.E C.K J ρ e) (fun v => M.bind (M.newSrc (.js v) false) (fun s => M.pure ((x, .ref s) :: ρ)))
  | .asg x e => M.bind (evalE C.E C.K J ρ e) (fun v => match Pkg04State06.find ρ x with
      | some (.ref s) => M.bind (Pkg06Props06.setSafe C.E.O s v) (fun _ => M.pure ρ)
      | _ => M.throw .typeError)
  | .mutate x k e => M.bind (evalE C.E C.K J ρ e) (fun v => match Pkg04State06.find ρ x with
      | some (.ref s) => M.bind (untrack (getVar s)) (fun o => match o with
          | .ho i => M.bind (Pkg04State05.objSet C.E i k v) (fun _ => M.bind (Pkg06Props06.setSafe C.E.O s o) (fun _ => M.pure ρ))
          | _ => M.throw .typeError)
      | _ => M.throw .typeError)

/-- An event handler with one statement. -/
def handler (ρ : Bds PV) (s : Line) : M PV Unit := M.bind (evalLine C J ρ s) (fun _ => M.pure ())

/-- The argument `name` of a debug tag, the variable `x`: a state variable or a derived is read with a Get (sec-get), and a constant is its value. -/
def argOf (ρ : Bds PV) (name : String) (x : Nat) : Arg PV := ⟨name, evalE C.E C.K J ρ (.var x)⟩

end program

/-- A step of the input. -/
inductive Item where
  | op (o : Op PV)
  | declare (s : Line)
  | derive (x y z : Nat)

/-- The argument of a debug tag on the server: the value of the variable. -/
def valueOf (ρ : Bds PV) (x : Nat) : XJ PV := match Pkg04State06.find ρ x with | some (.js v) => v | _ => .undef

instance : Inhabited (Node PV) := ⟨.text ""⟩

/-- A template of the input. -/
partial def nodeOf (ρ : Bds PV) (j : Json) : Node PV :=
  match j with
  | .obj kvs => match kvs.toList with
    | [("text", a)] => .text (a.getStr?.toOption.getD "")
    | [("el", a)] => let l := arr a; .el ((l.getD 0 .null).getStr?.toOption.getD "") ((l.drop 1).map (nodeOf ρ))
    | [("if", a)] => let l := arr a; .cond (fun _ => decide (valueOf ρ (natOf (l.getD 0 .null)) = .prim (.bool true))) ((arr (l.getD 1 .null)).map (nodeOf ρ)) ((arr (l.getD 2 .null)).map (nodeOf ρ))
    | [("each", a)] =>
      let l := arr a
      let items (h : H PV) : List (XJ PV) := match valueOf ρ (natOf (l.getD 0 .null)) with
        | .ho i => match h.objs[i]? with
          | some (.ord true ps n) => (List.range n).map (fun j => (ps.find? (fun q => decide (q.1 = .idx j))).elim .undef (·.2))
          | _ => []
        | _ => []
      .each items (fun v => (arr (l.getD 2 .null)).map (nodeOf ((natOf (l.getD 1 .null), .js v) :: ρ))) ((arr (l.getD 3 .null)).map (nodeOf ρ))
    | [("debug", a)] => .debug ((arr a).map (fun q => ((((arr q).getD 0 .null).getStr?.toOption.getD ""), fun _ => valueOf ρ (natOf ((arr q).getD 1 .null)))))
    | _ => .text ""
  | _ => .text ""

/-- The subcommand (sec-annex-d-core-executable). -/
def run (j : Json) : Except String Json := do
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let flag (k : String) : Bool := (field k).getBool?.toOption.getD false
  let l := (arr (field "host")).map objOf
  let realm (k : String) : Nat := natOf (((field "realm").getObjVal? k).toOption.getD .null)
  let C := ctxOf l (flag "dev") ((arr (field "fns")).map fnOf) (realm "map") (realm "set") (realm "date") (realm "event")
  let J := jsOf l
  let legacy := flag "legacy"
  let md : Mode := if legacy then .legacy else .runes
  let line (server : Bool) (j : Json) : Line := match j with
    | .obj kvs => match kvs.toList with
      | [(op, a)] =>
        let q := arr a
        match op, legacy, server with
        | "state", _, true => .runes (.base (.const (natOf (q.getD 0 .null)) (exOf (q.getD 1 .null))))
        | "state", true, _ => .decl (natOf (q.getD 0 .null)) (exOf (q.getD 1 .null))
        | "asg", true, _ => .asg (natOf (q.getD 0 .null)) (exOf (q.getD 1 .null))
        | "set", true, _ => .mutate (natOf (((q.getD 0 .null).getObjVal? "var").toOption.getD .null)) (StateExt.Cmd.keyOf (q.getD 1 .null)) (exOf (q.getD 2 .null))
        | _, _, _ => .runes (stmOf j)
      | _ => .runes .skip
    | _ => .runes .skip
  -- the script
  let declare (server : Bool) (acc : Bds PV × S PV) (j : Json) : Except String (Bds PV × S PV) := do
    let (ρ, s) := acc
    match (j.getObjVal? "derived").toOption with
    | some a =>
      let n (i : Nat) : Nat := natOf ((arr a).getD i .null)
      let sig (x : Nat) : (Nat → SV PV) → XJ PV := match Pkg04State06.find ρ x with | some (.ref s) => fun c => decode (c s) | some (.js v) => fun _ => v | none => fun _ => .undef
      let f : (Nat → SV PV) → SV PV := fun c => .js (.prim (.bool (xjEq C.E.O (sig (n 1) c) (sig (n 2) c))))
      if server then pure ((n 0, .js (decode (f s.cur))) :: ρ, s) else pure ((n 0, .ref s.h.nsrc) :: ρ, newDerived f s)
    | none =>
      let r := (evalLine C J ρ (line server j) (endRun s.h)).exec (eqOf C.E.O md) s.σ
      match r.1 with
      | .ok ρ' h => pure (ρ', { s with h := endRun h, σ := r.2.2 })
      | .err _ _ => throw "the script throws"
  let (ρ, s) ← (arr (field "setup")).foldlM (declare false) ([], S.init h0 σ0)
  let tag (j : Json) : List (Arg PV) := (arr j).map (fun q => argOf C J ρ (((arr q).getD 0 .null).getStr?.toOption.getD "") (natOf ((arr q).getD 1 .null)))
  let opOf (j : Json) : Op PV := match j with
    | .obj kvs => match kvs.toList with
      | [("mount", a)] => .mount (tag a)
      | [("unmount", a)] => .unmount (natOf a)
      | [("run", a)] => .act (handler C J ρ (line false a))
      | _ => .flush
    | _ => .flush
  let steps (ops : List (Op PV)) (s : S PV) : Except String (S PV) := (ops ++ [Op.flush]).foldlM (fun s o => match step C md 1000 s o with
    | (none, s') => .ok s'
    | (some _, _) => .error "an effect throws") s
  let known : List (String × XJ PV) := (arr (field "known")).filterMap (fun q => match arr q with | [k, a] => some (k.getStr?.toOption.getD "", .ext (natOf a)) | _ => none)
  -- the object itself is the object number 0
  let print (h : H PV) (ps : List (PKey × XJ PV)) : String :=
    let es : StateM (List (XJ PV)) (List String) := ps.mapM (fun q => do pure s!"{Pkg04State11.Cmd.showK q.1}: {← dump l h known 60 q.2}")
    "{" ++ ", ".intercalate (es.run [.prim (.str "the logged object")]).1 ++ "}"
  let strs (l : List String) : Json := .arr (l.map Json.str).toArray
  let groups := ((arr (field "tags")).map (fun t => Op.mount (tag t))) :: (arr (field "ops")).map (fun g => (arr g).map opOf)
  let (s, out) ← groups.foldlM (fun (acc : S PV × List Json) g => do
    let s' ← steps g acc.1
    pure (s', acc.2 ++ [strs ((s'.log.drop acc.1.log.length).map (fun en => print en.mem en.obj))])) (s, [])
  let (ρS, sS) ← (arr (field "setup")).foldlM (declare true) ([], S.init h0 σ0)
  let server := renderL sS.h ((arr (field "server")).map (nodeOf ρS))
  pure (Json.mkObj [("log", .arr out.toArray), ("warnings", strs s.h.warns), ("server", strs ((logged server).map (print sS.h))), ("calls", strs ((calls server).map (fun | .log o => print sS.h o | _ => "debugger"))), ("html", .str (markup server))])

/-- The commands of the package (`svelte-model pkg-10-template-tags-14`) (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "pkg-10-template-tags-14", summary := "run a component with debug tags: the calls of console.log on the client and on the server (Annex D.1, package 10-template-tags-14)", run := run }]

end SvelteReactivity.Pkg10TemplateTags14.Cmd
