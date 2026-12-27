/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-14): the subcommands `legacy-component-api`,
  `legacy-run` and `legacy-run-reads` of `svelte-model` (sec-annex-d-core-executable). They run the definitions on which the
  theorems are stated: `createClassComponent`, `asClassComponent`, `newComponent`, `mountComponent`,
  `Inst.step`, `Inst.get`, `Inst.view`; and `Prog.mount`, `Prog.write`, `Prog.flush`, `Prog.server`.

  A source is written `"a"` (a prop), `"$x"` (a state variable) or `"@k"` (a context); a value is a string, an
  integer or null (undefined); an assignment is `[target, expression]` with an expression `{"val": v}`,
  `{"src": s}` or `{"succ": s}`.

  Input of `legacy-component-api`: a list of { "comp", "api4", "accessors", "docs", "ops" }. A container of
  `docs` is a list of [tag, text], or null for the markup that the server renders for the component. An
  operation is { "create": { "via", "options" } }, "flush", { "assign": [k, v] },
  { "set": { "own", "proto" } }, "destroy", { "get": k } or { "has": k }.
  Output: for each operation { "threw" } or { "got", "log", "downs", "view" }: `log` has the functions of
  the component that ran, each with its label, the values that it read, and the texts of the instance at that
  time; `view` has for each container the nodes as [identity, tag, text].

  Input of `legacy-run-reads`: a list of { "vars", "script", "shows", "events" }, where a function of the script is
  { "kind", "label", "cond", "yes", "no", "writes" }: it reads `cond`, and then `yes`, or `no` if `cond` is 0.
  Output: { "client" } as for `legacy-run`.

  Input of `legacy-run`: a list of { "vars", "script", "shows", "events" }; an event is a list of assignments,
  followed by a flush. Output: { "client": the calls of `mount` with a flush, and of each event, each with the
  text of the template at that time, and the text after it; "server": the calls and the text }.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy14Reqs
import SvelteLegacy.Pkg91AnnexBLegacy14Run
import SvelteLegacy.Pkg91AnnexBLegacy14Reads

namespace SvelteLegacy.Pkg91AnnexBLegacy14

open Lean (Json FromJson ToJson toJson fromJson?)

/-- The primitive values of the programs. -/
inductive Val where
  | undef
  | str (s : String)
  | num (n : Int)
deriving DecidableEq, Repr

instance : Inhabited Val := ⟨.undef⟩

instance : ToJson Val := ⟨fun | .undef => .null | .str s => .str s | .num n => toJson n⟩

instance : FromJson Val := ⟨fun
  | .null => .ok .undef
  | .str s => .ok (.str s)
  | j => do pure (.num (← j.getInt?))⟩

/-- `v + 1` for an integer. -/
def Val.succ : Val → Val
  | .num n => .num (n + 1)
  | v => v

instance : FromJson Src := ⟨fun j => do
  let s ← j.getStr?
  pure (if s.startsWith "$" then .var (s.drop 1).toString
    else if s.startsWith "@" then .ctx (s.drop 1).toString else .prop s)⟩

/-- An expression on the right of an assignment. -/
inductive Expr (S : Type) where
  | val (v : Val)
  | src (s : S)
  | succ (s : S)

instance {S : Type} [FromJson S] : FromJson (Expr S) := ⟨fun j => do
  match j.getObjVal? "val", j.getObjVal? "src", j.getObjVal? "succ" with
  | .ok v, _, _ => pure (.val (← fromJson? v))
  | _, .ok s, _ => pure (.src (← fromJson? s))
  | _, _, .ok s => pure (.succ (← fromJson? s))
  | _, _, _ => .error "expression"⟩

def Expr.eval {S : Type} (env : S → Val) : Expr S → Val
  | .val v => v
  | .src s => env s
  | .succ s => (env s).succ

structure EntIn where
  label : String
  reads : List Src
  writes : List (Src × Expr Src) := []
  down : Bool := false
deriving FromJson

/-- The target of an assignment. -/
def asgOf : Src → Asg
  | .prop k | .base k | .ctx k => .prop k
  | .var x => .var x

def EntIn.ent (e : EntIn) : Ent Val :=
  { label := e.label, reads := e.reads, down := e.down,
    writes := fun env => e.writes.map fun w => (asgOf w.1, w.2.eval env) }

structure NodeIn where
  tag : String
  parts : List Src
deriving FromJson

structure CompIn where
  runes : Bool
  props : List String
  through : List String
  exports : List (String × Val)
  vars : List (String × Val)
  pres : List EntIn
  nodes : List NodeIn
  intros : List String
  users : List EntIn
deriving FromJson

def CompIn.comp (c : CompIn) : Comp Val :=
  { runes := c.runes, props := c.props, through := c.through, exports := c.exports, vars := c.vars,
    pres := c.pres.map EntIn.ent, nodes := c.nodes.map fun n => ⟨n.tag, n.parts⟩, intros := c.intros,
    users := c.users.map EntIn.ent }

@[instance_reducible] def ovalJson (c : Comp Val) : FromJson (OVal Val) := ⟨fun j => do
  match j with
  | .str "component" => pure (.comp c)
  | .bool b => pure (.bool b)
  | _ => match j.getObjVal? "container", j.getObjVal? "node", j.getObjVal? "obj" with
    | .ok t, _, _ => pure (.container (← fromJson? t))
    | _, .ok n, _ => pure (.node (← fromJson? n))
    | _, _, .ok o => pure (.obj (← fromJson? o))
    | _, _, _ => .error "option"⟩

inductive OpIn where
  | create (via : String) (options : List (String × Json))
  | flush
  | assign (k : String) (v : Val)
  | set (own : List (String × Val)) (proto : List (List (String × Val)))
  | destroy
  | get (k : String)
  | has (k : String)
deriving FromJson

structure ApiIn where
  comp : CompIn
  api4 : Bool
  accessors : Bool
  docs : List (Option (List (String × Val)))
  /-- The props of the server rendering, for its texts (a component without `pres`). -/
  serverProps : List (String × Val)
  ops : List OpIn
deriving FromJson

/-- The page of the input; identities are given in order. -/
def pageOf (c : Comp Val) (server : List (String × Val)) (docs : List (Option (List (String × Val)))) : Page Val :=
  let step := fun (p : List (List (Node Val)) × Nat) (d : Option (List (String × Val))) =>
    match d with
    | some l => (p.1 ++ [l.zipIdx.map fun x => .other (p.2 + x.2) x.1.1 [x.1.2] false], p.2 + l.length)
    | none => (p.1 ++ [c.nodes.zipIdx.map fun x => .other (p.2 + x.2) x.1.tag
        (x.1.parts.map (val (env0 c ⟨0, none, server, [], false, false, true, true⟩))) true], p.2 + c.nodes.length)
  let r := docs.foldl step ([], 0)
  { docs := fun t => (r.1[t]?).getD [], fresh := r.2 }

/-- The runs of the functions of the component from position `from_` of the trace, with the texts that the
    instance shows at that time. -/
def Inst.log (i : Inst Val) (from_ : Nat) : List Json :=
  let ents := i.comp.ents i.intro
  let r := (runs i.st).foldl (fun (acc : List (List Val) × List Json) p =>
    if p.1 = i.comp.tpl then (texts i.comp p.2, acc.2 ++ [Json.null])
    else (acc.1, acc.2 ++ [Json.arr #[toJson (((ents[p.1]?).map (·.2.label)).getD ""),
      toJson (p.2.map (·.getD default)), toJson acc.1]])) ([], [])
  (r.2.drop from_).filter fun j => match j with | .null => false | _ => true

/-- The call of a constructor or of `mount` or `hydrate`. -/
def callOf (c : Comp Val) (pg : Page Val) (via : String) (o : OObj Val) : Except String (Inst Val) :=
  match via with
  | "new" => newComponent c pg o
  | "createClassComponent" => createClassComponent pg o
  | "asClassComponent" => asClassComponent c pg o
  | "mount" => mountComponent false c pg o
  | "hydrate" => mountComponent true c pg o
  | _ => .error "via"

def ApiIn.run (x : ApiIn) : Except String Json := do
  let c := x.comp.comp.compile x.api4 x.accessors
  let n := x.docs.length
  let out := fun (i : Inst Val) (from_ downs : Nat) (got : Json) => Json.mkObj
    [("got", got), ("log", toJson (i.log from_)), ("downs", toJson (i.downs.drop downs)),
     ("view", toJson ((List.range n).map fun t =>
       (i.page.docs t).map fun nd => (nd.id, (i.look nd).1, (i.look nd).2)))]
  let step := fun (acc : (Page Val × Option (Inst Val)) × List Json) (op : OpIn) => do
    let ((pg, cur), js) := acc
    match op, cur with
    | .create via options, _ =>
      let o ← options.mapM fun (k, j) => do
        let v ← @fromJson? _ (ovalJson c) j
        pure (k, v)
      match callOf c pg via o with
      | .ok i => pure ((i.page, some i), js ++ [out i 0 0 .null])
      | .error e => pure ((pg, none), js ++ [Json.mkObj [("threw", e)]])
    | _, none => .error "no instance"
    | .get k, some i => pure ((pg, cur), js ++ [out i i.st.trace.length i.downs.length (toJson (i.get k))])
    | .has k, some i => pure ((pg, cur), js ++ [out i i.st.trace.length i.downs.length (toJson (i.has k))])
    | op, some i =>
      let i' := i.step (match op with
        | .assign k v => .assign k v
        | .set own proto => .set ⟨own, proto⟩
        | .destroy => .destroy
        | _ => .flush)
      if i'.alive && LegacyFull.pending (i'.comp.effs i'.intro) i'.st && (match op with | .flush => true | _ => false) then
        .error "the flush does not complete"
      pure ((i'.page, some i'), js ++ [out i' i.st.trace.length i.downs.length .null])
  let r ← x.ops.foldlM step ((pageOf c x.serverProps x.docs, none), [])
  pure (toJson r.2)

/-- The subcommand `legacy-component-api`. -/
def legacyComponentApi : SvelteCore.Command :=
  { name := "legacy-component-api",
    summary := "new, createClassComponent, asClassComponent, mount and the operations on the object that they return (sec-legacy-component-api)",
    run := fun j => do
      let is ← (fromJson? j : Except String (List ApiIn))
      pure (toJson (← is.mapM ApiIn.run)) }

/-! ## run -/

namespace Run

structure FnIn where
  label : String
  reads : List String
  writes : List (String × Expr String) := []
deriving FromJson

def FnIn.fn (f : FnIn) : Fn Val :=
  { label := f.label, reads := f.reads, writes := fun env => f.writes.map fun w => (w.1, w.2.eval env) }

inductive StmtIn where
  | assign (x : String) (e : Expr String)
  | run (f : FnIn)
  | pre (f : FnIn)
  | effect (f : FnIn)
deriving FromJson

def StmtIn.stmt : StmtIn → Stmt Val
  | .assign x e => .assign x fun env => e.eval env
  | .run f => .run f.fn
  | .pre f => .pre f.fn
  | .effect f => .effect f.fn

structure RunIn where
  vars : List (String × Val)
  script : List StmtIn
  shows : List String
  events : List (List (String × Val))
deriving FromJson

/-- The calls from position `from_` of the trace, with the text of the template at that time. -/
def calls (p : Prog Val) (st : St Val) (from_ : Nat) : List Json :=
  let r := (st.1.trace.zip st.1.seen).foldl (fun (acc : Json × List Json) q =>
    if q.1 = p.tpl then (toJson (q.2.map (·.getD default)), acc.2 ++ [Json.null])
    else match p.entries[q.1]? with
      | some (some (.assign ..)) => (acc.1, acc.2 ++ [Json.null])
      | some (some s) => (acc.1, acc.2 ++ [Json.arr #[toJson s.fn.label,
          toJson (q.2.map (·.getD default)), acc.1]])
      | _ => (acc.1, acc.2 ++ [Json.null])) (Json.null, [])
  (r.2.drop from_).filter fun j => match j with | .null => false | _ => true

def shown (p : Prog Val) (st : St Val) : List Val :=
  ((lastSeen p.tpl st.1).getD []).map (·.getD default)

def RunIn.run (x : RunIn) : Except String Json := do
  let p : Prog Val := { vars := x.vars, script := x.script.map StmtIn.stmt, shows := x.shows }
  let step := fun (acc : St Val × List Json) (ws : List (String × Val)) =>
    let st := p.flush (p.write ws acc.1)
    (st, acc.2 ++ [Json.mkObj [("calls", toJson (calls p st acc.1.1.trace.length)), ("shown", toJson (shown p st))]])
  let m := p.mount
  let st0 := p.flush m
  let r := x.events.foldl step (st0, [Json.mkObj [("calls", toJson (calls p st0 0)), ("shown", toJson (shown p st0))]])
  if LegacyFull.pending p.effs r.1.1 then .error "the flush does not complete"
  let s := p.server
  pure (Json.mkObj [("client", toJson r.2), ("warnings", toJson r.1.2.length),
    ("server", Json.mkObj [("calls", toJson s.calls), ("shown", toJson (p.shows.map s.env))])])

/-- The subcommand `legacy-run`. -/
def legacyRun : SvelteCore.Command :=
  { name := "legacy-run",
    summary := "run of svelte/legacy on the client and on the server (sec-legacy-run)",
    run := fun j => do
      let is ← (fromJson? j : Except String (List RunIn))
      pure (toJson (← is.mapM RunIn.run)) }

end Run

/-! ## run with functions that do not always read the same -/

namespace Reads

/-- A function that reads `cond` and then `yes` or `no`, when `cond` is not 0 or is 0, and assigns values. -/
structure FnIn where
  kind : String
  label : String
  cond : String
  yes : List String
  no : List String
  writes : List (String × Expr String) := []
deriving FromJson

def FnIn.ent (f : FnIn) : Ent Val :=
  { label := f.label, user := f.kind == "effect", isRun := f.kind == "run",
    reads := fun env => f.cond :: if env f.cond = .num 0 then f.no else f.yes,
    writes := fun env => f.writes.map fun w => (w.1, w.2.eval env) }

structure ReadsIn where
  vars : List (String × Val)
  script : List FnIn
  shows : List String
  events : List (List (String × Val))
deriving FromJson

/-- The calls from position `from_` of the trace, with the text of the template at that time, and the text at the
    end. -/
def calls (p : Prog Val) (st : St Val) (from_ : Nat) : Json × List Json :=
  let r := st.trace.foldl (fun (acc : Json × List Json) q =>
    if q.1 = p.tpl then (toJson q.2, acc.2 ++ [Json.null])
    else (acc.1, acc.2 ++ [Json.arr #[toJson (((p.entries[q.1]?).map (·.label)).getD ""), toJson q.2, acc.1]]))
    (Json.null, [])
  (r.1, (r.2.drop from_).filter fun j => match j with | .null => false | _ => true)

def ReadsIn.run (x : ReadsIn) : Except String Json := do
  let p : Prog Val := { vars := x.vars, script := x.script.map FnIn.ent, shows := x.shows }
  let out := fun (st : St Val) (from_ : Nat) =>
    let r := calls p st from_
    Json.mkObj [("calls", toJson r.2), ("shown", r.1)]
  let st0 := p.flush p.mount
  let r := x.events.foldl (fun (acc : St Val × List Json) ws =>
    let st := p.flush (p.write ws acc.1)
    (st, acc.2 ++ [out st acc.1.trace.length])) (st0, [out st0 0])
  if pending p.entries r.1 then .error "the flush does not complete"
  pure (Json.mkObj [("client", toJson r.2)])

/-- The subcommand `legacy-run-reads`. -/
def legacyRunReads : SvelteCore.Command :=
  { name := "legacy-run-reads",
    summary := "run of svelte/legacy with functions that do not read the same variables in every run (sec-legacy-run)",
    run := fun j => do
      let is ← (fromJson? j : Except String (List ReadsIn))
      pure (toJson (← is.mapM ReadsIn.run)) }

end Reads
end SvelteLegacy.Pkg91AnnexBLegacy14
