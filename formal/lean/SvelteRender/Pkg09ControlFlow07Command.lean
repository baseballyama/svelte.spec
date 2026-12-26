/-
  Annex D.6 (SvelteRender): the subcommand `block-log` of `svelte-model` (sec-annex-d-core-executable): the
  machine of `Pkg09ControlFlow07.lean` on a component and a list of steps.

  Input (JSON), or an array of such objects, answered by an array:
    { "legacy": false,                      -- how an assignment changes a signal (sec-internalset)
      "vars": [<value>, ...],               -- the first values of the state variables: signals 0, 1, ...
      "ders": [<expression>, ...],          -- the deriveds, the next signals; each may read earlier ones
      "body": [<node>, ...],
      "steps": [{ "set": [[<variable>, <value>], ...] } | { "finish": true }, ...] }

  A value is as in the command `each-values`. An expression is ["v", signal], ["lit", value], ["init", depth]
  (the value that the script of the enclosing component evaluated; 0 is the innermost), ["not", e], ["or", e, e],
  ["and", e, e], ["add", e, e], ["gt", e, e] (Numbers), ["get", e, name].

  A node is one of
    { "t": "text", "e": e }, { "t": "attr", "name": s, "e": e },
    { "t": "el", "tag": s, "out": b, "kids": [...] },
    { "t": "comp", "name": s, "init": e, "pre": [[name, e], ...], "kids": [...], "effects": [[name, e], ...] },
    { "t": "if", "tests": [[name, e], ...], "frags": [[...], ...], "els": [...] | null },
    { "t": "key", "legacy": b, "name": s, "e": e, "kids": [...] }.
  The `$effect`s of a component come after its template (sec-instantiatecomponent step 4.c).

  Each step assigns the variables, computes the deriveds, and flushes; or lets the outros finish. Output:
    { "server": [<name>, ...],              -- the tests that server rendering evaluates
      "steps": [{ "html": s,                -- the content after the mount and after each step
                  "log": [<entry>, ...],
                  "els": [id, ...],         -- the elements in document order
                  "wrote": [id, ...] }, ...] } -- the elements with a text or attribute that was updated
  An entry is the name of a test or key (preceded by "?" if the implementation may reuse its earlier
  evaluation), or "init C v", "run name v x", "off name v": a component is instantiated, an effect runs with
  the value `x`, its teardown runs; `v` is the value that the script of its component evaluated.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow07Reqs
import SvelteRender.Pkg09ControlFlow05Command

namespace SvelteRender.Pkg09ControlFlow07.Cmd

open Lean
open SvelteRender.Pkg09ControlFlow05 (JV toBool sameValueZero toS)
open SvelteRender.Pkg09ControlFlow05.Cmd (valueOf)

/-- An expression of the input (sec-annex-d-render-executable). -/
inductive E where
  | v (i : Nat)
  | lit (v : JV)
  | init (d : Nat)
  | not (a : E)
  | or (a b : E)
  | and (a b : E)
  | add (a b : E)
  | gt (a b : E)
  | get (a : E) (p : String)

/-- The sum of two finite Numbers (sec-annex-d-render-tiny). -/
def addV : JV → JV → JV
  | .num (.fin a), .num (.fin b) => .num (.fin (a + b))
  | _, _ => .num .nan

/-- The comparison of two finite Numbers (sec-annex-d-render-tiny). -/
def gtV : JV → JV → Bool
  | .num (.fin a), .num (.fin b) => b < a
  | _, _ => false

/-- The evaluation of an expression, followed by `k`; `env` are the values of ["init", d]. The operators `||`
    and `&&` read their second operand only when it is needed. -/
def E.ex (env : List JV) : E → (JV → Ex) → Ex
  | .v i, k => .read i k
  | .lit w, k => k w
  | .init d, k => k (env[d]?.getD .undef)
  | .not a, k => a.ex env fun x => k (.bool !(toBool x))
  | .or a b, k => a.ex env fun x => if toBool x then k x else b.ex env k
  | .and a b, k => a.ex env fun x => if toBool x then b.ex env k else k x
  | .add a b, k => a.ex env fun x => b.ex env fun y => k (addV x y)
  | .gt a b, k => a.ex env fun x => b.ex env fun y => k (.bool (gtV x y))
  | .get a p, k => a.ex env fun x => k (SvelteRender.Pkg09ControlFlow05.prop x (SvelteRender.Pkg09ControlFlow05.toKey p))

/-- An expression as a program of reads. -/
def E.run (env : List JV) (e : E) : Ex := e.ex env .ret

def exprOf : Nat → Json → Except String E
  | 0, _ => throw "expression nesting"
  | n + 1, j => do
    let a ← j.getArr?
    let at' (i : Nat) : Except String Json := match a[i]? with
      | some x => pure x
      | none => throw "expression: missing part"
    let sub (i : Nat) : Except String E := do exprOf n (← at' i)
    match (← (← at' 0).getStr?) with
    | "v" => return .v (← (← at' 1).getNat?)
    | "lit" => return .lit (← valueOf 16 (← at' 1))
    | "init" => return .init (← (← at' 1).getNat?)
    | "not" => return .not (← sub 1)
    | "or" => return .or (← sub 1) (← sub 2)
    | "and" => return .and (← sub 1) (← sub 2)
    | "add" => return .add (← sub 1) (← sub 2)
    | "gt" => return .gt (← sub 1) (← sub 2)
    | "get" => return .get (← sub 1) (← (← at' 2).getStr?)
    | k => throw s!"unknown expression {k}"

/-- The fragments one after the other. -/
def seqs (ts : List Tpl) : Tpl := ts.foldr .seq .nil

/-- A name with the value of the script of its component. -/
def named (nm : String) (env : List JV) : String := match env with
  | [] => nm
  | v :: _ => s!"{nm} {toS v}"

/-- A list of pairs of a name and an expression. -/
def pairsOf (j : Json) : Except String (List (String × E)) := do
  (← j.getArr?).toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [a, b] => return (← a.getStr?, ← exprOf 64 b)
    | _ => throw "pair"

/-- The template of a node, given the values of the scripts around it. -/
def nodeOf : Nat → Json → Except String (List JV → Tpl)
  | 0, _ => throw "template nesting"
  | n + 1, j => do
    let field (s : String) := j.getObjVal? s
    let kids (j : Json) : Except String (List JV → Tpl) := do
      let ks ← (← j.getArr?).toList.mapM (nodeOf n)
      return fun env => seqs (ks.map (· env))
    let expr : Except String E := do exprOf 64 (← field "e")
    match (← (← field "t").getStr?) with
    | "text" => do let e ← expr; return fun env => .dom none (e.run env)
    | "attr" => do let e ← expr; let nm ← (← field "name").getStr?; return fun env => .dom (some nm) (e.run env)
    | "el" => do
      let k ← kids (← field "kids")
      let tag ← (← field "tag").getStr?
      let out ← (← field "out").getBool?
      return fun env => .elem tag out (k env)
    | "comp" => do
      let k ← kids (← field "kids")
      let nm ← (← field "name").getStr?
      let i ← exprOf 64 (← field "init")
      let pre ← pairsOf (← field "pre")
      let eff ← pairsOf (← field "effects")
      return fun env => .comp nm (i.run env) fun v =>
        let env := v :: env
        seqs (pre.map (fun p => .eff true (named p.1 env) (p.2.run env)) ++ [k env] ++
          eff.map (fun p => .eff false (named p.1 env) (p.2.run env)))
    | "if" => do
      let ts ← pairsOf (← field "tests")
      let fs ← (← (← field "frags").getArr?).toList.mapM kids
      let els ← match (← field "els") with
        | .null => pure none
        | j => do pure (some (← kids j))
      return fun env => Tpl.ifb (ts.map fun p => ⟨p.1, p.2.run env⟩) (fun i => (fs[i]?.getD fun _ => .nil) env) (els.map (· env))
    | "key" => do
      let e ← expr
      let nm ← (← field "name").getStr?
      let k ← kids (← field "kids")
      let legacy ← (← field "legacy").getBool?
      return fun env => .keyb legacy ⟨nm, e.run env⟩ (k env)
    | k => throw s!"unknown node {k}"

/-! ## The output -/

/-- The text of a value in the DOM: nothing for undefined and null (text.expression.stringify). -/
def textOf : JV → String
  | .undef => ""
  | .null => ""
  | v => toS v

mutual
/-- The attributes of the enclosing element and the content that a fragment gives. -/
def html : Inst → String × String
  | .nil => ("", "")
  | .seq a b => ((html a).1 ++ (html b).1, (html a).2 ++ (html b).2)
  | .dom _ none _ m => ("", textOf m.val)
  | .dom _ (some a) _ m => (s!" {a}=\"{textOf m.val}\"", "")
  | .elem _ t _ k => ("", s!"<{t}{(html k).1}>{(html k).2}</{t}>")
  | .eff .. => ("", "")
  | .comp _ _ _ b => html b
  | .block _ _ _ _ _ s => ("", htmlS s)
def htmlS : Slot → String
  | .nil => ""
  | .cons _ _ _ c r => (html c).2 ++ htmlS r
end

mutual
/-- The elements in document order, and for each text or attribute its element. -/
def owners (o : Nat) : Inst → List (Nat ⊕ (Nat × Nat))
  | .nil => []
  | .seq a b => owners o a ++ owners o b
  | .dom id _ _ _ => [.inr (id, o)]
  | .elem id _ _ k => .inl id :: owners id k
  | .eff .. => []
  | .comp _ _ _ b => owners o b
  | .block _ _ _ _ _ s => ownersS o s
def ownersS (o : Nat) : Slot → List (Nat ⊕ (Nat × Nat))
  | .nil => []
  | .cons _ _ _ c r => owners o c ++ ownersS o r
end

/-- The branches that are outroing. -/
def outs (i : Inst) : List Nat := (blks true i).flatMap fun R => (R.slot.list.filter (·.out)).map (·.b)

/-- The name of the test `i` of the source of a block. -/
def testName (s : Src) (i : Nat) : String := (s.tests[i]?.map (·.name)).getD "?"

/-- The entries of a log, of the state `W'` after the operation; `h` is the history before it, `σ` the signals during
    it. Tests without a name are left out. -/
def entries (h : List Ev) (σ : Store) (W' : World) (l : List Ev) : List String :=
  l.filterMap fun
    | .eval b i _ => match (blks true W'.i).find? (·.id == b) with
      | some R =>
        let nm := testName R.s i
        if nm == "" then none
        else match R.s with
          | .key _ _ => some nm
          | .ifs _ => some (if must σ (lastEval h b i) then nm else "?" ++ nm)
      | none => some s!"unknown block {b}"
    | .run _ nm m => some s!"run {nm} {toS m.val}"
    | .tear _ nm => some s!"off {nm}"
    | .init _ nm v => some s!"init {nm} {toS v}"
    | _ => none

/-- What is observed after an operation with the log `l`. -/
def observe (h : List Ev) (σ : Store) (W' : World) (l : List Ev) : Json :=
  let os := owners 0 W'.i
  let wrote := l.filterMap fun
    | .write id _ => os.findSome? fun
      | .inr (d, o) => if d == id then some o else none
      | _ => none
    | _ => none
  Json.mkObj [("html", (html W'.i).2), ("log", toJson (entries h σ W' l)),
    ("els", toJson (os.filterMap fun | .inl i => some i | _ => none)), ("wrote", toJson wrote.eraseDups)]

/-- The sources of the blocks that server rendering reaches, with their numbers. -/
def serverSrcs (σ : Store) : Tpl → Nat → List (Nat × Src)
  | .nil, _ => []
  | .seq a b, n => serverSrcs σ a n ++ serverSrcs σ b (server σ a n).1
  | .dom _ _, _ => []
  | .elem _ _ k, n => serverSrcs σ k n
  | .eff _ _ _, _ => []
  | .comp _ i body, n => serverSrcs σ (body (i.run σ).val) n
  | .block (.key l t) _ frag, n => (n, .key l t) :: serverSrcs σ (frag 0) (n + 1)
  | .block (.ifs ts) has frag, n =>
    let sel := (serverTests σ 0 ts).1.getD ts.length
    (n, .ifs ts) :: if has sel then serverSrcs σ (frag sel) (n + 1) else []

/-- The entries of the log of server rendering. -/
def serverEntries (σ : Store) (t : Tpl) : List String :=
  (server σ t 0).2.filterMap fun
    | .eval b i _ => match (serverSrcs σ t 0).lookup b with
      | some s => if testName s i == "" then none else some (testName s i)
      | none => some s!"unknown block {b}"
    | .init _ nm v => some s!"init {nm} {toS v}"
    | _ => none

/-- The run of `block-log` for one component (sec-annex-d-core-executable). Every test that is reached is evaluated
    again (`pol`): the entries say for which of them an implementation has the choice. -/
def run1 (j : Json) : Except String Json := do
  let legacy ← (← j.getObjVal? "legacy").getBool?
  let vars ← (← (← j.getObjVal? "vars").getArr?).toList.mapM (valueOf 16)
  let ders ← (← (← j.getObjVal? "ders").getArr?).toList.mapM (exprOf 64)
  let body ← (← (← j.getObjVal? "body").getArr?).toList.mapM (nodeOf 64)
  let t := seqs (body.map (· []))
  let derive : List Op := ders.zipIdx.map fun (e, i) => .derive legacy (vars.length + i) (e.run [])
  let σ0 : Store := { val := fun s => vars[s]?.getD .undef, ver := fun _ => 0 }
  let σ := (derive.foldl World.step ⟨.nil, σ0, 0, []⟩).σ
  let W := boot t σ
  let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM fun s => do
    match s.getObjVal? "set" with
    | .ok l => do
      let sets ← (← l.getArr?).toList.mapM fun p => do
        match (← p.getArr?).toList with
        | [i, v] => return Op.set legacy (← i.getNat?) (← valueOf 16 v)
        | _ => throw "set"
      return some sets
    | .error _ => return none
  let (_, outs) := steps.foldl (init := (W, [observe [] σ W W.hist])) fun (W, acc) s => match s with
    | some sets =>
      let W1 := (sets ++ derive).foldl World.step W
      let pol := fun _ _ => false
      let W2 := W1.step (.flush pol)
      (W2, observe W1.hist W1.σ W2 (W1.flushLog pol) :: acc)
    | none =>
      let W2 := (outs W.i).foldl (fun W b => W.step (.finish b)) W
      (W2, observe W.hist W.σ W2 (W2.hist.drop W.hist.length) :: acc)
  return Json.mkObj [("server", toJson (serverEntries σ t)), ("steps", Json.arr outs.reverse.toArray)]

/-- One input object, or an array of them, answered by an array (sec-annex-d-render-executable). -/
def run (j : Json) : Except String Json :=
  match j with
  | .arr items => do
    let outs ← items.mapM run1
    pure (Json.arr outs)
  | _ => run1 j

/-- The subcommand `block-log` (sec-annex-d-core-executable). -/
def blockLogCommand : SvelteCore.Command :=
  { name := "block-log"
    summary := "if and key blocks: which tests, texts and effects a flush evaluates and runs, and in which order"
    run := run }

end SvelteRender.Pkg09ControlFlow07.Cmd
