/-
  Annex D.9 (SvelteAsync), work package 08-async-08: the command `pkg-08-async-08` of `svelte-model`.

  A program has the fields `srv`, `sources` (initial values), `comps` (`{script, items, exports}`, the first one is the
  root) and `inputs`. A statement of a script or function is one of
  `["say", e]`, `["fail", e]`, `["let", x, e]`, `["get", x, key]`, `["set", key, e]`, `["await", x, p]`,
  `["der", x, p, source or null]`, `["call", statements]`, `["awaitCall", x, statements]`, `["ret", x]`; an expression is a
  number, `["v", x]` or `["add", e, e]`. An input is `{"mount": true}`, `{"settle": [p, argument or null, value]}`,
  `{"reject": [...]}`, `{"handler": [component, statements]}`, `{"module": [number, statements]}`, `{"write": [source, value]}`
  or `{"destroy": component}`. After each input the command runs `drain`, and writes what was logged, the texts of the
  document, the exports and whether the machine is at rest.
-/
import SvelteAsync.Pkg08Async08
import SvelteCore

namespace SvelteAsync.Pkg08Async08

open Lean (Json)

/-- An expression of a statement. -/
inductive Ex where
  | lit (n : Int)
  | var (x : Nat)
  | add (a b : Ex)

/-- The code that evaluates an expression, reading its variables, and goes on with its value. -/
def Ex.code (env : Nat → Ref Int) : Ex → (Int → Code Int) → Code Int
  | .lit n, k => k n
  | .var x, k => .read (env x) k
  | .add a b, k => a.code env (fun x => b.code env (fun y => k (x + y)))

/-- The statements of a script or function. -/
inductive Src where
  | done
  | ret (x : Nat)
  | say (e : Ex) (k : Src)
  | fail (e : Ex)
  | letv (x : Nat) (e : Ex) (k : Src)
  | get (x key : Nat) (k : Src)
  | set (key : Nat) (e : Ex) (k : Src)
  | await (x p : Nat) (k : Src)
  | der (x p : Nat) (dep : Option Nat) (k : Src)
  | call (f k : Src)
  | awaitCall (x : Nat) (f k : Src)

def bindVar (env : Nat → Ref Int) (x : Nat) (r : Ref Int) : Nat → Ref Int := fun y => if y = x then r else env y

/-- The code of the statements: the variables are those of the closure; at the top level of a script or module they are also
  variables of the component or module. -/
def Src.code : Bool → (Nat → Ref Int) → Src → Code Int
  | _, _, .done => .ret (.val 0)
  | _, env, .ret x => .ret (env x)
  | top, env, .say e k => e.code env (fun v => .say v (k.code top env))
  | _, env, .fail e => e.code env .fail
  | top, env, .letv x e k => e.code env (fun v => decl top x (.val v) (k.code top (bindVar env x (.val v))))
  | top, env, .get x key k => .getCtx key (fun r =>
      let v := r.getD (-1)
      decl top x (.val v) (k.code top (bindVar env x (.val v))))
  | top, env, .set key e k => e.code env (fun v => .setCtx key v (k.code top env))
  | top, env, .await x p k => .await p (fun v => decl top x (.val v) (k.code top (bindVar env x (.val v))))
  | top, env, .der x p dep k => .der p dep (fun r => decl top x r (k.code top (bindVar env x r)))
  | top, env, .call f k => .call (f.code false env) (k.code top env)
  | top, env, .awaitCall x f k => .awaitCall (f.code false env) (fun r => decl top x r (k.code top (bindVar env x r)))
where
  decl (top : Bool) (x : Nat) (r : Ref Int) (k : Code Int) : Code Int := if top then .expose x r k else k

def Ex.ofJson : Nat → Json → Except String Ex
  | 0, _ => .error "expression too deep"
  | n + 1, .arr #[.str "add", a, b] => do return .add (← Ex.ofJson n a) (← Ex.ofJson n b)
  | _, .arr #[.str "v", x] => do return .var (← x.getNat?)
  | _, j => do return .lit (← j.getInt?)

def ex (j : Json) : Except String Ex := Ex.ofJson 32 j

def Src.ofJson : Nat → List Json → Except String Src
  | 0, _ => .error "code too long"
  | _, [] => return .done
  | n + 1, j :: js => do
    match j with
    | .arr #[.str "ret", x] => return .ret (← x.getNat?)
    | .arr #[.str "fail", e] => return .fail (← ex e)
    | .arr #[.str "say", e] => return .say (← ex e) (← Src.ofJson n js)
    | .arr #[.str "let", x, e] => return .letv (← x.getNat?) (← ex e) (← Src.ofJson n js)
    | .arr #[.str "get", x, k] => return .get (← x.getNat?) (← k.getNat?) (← Src.ofJson n js)
    | .arr #[.str "set", k, e] => return .set (← k.getNat?) (← ex e) (← Src.ofJson n js)
    | .arr #[.str "await", x, p] => return .await (← x.getNat?) (← p.getNat?) (← Src.ofJson n js)
    | .arr #[.str "der", x, p, d] =>
      let dep ← match d with | .null => pure none | d => some <$> d.getNat?
      return .der (← x.getNat?) (← p.getNat?) dep (← Src.ofJson n js)
    | .arr #[.str "call", .arr f] => return .call (← Src.ofJson n f.toList) (← Src.ofJson n js)
    | .arr #[.str "awaitCall", x, .arr f] => return .awaitCall (← x.getNat?) (← Src.ofJson n f.toList) (← Src.ofJson n js)
    | j => throw s!"invalid statement {j.compress}"

def codeOf (top : Bool) (j : Json) : Except String (Code Int) := do
  return (← Src.ofJson 200 (← j.getArr?).toList).code top (fun _ => .val 0)

def natJ (n : Nat) : Json := .num (Lean.JsonNumber.fromNat n)
def intJ (n : Int) : Json := .num (Lean.JsonNumber.fromInt n)

def itemOf : Json → Except String Item
  | .arr #[.str "text", x] => return .text (← x.getNat?)
  | .arr #[.str "child", c, .arr l] => return .child (← c.getNat?) (← l.toList.mapM (·.getNat?))
  | j => throw s!"invalid node {j.compress}"

def reqOf (p a : Json) : Except String (Req Int) := do
  return (← p.getNat?, ← match a with | .null => pure none | a => some <$> a.getInt?)

def evOf (j : Json) : Except String (Ev Int) := do
  match j.getObjVal? "settle", j.getObjVal? "reject", j.getObjVal? "handler", j.getObjVal? "module" with
  | .ok (.arr #[p, a, v]), _, _, _ => return .settle (← reqOf p a) (.ok (← v.getInt?))
  | _, .ok (.arr #[p, a, v]), _, _ => return .settle (← reqOf p a) (.error (← v.getInt?))
  | _, _, .ok (.arr #[c, f]), _ => return .handler (← c.getNat?) (← codeOf false f)
  | _, _, _, .ok (.arr #[c, f]) => return .module (← c.getNat?) (← codeOf true f)
  | _, _, _, _ =>
    match j.getObjVal? "write", j.getObjVal? "destroy", j.getObjVal? "mount" with
    | .ok (.arr #[i, v]), _, _ => return .write (← i.getNat?) (← v.getInt?)
    | _, .ok c, _ => return .destroy (← c.getNat?)
    | _, _, .ok _ => return .mount
    | _, _, _ => throw s!"invalid input {j.compress}"

def erJ : Er Int → Json
  | .user v => intJ v
  | .orphan => .str "async_derived_orphan"
  | .setCtx => .str "set_context_after_init"
  | .outside => .str "lifecycle_outside_component"

def loadJ (q : Req Int) : Json := .arr #[.str "load", natJ q.1, match q.2 with | none => .null | some v => intJ v]

/-- What user code can observe of an entry of the log. -/
def entJ : Ent Int → Option Json
  | .act _ (.say v) => some (.arr #[.str "say", intJ v])
  | .act _ (.getCtx k r) => some (.arr #[.str "ctx", natJ k, match r with | none => .null | some v => intJ v])
  | .act _ (.start q) => some (loadJ q)
  | .act _ (.derNew _ q) => some (loadJ q)
  | .rerun _ q => some (loadJ q)
  | .report _ e => some (.arr #[.str "error", erJ e])
  | .reject _ e => some (.arr #[.str "reject", erJ e])
  | _ => none

def runProg (j : Json) : Except String Json := do
  let srv := match j.getObjVal? "srv" with | .ok (.bool b) => b | _ => false
  let init0 ← (← (j.getObjValD "sources").getArr?).mapM (·.getInt?)
  let cs ← (← (j.getObjValD "comps").getArr?).mapM (fun c => do
    let s ← codeOf true (c.getObjValD "script")
    let is ← (← (c.getObjValD "items").getArr?).toList.mapM itemOf
    let es ← (← (c.getObjValD "exports").getArr?).toList.mapM (·.getNat?)
    return (s, is, es))
  let P : Prog Int :=
    { srv := srv, script := fun c => (cs[c]?.map (·.1)).getD (.ret (.val 0)), items := fun c => (cs[c]?.map (·.2.1)).getD [],
      exports := fun c => (cs[c]?.map (·.2.2)).getD [] }
  let evs ← (← (j.getObjValD "inputs").getArr?).toList.mapM evOf
  let obs (old : Nat) (w : W Int) : Json :=
    Json.mkObj [("log", .arr ((w.log.drop old).filterMap entJ).toArray),
      ("dom", .arr ((List.range cs.size).flatMap (fun c => (w.dom P c).map (fun t => Json.arr #[natJ c, natJ t.1, intJ t.2]))).toArray),
      ("exports", .arr ((List.range cs.size).flatMap (fun c => if (w.comps c).dead then [] else
        (P.exports c).filterMap (fun x => (w.instance P c x).map (fun r => Json.arr #[natJ c, natJ x, intJ (w.value r)])))).toArray),
      ("shown", .bool w.shown),
      ("quiet", .bool (next P w).isNone),
      ("current", .bool (w.ders.all (fun s => (w.comps s.own).dead || (w.tbl s.req).isSome)))]
  let (_, out) := evs.foldl (fun (p : W Int × List Json) e =>
    let w := drain P 400 (step P p.1 e)
    (w, p.2 ++ [obs p.1.log.length w])) (init (fun i => init0.getD i 0), [])
  return .arr out.toArray

def runMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runProg)
  | _ => runProg j

/-- The commands of the package. -/
def pkg08Async08Commands : List SvelteCore.Command :=
  [{ name := "pkg-08-async-08",
     summary := "instance scripts with top-level await, their component context, and the creation of async deriveds, on the client and the server (sec-annex-d-async)",
     run := runMany }]

end SvelteAsync.Pkg08Async08
