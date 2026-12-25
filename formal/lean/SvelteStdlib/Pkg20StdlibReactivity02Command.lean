/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-02: the command `reactive-ctor`, which runs
  the constructors of Pkg20StdlibReactivity02.lean (`newMap`, `newSet`, `nativeMap`, `nativeSet`) and the
  programs of Pkg20StdlibReactivity02URL.lean (`urun`) on a table of objects (`tableHost`).

    { "cases": [
        { "cls": "map" | "set", "objs": [OBJ], "arg"?: VAL },
        { "cls": "url", "objs": [OBJ], "forms": [[string, PAIRS]],
          "recs": [{ "get": [string x 8], "host", "origin", "href", "params": PAIRS }],
          "parse": [[string, string | null, number | null]], "ops": [OP] } ] }

    VAL  null | boolean | integer | string | { "undef": true } | { "nan": true } | { "negZero": true }
         | { "big": integer } | { "sym": n } | { "obj": i } | { "heap": i } (an object of the program)
    ERR  "TypeError" | { "thrown": VAL }
    OBJ  { "iter"?: { "err": ERR } | { "items": [VAL], "fin"?: ERR, "ret"?: "finish" | { "err": ERR },
           "shared"?: boolean, "log"?: string },
           "props": [[string | { "sym": n }, boolean, VAL | { "err": ERR }]], "str": string | { "err": ERR }, "strLog"?: string }
    OP   { "op": "params", "side": "svelte" | "builtin", "init"?: VAL }
         | { "op": "url", "side", "url": VAL, "base"?: VAL } | { "op": "append", "i", "n", "v" }

  A map or a set gives, for each mode and for the built-in constructor, the error or the results of
  `keys`, `values` (the entries) and `size`, with the log of the calls of the iterators. A program over URLs
  gives the results of its operations and the objects after it; `roundtrip` tells whether the
  table of the parser satisfies `Roundtrip`.
-/
import SvelteStdlib.Pkg20StdlibReactivity02URL
import SvelteStdlib.R20Command
import SvelteCore.Command

namespace SvelteStdlib
namespace Pkg20StdlibReactivity02
namespace Cmd

open Lean (Json)
open FullURL (PList)

def valOf (j : Json) : Except String Val :=
  match j with
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .num n => if n.exponent = 0 then pure (.num n.mantissa) else throw "not an integer"
  | j =>
    if (j.getObjVal? "undef").isOk then pure .undef
    else if (j.getObjVal? "nan").isOk then pure .nan
    else if (j.getObjVal? "negZero").isOk then pure .negZero
    else if let .ok n := j.getObjValAs? Int "big" then pure (.bigint n)
    else if let .ok n := j.getObjValAs? Nat "sym" then pure (.sym n)
    else if let .ok n := j.getObjValAs? Nat "obj" then pure (.obj n)
    else throw s!"bad value {j.compress}"

def valJson : Val → Json
  | .undef => Json.mkObj [("undef", true)]
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .negZero => Json.mkObj [("negZero", true)]
  | .nan => Json.mkObj [("nan", true)]
  | .bigint n => Json.mkObj [("big", .num n)]
  | .str s => .str s
  | .sym n => Json.mkObj [("sym", n)]
  | .obj n => Json.mkObj [("obj", n)]

def errOf (j : Json) : Except String Err :=
  match j with
  | .str "TypeError" => pure .typeError
  | j => do return .thrown (← valOf (← j.getObjVal? "thrown"))

def errJson : Err → Json
  | .typeError => .str "TypeError"
  | .thrown v => Json.mkObj [("thrown", valJson v)]

/-- An optional member. -/
def optOf {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok v => some <$> f v
  | .error _ => pure none

/-- A value, or an exception. -/
def exOf {α : Type} (f : Json → Except String α) (j : Json) : Except String (Except Err α) :=
  match j.getObjVal? "err" with
  | .ok e => .error <$> errOf e
  | .error _ => .ok <$> f j

def iterOf (j : Json) : Except String IterD := do
  let ret ← optOf j "ret" fun
    | .str "finish" => pure Ret.finish
    | r => do return .throws (← errOf (← r.getObjVal? "err"))
  return { items := ← (← j.getObjValAs? (List Json) "items").mapM valOf
           fin := ← optOf j "fin" errOf
           ret := ret.getD .absent
           shared := (← optOf j "shared" fun b => b.getBool?).getD false
           log := ← optOf j "log" fun s => s.getStr? }

def objOf (j : Json) : Except String ObjD := do
  let props ← (← j.getObjValAs? (List Json) "props").mapM fun p => do
    match p with
    | .arr #[k, e, v] =>
      let key ← match k with
        | .str s => pure (Key.str s)
        | k => Key.sym <$> k.getObjValAs? Nat "sym"
      return (key, ← e.getBool?, ← exOf valOf v)
    | _ => throw "bad property"
  return { iter := ← optOf j "iter" (exOf iterOf), props, toStr := ← exOf (fun s => s.getStr?) (← j.getObjVal? "str")
           strLog := ← optOf j "strLog" fun s => s.getStr? }

/-- The number of iteration steps that the command allows. -/
def fuel : Nat := 1000

def resJson {β : Type} (val : β → Json) : SMap.Res Val β → Json
  | .opt o => (o.map val).getD .null
  | .bool b => .bool b
  | .keys l => .arr (l.map valJson).toArray
  | .entries l => .arr (l.map fun p => Json.arr #[valJson p.1, val p.2]).toArray
  | .num n => n

/-- The result of a constructor: the reads of the new instance, or the error. -/
def outJson {β : Type} (val : β → Json) : Option (TS × Except Err (Made β)) → Json
  | none => .str "no end"
  | some (s, r) => Json.mkObj <| ("log", Json.arr (s.log.map Json.str).toArray) :: match r with
    | .error e => [("throws", errJson e)]
    | .ok o => [("keys", resJson val (o.read .keys)), ("entries", resJson val (o.read .values)), ("size", resJson val (o.read .size))]

def collCase (cls : String) (j : Json) : Except String Json := do
  let H := tableHost (← (← j.getObjValAs? (List Json) "objs").mapM objOf)
  let arg ← optOf j "arg" valOf
  let all := fun {β : Type} (val : β → Json) (new : Mode → Option (TS × Except Err (Made β)))
      (nat : Option (TS × Except Err (List (Val × β)))) =>
    Json.mkObj [("dev", outJson val (new .dev)), ("prod", outJson val (new .prod)), ("server", outJson val (new .server)),
      ("native", outJson val (nat.map fun r => (r.1, r.2.map Made.builtin)))]
  if cls = "map" then return all valJson (fun m => newMap H m fuel {} arg) (nativeMap H fuel {} arg)
  else return all (fun _ => .null) (fun m => newSet H m fuel {} arg) (nativeSet H fuel {} arg)

/-! ### URLs -/

/-- A URL record: its getters, given by the built-in `URL` of the host. -/
structure Rec where
  get : List String
  host : String
  origin : String
  href : String
  params : PList
deriving DecidableEq, Inhabited

def pairsOf (j : Json) : Except String PList := do
  (← j.getArr?).toList.mapM fun p => match p with
    | .arr #[.str n, .str v] => pure (n, v)
    | _ => throw "bad pair"

def pairsJson (L : PList) : Json := .arr (L.map fun p => Json.arr #[.str p.1, .str p.2]).toArray

def recOf (j : Json) : Except String Rec := do
  return { get := ← j.getObjValAs? (List String) "get", host := ← j.getObjValAs? String "host"
           origin := ← j.getObjValAs? String "origin", href := ← j.getObjValAs? String "href"
           params := ← pairsOf (← j.getObjVal? "params") }

def Rec.comp (u : Rec) (c : FullURL.Comp) : String := (u.get[FullURL.Comp.all.idxOf c]?).getD ""

/-- The URL Standard on a table of records. No program of the command calls a setter of a URL. -/
def recOracle (recs : List Rec) : FullURL.Oracle Rec where
  get := Rec.comp
  set u _ _ := u
  host := Rec.host
  origin := Rec.origin
  href := Rec.href
  parseQ q := ((recs.find? fun u => u.comp .search = q).map Rec.params).getD []
  ser := R20Cmd.ser
  sortL := id

abbrev PTable := List (String × Option String × Option Rec)

def recParser (t : PTable) : ELIntURL.Parser Rec where
  parse s b := (t.find? fun p => p.1 = s ∧ p.2.1 = b).bind (·.2.2)

/-- Whether the table satisfies `Roundtrip` (`roundB_sound`). -/
def roundB (recs : List Rec) (t : PTable) : Bool :=
  t.all fun p => match p.2.2 with
    | none => true
    | some u => match (recParser t).parse u.href none with
      | none => false
      | some u' => FullURL.Comp.all.all (fun c => u'.comp c = u.comp c) && u'.host = u.host && u'.origin = u.origin && u'.href = u.href &&
        (recOracle recs).params u = u.params

/-- The check of the command implies the hypothesis of `url_constructor`. -/
theorem roundB_sound (recs : List Rec) (t : PTable) (h : roundB recs t = true) : Roundtrip (recOracle recs) (recParser t) := by
  intro s b u hu
  simp only [recParser, Option.bind_eq_some_iff] at hu
  obtain ⟨p, hp, hu⟩ := hu
  have := List.all_eq_true.mp h p (List.mem_of_find?_eq_some hp)
  simp only [hu] at this
  cases hq : (recParser t).parse u.href none with
  | none => simp [hq] at this
  | some u' =>
    simp only [hq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact ⟨u', hq, fun c => this.1.1.1.1 c (FullURL.Comp.mem_all c), this.1.1.1.2, this.1.1.2, this.1.2⟩

def uvalOf (j : Json) : Except String UVal :=
  match j.getObjValAs? Nat "heap" with
  | .ok i => pure (.hobj i)
  | .error _ => .val <$> valOf j

def opOf (j : Json) : Except String UOp := do
  let side : Except String Side := do
    match ← j.getObjValAs? String "side" with
    | "svelte" => pure .svelte
    | "builtin" => pure .builtin
    | s => throw s!"bad side {s}"
  match ← j.getObjValAs? String "op" with
  | "params" => return .newParams (← side) (← optOf j "init" uvalOf)
  | "url" => return .newURL (← side) (← uvalOf (← j.getObjVal? "url")) (← optOf j "base" uvalOf)
  | "append" => return .base (.pmethod (← j.getObjValAs? Nat "i") (.append (← j.getObjValAs? String "n") (← j.getObjValAs? String "v")))
  | s => throw s!"bad operation {s}"

/-- What a program sees of an object: the getters of a URL, the list of search params. -/
def hobjJson (O : FullURL.Oracle Rec) (h : ELIntURL.Heap Rec) (i : Nat) : Json :=
  let url := fun (get : FullURL.Comp → String) (u : Rec) => Json.mkObj
    [("get", .arr (FullURL.Comp.all.map fun c => Json.str (get c)).toArray), ("host", .str (O.host u)),
      ("origin", .str (O.origin u)), ("href", .str (O.href u))]
  match h.objs[i]? with
  | some (.url u) => url (O.get u) u
  | some (.surl σ) => url (fun c => (σ.cs c).val) σ.url
  | _ => pairsJson (heapList h i)

def urlCase (j : Json) : Except String Json := do
  let H := tableHost (← (← j.getObjValAs? (List Json) "objs").mapM objOf)
  let recs ← (← j.getObjValAs? (List Json) "recs").mapM recOf
  let table : PTable ← (← j.getObjValAs? (List Json) "parse").mapM fun p => match p with
    | .arr #[.str s, b, r] => do
      let b ← match b with | .null => pure none | b => some <$> b.getStr?
      let r ← match r with
        | .null => pure none
        | r => do match recs[← r.getNat?]? with
          | some u => pure (some u)
          | none => throw "bad record"
      return (s, b, r)
    | _ => throw "bad entry of the parser"
  let forms ← (← j.getObjValAs? (List Json) "forms").mapM fun p => match p with
    | .arr #[.str s, L] => do return (s, ← pairsOf L)
    | _ => throw "bad form"
  let O := recOracle recs
  let E : Env TS Rec := { H, O, P := recParser table, u0 := default,
                          initList := stdInit H (fun s => (forms.lookup s).getD []) fuel fuel }
  let ops ← (← j.getObjValAs? (List Json) "ops").mapM opOf
  match urun E (ELIntURL.Heap.empty, {}) ops with
  | none => throw "no end"
  | some ((h, s), rs) =>
    return Json.mkObj [("roundtrip", .bool (roundB recs table)), ("log", .arr (s.log.map Json.str).toArray),
      ("results", .arr (rs.map fun
        | .res .typeError => .str "TypeError"
        | .res _ => .str "ok"
        | .throws e => errJson e).toArray),
      ("objects", .arr ((List.range h.objs.length).map (hobjJson O h)).toArray)]

/-- The subcommand `reactive-ctor` (sec-annex-d-stdlib-executable). -/
def ctorCmd (j : Json) : Except String Json := do
  let out ← (← j.getObjValAs? (List Json) "cases").mapM fun c => do
    match ← c.getObjValAs? String "cls" with
    | "url" => urlCase c
    | cls => if cls = "map" ∨ cls = "set" then collCase cls c else throw s!"bad class {cls}"
  return .arr out.toArray

end Cmd

/-- The subcommands of this work package. -/
def commands : List SvelteCore.Command :=
  [{ name := "reactive-ctor",
     summary := "run the constructors of SvelteMap, SvelteSet, SvelteURLSearchParams and SvelteURL on any arguments, with the iterators of user code",
     run := Cmd.ctorCmd }]

end Pkg20StdlibReactivity02
end SvelteStdlib
