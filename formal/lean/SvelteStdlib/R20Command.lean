/-
  Annex D.10 (SvelteStdlib), area "r20": the subcommand `stdlib-r20` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-stdlib-r20). It runs the heap machine of `R20Iter.lean`
  (`irun`) with a concrete instance of the URL Standard oracle for URLs of the form
  `https://a.test/?<query>` whose names and values are made of ASCII letters and digits (the
  executable only; the theorems hold for every oracle that satisfies `Laws` and `Reparse`).

  Input: { "ops": [op, ...] } with op one of
    { "op": "url", "href": s }                 new SvelteURL(s) (objects i and i + 1: the URL and its searchParams)
    { "op": "params", "init": [[n, v], ...] }  new SvelteURLSearchParams(init)
    { "op": "bparams", "init": [[n, v], ...] } new URLSearchParams(init)
    { "op": "other", "s": s }                  an ordinary object
    { "op": "append" | "setp", "i": k, "n": n, "v": v }, { "op": "delete", "i": k, "n": n }
                                               SvelteURLSearchParams.prototype.append/set/delete with this = object k
    { "op": "search", "i": k, "v": v }         the setter search of SvelteURL.prototype with this = object k
    { "op": "getAll", "i": k, "n": n }, { "op": "forEach", "i": k },
    { "op": "iter", "i": k, "kind": "keys" | "values" | "entries" }, { "op": "sym", "i": k }
    { "op": "next", "t": t }                   next() of iterator t (numbered in creation order)
  Output: { "results": [...] }, one per operation: "ok", "TypeError", a list of strings (getAll), a
  list of pairs (forEach), { "iter": t }, a string or a pair (next), or { "done": true }.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteStdlib.FullCommand
import SvelteStdlib.R20Iter

namespace SvelteStdlib.R20Cmd

open Lean FullURL ELIntURL R20Iter SvelteStdlib.FullCmd

/-- The query list of a String: a leading `?` dropped, pairs separated by `&`, name and value by
    the first `=` (no percent-decoding: the generated names and values are ASCII letters and
    digits). -/
def parseQ (q : String) : PList :=
  let q := if q.startsWith "?" then (q.drop 1).toString else q
  ((q.splitOn "&").filter (· ≠ "")).map fun p =>
    match p.splitOn "=" with
    | [] => ("", "")
    | [n] => (n, "")
    | n :: vs => (n, "=".intercalate vs)

/-- The application/x-www-form-urlencoded serialization of such a list. -/
def ser (L : PList) : String := "&".intercalate (L.map fun p => p.1 ++ "=" ++ p.2)

/-- The concrete oracle: a URL is its query list; the other components are those of
    `https://a.test/`. -/
def oracle : FullURL.Oracle PList where
  get u c := match c with
    | .protocol => "https:"
    | .hostname => "a.test"
    | .pathname => "/"
    | .search => searchStr (ser u)
    | _ => ""
  set u s v := match s with
    | .comp .search => parseQ v
    | .href => parseQ ((v.splitOn "?").drop 1 |> "?".intercalate)
    | _ => u
  host _ := "a.test"
  origin _ := "https://a.test"
  href u := "https://a.test/" ++ searchStr (ser u)
  parseQ := parseQ
  ser := ser
  sortL L := L.mergeSort fun a b => decide (a.1 ≤ b.1)

/-- The concrete parser: URLs that start with `https://a.test/`. -/
def parser : Parser PList where
  parse s _ := if s.startsWith "https://a.test/" then some (parseQ ((s.splitOn "?").drop 1 |> "?".intercalate)) else none

def pairs (j : Json) : Except String PList := do
  match j with
  | .arr a => a.toList.mapM fun p => match p with
    | .arr #[n, v] => do return ((← n.getStr?), (← v.getStr?))
    | _ => throw "bad pair"
  | _ => throw "bad pairs"

def parseOp (o : Json) : Except String IOp := do
  let s (k : String) : Except String String := o.getObjValAs? String k
  match ← s "op" with
  | "url" => return .base (.newURL (.str (← s "href")) none)
  | "params" => return .base (.newParams (← pairs (← o.getObjVal? "init")))
  | "bparams" => return .base (.newBParams (← pairs (← o.getObjVal? "init")))
  | "other" => return .base (.newOther (← s "s"))
  | "append" => return .base (.pmethod (← nfield o "i") (.append (← s "n") (← s "v")))
  | "setp" => return .base (.pmethod (← nfield o "i") (.set (← s "n") (← s "v")))
  | "delete" => return .base (.pmethod (← nfield o "i") (.delete (← s "n") none))
  | "search" => return .base (.set (← nfield o "i") (.comp .search) (← s "v"))
  | "getAll" => return .getAll (← nfield o "i") (← s "n")
  | "forEach" => return .forEach (← nfield o "i")
  | "iter" =>
    let k ← match ← s "kind" with
      | "keys" => pure IKind.keys
      | "values" => pure IKind.values
      | _ => pure IKind.entries
    return .iter (← nfield o "i") k
  | "sym" => return .symIter (← nfield o "i")
  | "next" => return .next (← nfield o "t")
  | other => throw s!"unknown op {other}"

def pairJ (p : String × String) : Json := Json.arr #[Json.str p.1, Json.str p.2]

def resJ : IRes → Json
  | .base .typeError => Json.str "TypeError"
  | .base _ => Json.str "ok"
  | .strs l => Json.arr (l.map Json.str).toArray
  | .pairs l => Json.arr (l.map pairJ).toArray
  | .iter t => Json.mkObj [("iter", Json.num (t : JsonNumber))]
  | .str s => Json.str s
  | .pair p => pairJ p
  | .done => Json.mkObj [("done", Json.bool true)]
  | .typeError => Json.str "TypeError"

def run (j : Json) : Except String Json := do
  let ops ← (← arr j "ops").mapM parseOp
  let r := irun oracle parser ([] : PList) IHeap.empty ops
  return Json.mkObj [("results", Json.arr (r.2.map resJ).toArray)]

/-- The subcommand `stdlib-r20` (sec-annex-d-stdlib-r20). -/
def stdlibR20 : SvelteCore.Command :=
  { name := "stdlib-r20",
    summary := "the model of SvelteStdlib/R20*.lean: getAll, forEach, keys, values, entries and iterators of SvelteURLSearchParams over the heap of objects, with brand checks",
    run := run }

end SvelteStdlib.R20Cmd
