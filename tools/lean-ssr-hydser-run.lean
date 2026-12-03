/-
  Front end of the model of sec-annex-d-ssr-hydser for `tools/gen-lean-ssr-hydser-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-ssr-hydser-run.lean < input.txt`.

  Each input line is a JavaScript value, written in prefix form as tokens separated by spaces:
  `u` (undefined), `n` (null), `t`, `f`, `d:TEXT` (a Number by its text, `-0` for -0), `i:TEXT` (a
  BigInt), `s:CPS` (a String, its code points in decimal separated by `.`), `Y` (a symbol), `F` (a
  function), `C` (an instance of another class), `A K` followed by K values (an array), `O K`
  followed by K pairs `k:CPS VALUE` (a plain object), `M K` followed by K pairs of values (a Map),
  `S K` followed by K values (a Set), `D:TEXT` (a Date with that time value), `R:CPS:CPS` (a RegExp
  with its source and flags), `U:CPS` (a URL with its href), `P` followed by a value (a promise
  fulfilled with it) and `X` (a rejected promise).

  Numbers and BigInts are represented by their texts: `NumO` with `toStr` and `ofStr` the identity
  and -0 as `-0` (a lawful oracle on texts).

  The output of a line is JSON: `ser` (whether `ser` succeeds: otherwise `hydratable` throws,
  `ser_none_iff`), `fulfilled` (whether every promise of the value is fulfilled with a serializable
  value: otherwise SerializeHydratables fails, `serialize_failed`), and, when both hold, `value`:
  the value that the hydrating client receives for the key `v`, computed as in `transfer_hser`:
  the table of one call of `hydratableSrv`, its script element serialized (`serList`), parsed
  (`parseHtml`), executed (`run`), and `hydratableCli` during hydration; and `script`: the text of
  the parsed script element that `run` reads (`scriptOfParsed`), as code points, which the
  generator evaluates with ECMAScript to check that `run` agrees with its execution.
-/
import SvelteSSR.HydSerProps

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

abbrev TV := JV Str Str

def numO : NumO Str := { toStr := id, negZero := ['-', '0'], ofStr := id }
def bigO : BigO Str := { toStr := id, ofStr := id }

def cpsOf (s : String) : Option Str :=
  if s = "" then some [] else
  (s.splitOn ".").mapM fun t => t.toNat?.map Char.ofNat

partial def parseV : List String → Option (TV × List String)
  | [] => none
  | tok :: rest =>
    let many (k : Nat) (rest : List String) : Option (List TV × List String) :=
      (List.range k).foldlM (fun (acc : List TV × List String) _ => do
        let (v, r) ← parseV acc.2
        pure (acc.1 ++ [v], r)) ([], rest)
    match tok.splitOn ":" with
    | ["u"] => some (.undef, rest)
    | ["n"] => some (.null, rest)
    | ["t"] => some (.bool true, rest)
    | ["f"] => some (.bool false, rest)
    | ["d", x] => some (.num x.toList, rest)
    | ["i", x] => some (.big x.toList, rest)
    | ["s", x] => (cpsOf x).map fun s => (.str s, rest)
    | ["Y"] => some (.sym, rest)
    | ["F"] => some (.fn, rest)
    | ["C"] => some (.inst, rest)
    | ["X"] => some (.promise true none, rest)
    | ["P"] => (parseV rest).map fun (v, r) => (.promise true (some v), r)
    | ["D", x] => some (.date x.toList, rest)
    | ["R", a, b] => do let a ← cpsOf a; let b ← cpsOf b; pure (.regexp a b, rest)
    | ["U", x] => (cpsOf x).map fun s => (.url s, rest)
    | [c] =>
      match rest with
      | k :: rest' =>
        match k.toNat? with
        | none => none
        | some k =>
          if c = "A" then (many k rest').map fun (xs, r) => (.arr xs, r)
          else if c = "S" then (many k rest').map fun (xs, r) => (.set xs, r)
          else if c = "M" then
            (many (2 * k) rest').map fun (xs, r) =>
              (.map ((List.range k).map fun i => (xs.getD (2 * i) .undef, xs.getD (2 * i + 1) .undef)), r)
          else if c = "O" then
            ((List.range k).foldlM (fun (acc : List (Str × TV) × List String) _ =>
              match acc.2 with
              | kt :: r => do
                let key ← match kt.splitOn ":" with
                  | ["k", x] => cpsOf x
                  | _ => none
                let (v, r') ← parseV r
                pure (acc.1 ++ [(key, v)], r')
              | [] => none) ([], rest')).map fun (ps, r) => (.obj ps, r)
          else none
      | [] => none
    | _ => none

def jcps (s : Str) : String := "[" ++ ",".intercalate (s.map fun c => toString c.toNat) ++ "]"

def jstrA (s : Str) : String := "\"" ++ String.ofList s ++ "\""

partial def desc : TV → String
  | .undef => "[\"u\"]"
  | .null => "[\"n\"]"
  | .bool b => "[\"b\"," ++ (if b then "true" else "false") ++ "]"
  | .num n => "[\"d\"," ++ jstrA n ++ "]"
  | .big b => "[\"i\"," ++ jstrA b ++ "]"
  | .str s => "[\"s\"," ++ jcps s ++ "]"
  | .sym => "[\"Y\"]"
  | .fn => "[\"F\"]"
  | .inst => "[\"C\"]"
  | .arr xs => "[\"a\",[" ++ ",".intercalate (xs.map desc) ++ "]]"
  | .obj ps => "[\"o\",[" ++ ",".intercalate (ps.map fun p => "[" ++ jcps p.1 ++ "," ++ desc p.2 ++ "]") ++ "]]"
  | .map es => "[\"m\",[" ++ ",".intercalate (es.map fun p => "[" ++ desc p.1 ++ "," ++ desc p.2 ++ "]") ++ "]]"
  | .set xs => "[\"S\",[" ++ ",".intercalate (xs.map desc) ++ "]]"
  | .date t => "[\"D\"," ++ jstrA t ++ "]"
  | .regexp a b => "[\"R\"," ++ jcps a ++ "," ++ jcps b ++ "]"
  | .url h => "[\"U\"," ++ jcps h ++ "]"
  | .promise _ (some v) => "[\"p\"," ++ desc v ++ "]"
  | .promise _ none => "[\"P\"]"

def Z : Ser TV (SV Str Str) := hser numO bigO

def runLine (line : String) : String :=
  match parseV ((line.splitOn " ").filter (· ≠ "")) with
  | some (v, []) =>
    let okSer := (ser v).isSome
    let ful := (proms v).all fun p => p.settle == .fulfilled
    if okSer && ful then
      -- the table after the first call of `hydratable` with key `v` (srv_first)
      match ser v with
      | some sv =>
        let t : Table TV (SV Str Str) := [("v", ⟨v, sv⟩)]
        let script : List (DNode Unit) := [scriptElem Z [] false t]
        let text := scriptOfParsed (parseHtml (serList script) : List (DNode Unit))
        let tr := Z.run text
        match hydratableCli (E := Unit) Z false true tr "v" (.error ()) with
        | COut.ok v' called ws =>
          "{\"ser\":true,\"fulfilled\":true,\"called\":" ++ (if called then "true" else "false") ++
            ",\"warnings\":" ++ toString ws.length ++ ",\"value\":" ++ desc v' ++
            ",\"script\":" ++ jcps text ++ "}"
        | _ => "{\"error\":\"client\"}"
      | none => "{\"error\":\"server\"}"
    else
      "{\"ser\":" ++ (if okSer then "true" else "false") ++ ",\"fulfilled\":" ++ (if ful then "true" else "false") ++ "}"
  | _ => "{\"error\":\"parse\"}"

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    if (line.splitOn " ").any (· ≠ "") then IO.println (runLine line)
  return 0
