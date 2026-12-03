/-
  Front end of the models of sec-annex-d-ssr-int for `tools/gen-lean-ssr-int-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-ssr-int-run.lean < input.txt`.

  Each input line is a case, as tokens separated by spaces; each output line is the JSON result of
  the case:

  * `hoist DEF DEF ...`: component definitions `NAME=ITEM,ITEM,...`, the first one the root,
    where an item is `H` (a `svelte:head` with `<meta name="NAME">`) or `C:CHILD` (an instance of
    component CHILD). The program is lowered to the core language (`RNode`), hoisted (`hoistP`,
    `hoistF`, SsrIntHead.lean) and server-rendered with `sRender` and the tiny oracle; the output
    gives the `name`s of the `meta` elements of the head (`dHeadL`) in order, for the hoisted
    program (`hoisted`) and for the program as written (`written`).
  * `esc HEX`: the escaping `escJ` (SsrIntFailed.lean) of the UTF-8 text given in hexadecimal;
    the output gives whether the result contains `<` or `>` (`escJ_no_lt`, `escJ_no_gt`).
  * `ce DEFINED SETTERS SV ATTR ...`: SetCustomElementData during hydration (`ceHydrate`,
    SsrIntRoot.lean): DEFINED is 0 or 1, SETTERS a comma-separated list (or `-`), SV the server
    attributes `k:v,k:v` (or `-`), each ATTR `name:kind:string` with kind `prim`, `object`,
    `undef` or `null`. The output gives the property assignments (names, in order), the actions,
    and the attributes after hydration and after a client mount.
-/
import SvelteSSR.SsrIntRoot
import SvelteSSR.Exe

open SvelteCore SvelteRender SvelteSSR

def jstr (s : String) : String :=
  "\"" ++ (s.toList.map (fun c => if c = '"' then "\\\"" else if c = '\\' then "\\\\" else c.toString)).foldl (· ++ ·) "" ++ "\""

def jarr (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-! ## Hoisting -/

def headItem (owner : String) (it : String) : Option RNode :=
  if it = "H" then
    some (.element .html "svelte:head" []
      [.element .html "meta" [.attr "name" (.text owner)] []])
  else match it.splitOn ":" with
    | ["C", child] => some (.comp child [] [])
    | _ => none

def parseDef (d : String) : Option (String × List RNode) :=
  match d.splitOn "=" with
  | [name, items] => some (name, (items.splitOn ",").filterMap (headItem name))
  | _ => none

/-- The `name`s of the `meta` elements in a list of server nodes, in document order, up to a
    depth of `fuel` (structural on the fuel). -/
def metaNames {L : Type} : Nat → List (DNode L) → List String
  | 0, _ => []
  | _, [] => []
  | f + 1, .element _ tag as _ cs :: rest =>
    (if tag = "meta".toList then
      match as.find? (fun p => p.1 = "name".toList) with
      | some p => [String.ofList p.2]
      | none => []
     else []) ++ metaNames f cs ++ metaNames (f + 1) rest
  | f + 1, _ :: rest => metaNames (f + 1) rest

def hoistCase (defs : List String) : String :=
  match defs.filterMap parseDef with
  | [] => "{\"error\":\"no definition\"}"
  | (_, root) :: comps =>
    let P : Prog := { snippets := [], comps := comps.map (fun (n, b) => (n, { props := [], body := b })) }
    let heads (P : Prog) (ns : List RNode) : String :=
      match (sRender (L := Unit) P Cmd.tinyS Cmd.modelMarkers 20 [] ns) with
      | .ok out => jarr ((metaNames 64 (dHeadL Cmd.modelMarkers out)).map jstr)
      | .error _ => "null"
    "{\"hoisted\": " ++ heads (hoistP P) (hoistF root) ++ ", \"written\": " ++ heads P root ++ "}"

/-! ## Escaping -/

def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0

def unhex : List Char → List UInt8
  | a :: b :: rest => (UInt8.ofNat (hexVal a * 16 + hexVal b)) :: unhex rest
  | _ => []

def escCase (hex : String) : String :=
  let s := (String.fromUTF8? (ByteArray.mk (unhex hex.toList).toArray)).getD ""
  let e := escJ s.toList
  "{\"lt\": " ++ toString (decide ('<' ∈ e)) ++ ", \"gt\": " ++ toString (decide ('>' ∈ e)) ++
    ", \"escaped\": " ++ jstr (String.ofList e) ++ "}"

/-! ## Custom element data -/

open SvelteElements SvelteElements.CE.Full in
def ceCase (defined : String) (setters : String) (sv : String) (attrs : List String) : String :=
  let D : DOracle (JKind × String) := { kind := (·.1), toStr := (·.2) }
  let setters := if setters = "-" then [] else setters.splitOn ","
  let sv := if sv = "-" then [] else (sv.splitOn ",").filterMap fun kv =>
    match kv.splitOn ":" with
    | [k, v] => some (k, v)
    | _ => none
  let attrs := attrs.filterMap fun a =>
    match a.splitOn ":" with
    | [n, k, s] =>
      let kind := if k = "object" then JKind.object else if k = "undef" then .undef
        else if k = "null" then .null else .prim
      some (n, (kind, s))
    | _ => none
  let defd := defined = "1"
  let acts := (ceRun D "x-el" defd setters ⟨[], []⟩ attrs).1
  let showAct : String × DataAct (JKind × String) → String
    | (n, .prop _) => jarr [jstr n, jstr "prop"]
    | (n, .setAttr s) => jarr [jstr n, jstr "set", jstr s]
    | (n, .removeAttr) => jarr [jstr n, jstr "remove"]
    | (n, .nothing) => jarr [jstr n, jstr "nothing"]
  let showAttrs (l : List (String × String)) := jarr (l.map fun (k, v) => jarr [jstr k, jstr v])
  let h := ceHydrate D "x-el" defd setters [] sv attrs
  let m := ceMount D "x-el" defd setters [] attrs
  "{\"props\": " ++ jarr (h.2.map (jstr ∘ Prod.fst)) ++ ", \"actions\": " ++ jarr (acts.map showAct) ++
    ", \"hydrated\": " ++ showAttrs h.1 ++ ", \"mounted\": " ++ showAttrs m.1 ++ "}"

def runLine (l : String) : String :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "hoist" :: defs => hoistCase defs
  | ["esc", hex] => escCase hex
  | ["esc"] => escCase ""
  | "ce" :: d :: st :: sv :: attrs => ceCase d st sv attrs
  | _ => "{\"error\":\"bad case\"}"

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    if (line.splitOn " ").any (· ≠ "") then IO.println (runLine line)
  return 0
