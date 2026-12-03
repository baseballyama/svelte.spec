/-
  Front end of the models of sec-annex-d-ssr-ext and sec-annex-d-elements-rext for
  `tools/gen-lean-ssr-renderer-ext-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-ssr-renderer-ext-run.lean < input.txt`.

  Each input line is a case, as tokens separated by spaces (names and values are ASCII letters
  and digits); each output line is the JSON result of the case:

  * `attrs el sv cl1 cl2 ...`: an attribute map `k=v,k=v` (or `-` for none) for the server and
    for each client step. The output gives, after hydration (step 1) and after each update, the
    DOM attributes of the element (`patchSeq` of `repairAttrs`, SsrExtUpdate.lean) and the names
    whose value is the kept server value with an unchanged client value (implementation-defined
    after an update, the NOTE after attr.runtime.hydration-src).
  * `html h0 h1 h2 ...`: the values of an `{@html}` tag on the server and in each client step.
    The output gives the value whose nodes the tag shows after hydration and after each update
    (hydrate.html.kept, `html_updates_keep`, `html_update_replaces`).
  * `events T`: a template (`TNode`, RendererExtTemplates.lean) in prefix form:
    `E name nAttrs (k v)* nEvents (type capture listener)* nChildren child*`, `T text`. The
    program mounts the template into a fragment, inserts that fragment into a target fragment
    holding `pre` and `post` before `post` (Store.insertX), then destroys it (`unmountProg`). The
    output gives the target's tree after the mount and after the destruction, the registered
    listeners after each, and the listener calls of both programs (`listenerCalls`).
  * `hyd T`: a tree of `SNode` (RendererExtHydrate.lean) in prefix form: `X text`,
    `L name nChildren child*`, `C custom nChildren child*`. The output gives the client mount
    without markers (`cliL`), which `hydrate_custom_renderer` proves hydration gives.
-/
import SvelteSSR.SsrExtUpdate
import SvelteElements.RendererExtTemplates
import SvelteElements.RendererExtHydrate
import SvelteRender.Tiny

open SvelteSSR SvelteElements SvelteElements.Ext

def jstr (s : String) : String :=
  "\"" ++ (s.toList.map (fun c => if c = '"' then "\\\"" else if c = '\\' then "\\\\" else c.toString)).foldl (· ++ ·) "" ++ "\""

def jarr (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-! ## Attributes and `{@html}` -/

def parseMap (s : String) : List (Str × Str) :=
  if s = "-" then [] else
  (s.splitOn ",").filterMap fun kv =>
    match kv.splitOn "=" with
    | [k, v] => some (k.toList, v.toList)
    | _ => none

def showMap (m : List (Str × Str)) : String :=
  jarr (m.map fun (k, v) => jarr [jstr (String.ofList k), jstr (String.ofList v)])

def attrsCase (el : String) (sv : String) (cls : List String) : String :=
  let el' := el.toList
  let sv' := parseMap sv
  match cls.map parseMap with
  | [] => "{\"error\":\"no client step\"}"
  | cl1 :: rest =>
    let steps := (List.range (rest.length + 1)).map fun i =>
      let cs := rest.take i
      let dom := (patchSeq (repairAttrs el' sv' cl1).1 cl1 cs).1
      let names := (sv' ++ cl1 ++ cs.flatten).map Prod.fst |>.eraseDups
      let idf := names.filter fun k =>
        keepsServerValue el' k && i > 0 && cs.all (fun c => attrLookup k c = attrLookup k cl1) &&
          attrLookup k sv' != attrLookup k cl1
      "{\"dom\": " ++ showMap dom ++ ", \"idf\": " ++ jarr (idf.map (jstr ∘ String.ofList)) ++ "}"
    "{\"steps\": " ++ jarr steps ++ "}"

open SvelteRender SvelteRender.Tiny in
/-- The value whose nodes an `{@html}` tag shows after hydration and after each update
    (hydrate.html.kept, html-tag.update; `html_updates_keep`, `html_update_replaces`), computed
    by the models: hydration keeps the server's nodes under the identity of the tag (the state
    `st`, when the client value is a nonempty String, hydrate.html.kept); each update runs
    `SvelteRender.uNode` on the `{@html h}` node with the tiny oracle (`Tiny.ctx`, its strict
    equality) in a scope that binds `h` to the step's value, and the DOM after it is `realize` of
    the state advanced past the previous updates. The tokens are the values themselves. -/
def htmlCase (vs : List String) : String :=
  match vs with
  | h0 :: h1 :: rest =>
    let e : SvelteCore.Js := { (default : SvelteCore.Js) with kind := .expression, text := "h" }
    let id0 : NodeId := (0, [])
    let st : HState TV := { raws := if h1 = "" then [] else [(id0, [.raw h0.toList])], attrs := [] }
    let x0 : Inst TV := .raw id0 (.str h1) h1
    let noM : List Nat → Scope TV → List RNode → R TV (List (Inst TV)) := fun _ _ _ => throw (.model "none")
    let noU : List Nat → Scope TV → List RNode → List (Inst TV) → R TV (List (Inst TV)) :=
      fun _ _ _ _ => throw (.model "none")
    let step (acc : Except String (List (Inst TV))) (iv : Nat × String) : Except String (List (Inst TV)) :=
      match acc with
      | .error m => .error m
      | .ok xs =>
        let x := xs.getLastD x0
        match uNode default Tiny.ctx (iv.1 + 1) noM noU [] [("h", .val (.str iv.2))] (.html e) x with
        | .ok x' => .ok (xs ++ [x'])
        | .error _ => .error "update failed"
    match (rest.zipIdx.map (fun (v, i) => (i, v))).foldl step (.ok [x0]) with
    | .error m => "{\"error\": " ++ jstr m ++ "}"
    | .ok xs =>
      let shown (k : Nat) : String :=
        let sk := st.advanceSeq ((xs.take k).map (fun x => [x]))
        String.join ((realize sk (xs.getD k x0)).map fun n => match n with
          | .raw s => String.ofList s
          | _ => "?")
      let steps := (List.range xs.length).map fun k => jstr (shown k)
      "{\"steps\": " ++ jarr steps ++ "}"
  | _ => "{\"error\":\"html needs a server and a client value\"}"

/-! ## Templates with events -/

mutual
/-- A node of a template, with `fuel` bounding the number of nodes. -/
def parseT : Nat → List String → Option (TNode String × List String)
  | 0, _ => none
  | _ + 1, "T" :: s :: rest => some (.text s, rest)
  | f + 1, "E" :: name :: rest => do
    let nA ← rest.head?.bind String.toNat?
    let rest := rest.drop 1
    let as := (List.range nA).map fun i => (rest.getD (2 * i) "", rest.getD (2 * i + 1) "")
    let rest := rest.drop (2 * nA)
    let nE ← rest.head?.bind String.toNat?
    let rest := rest.drop 1
    let es := (List.range nE).map fun i =>
      (rest.getD (3 * i) "", rest.getD (3 * i + 1) "" == "1", (rest.getD (3 * i + 2) "").toNat!)
    let rest := rest.drop (3 * nE)
    let nC ← rest.head?.bind String.toNat?
    let (cs, rest) ← parseTs f nC (rest.drop 1)
    some (.elem name as es cs, rest)
  | _ + 1, _ => none

/-- `n` nodes of a template. -/
def parseTs : Nat → Nat → List String → Option (List (TNode String) × List String)
  | _, 0, rest => some ([], rest)
  | 0, _ + 1, _ => none
  | f + 1, n + 1, rest => do
    let (t, rest) ← parseT f rest
    let (ts, rest) ← parseTs f n rest
    some (t :: ts, rest)
end

def showTree : Nat → ATree String → String
  | 0, _ => "null"
  | f + 1, .frag cs => "{\"frag\": " ++ jarr (cs.map (showTree f)) ++ "}"
  | f + 1, .elem n as cs => "{\"el\": " ++ jstr n ++ ", \"attrs\": " ++
      jarr (as.map fun (k, v) => jarr [jstr k, jstr v]) ++ ", \"children\": " ++ jarr (cs.map (showTree f)) ++ "}"
  | _ + 1, .text s => "{\"text\": " ++ jstr s ++ "}"
  | _ + 1, .comment d => "{\"comment\": " ++ jstr d ++ "}"

abbrev XS := (Store Nat String × Nat) × List (Reg Nat)

def idOf (st : Store Nat String) (n : Nat) : String :=
  match st n with
  | some r => match r.kind with
    | .element _ as => ((as.find? (·.1 = "id")).map (·.2)).getD "?"
    | _ => "?"
  | none => "?"

def showRegs (s : XS) : String :=
  jarr (s.2.map fun (n, t, c, _) => jarr [jstr (idOf s.1.1 n), jstr t, toString c])

def showCalls (cs : List (Bool × Nat × String × Bool × Nat)) : String :=
  jarr (cs.map fun (a, _, t, c, _) => jarr [toString a, jstr t, toString c])

def eventsCase (toks : List String) : String :=
  match parseTs' toks with
  | none => "{\"error\":\"bad template\"}"
  | some ts =>
    -- variables: 0 target, 1 pre, 2 post, 3 the fragment of the content, then the content
    let mount : XProg String Unit :=
      .create .fragment (.create (.element "pre") (.insert 0 1 none (.create (.element "post")
        (.insert 0 2 none (.create .fragment (mountList 3 ts 4 (fun _ => .insert 0 3 (some 2) .done)))))))
    let s0 : XS := ((Store.empty, 0), [])
    let r := execX domX (fun _ _ => .fragment) mount s0 []
    let roots := (List.range r.env.length).filter fun i =>
      i ≥ 4 && ((r.env[i]?).bind (fun n => (r.st.1.1 n).bind (·.parent))) = r.env[0]?
    let un : XProg String Unit := unmountProg roots
    let r2 := execX domX (fun _ _ => .fragment) un r.st r.env
    let view (s : XS) := ((s.1.1.view 64 (r.env.headD 0)).map (showTree 64)).getD "null"
    "{\"mounted\": " ++ view r.st ++ ", \"regs\": " ++ showRegs r.st ++
      ", \"calls\": " ++ showCalls (listenerCalls mount) ++
      ", \"unmounted\": " ++ view r2.st ++ ", \"regsAfter\": " ++ showRegs r2.st ++
      ", \"unmountCalls\": " ++ showCalls (listenerCalls un) ++
      ", \"stuck\": " ++ toString (r.stop.isSome || r2.stop.isSome) ++ "}"
where
  parseTs' (toks : List String) : Option (List (TNode String)) := do
    let n ← toks.head?.bind String.toNat?
    let (ts, rest) ← parseTs toks.length n (toks.drop 1)
    if rest.isEmpty then some ts else none

/-! ## Hydration of custom renderer components -/

open SvelteElements.Full in
mutual
/-- A node of a tree of `SNode`, with `fuel` bounding the number of nodes. -/
def parseS : Nat → List String → Option (SNode × List String)
  | 0, _ => none
  | _ + 1, "X" :: s :: rest => some (.text s, rest)
  | f + 1, "L" :: name :: rest => do
    let n ← rest.head?.bind String.toNat?
    let (cs, rest) ← parseSs f n (rest.drop 1)
    some (.el name cs, rest)
  | f + 1, "C" :: custom :: rest => do
    let n ← rest.head?.bind String.toNat?
    let (cs, rest) ← parseSs f n (rest.drop 1)
    some (.comp (custom == "1") [] cs, rest)
  | _ + 1, _ => none

/-- `n` nodes of a tree of `SNode`. -/
def parseSs : Nat → Nat → List String → Option (List SNode × List String)
  | _, 0, rest => some ([], rest)
  | 0, _ + 1, _ => none
  | f + 1, n + 1, rest => do
    let (t, rest) ← parseS f rest
    let (ts, rest) ← parseSs f n rest
    some (t :: ts, rest)
end

open Hyd in
def showH : Nat → HNode → String
  | 0, _ => "null"
  | _ + 1, .text s => "{\"text\": " ++ jstr s ++ "}"
  | f + 1, .el n cs => "{\"el\": " ++ jstr n ++ ", \"children\": " ++ jarr (cs.map (showH f)) ++ "}"
  | _ + 1, .comment d => "{\"comment\": " ++ jstr d ++ "}"
  | _ + 1, .crossing i => "{\"crossing\": " ++ toString i ++ "}"

def hydCase (toks : List String) : String :=
  match toks.head?.bind String.toNat? with
  | none => "{\"error\":\"bad tree\"}"
  | some n =>
    match parseSs toks.length n (toks.drop 1) with
    | some (ns, []) =>
      let c := Hyd.cliL ns 0
      -- markers: any two distinct texts; the result without markers does not depend on them
      let srv := Hyd.srvL "[" "]" ns
      let h := Hyd.hydrateRoot "[" "]" ns ([.comment "["] ++ srv ++ [.comment "]"])
      let ok := match h with
        | some (b, _, a, _) => b.isEmpty && a.isEmpty
        | none => false
      "{\"client\": " ++ jarr (c.1.map (showH 64)) ++ ", \"crossings\": " ++ toString c.2 ++
        ", \"hydrated\": " ++ toString ok ++ "}"
    | _ => "{\"error\":\"bad tree\"}"

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    let toks := (line.splitOn " ").filter (· ≠ "")
    let out := match toks with
      | "attrs" :: el :: sv :: cls => attrsCase el sv cls
      | "html" :: vs => htmlCase (vs.map fun v => if v = "-" then "" else v)
      | "events" :: rest => eventsCase rest
      | "hyd" :: rest => hydCase rest
      | [] => ""
      | _ => "{\"error\":\"unknown case\"}"
    if out ≠ "" then IO.println out
  return 0
