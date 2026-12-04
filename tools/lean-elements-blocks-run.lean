/-
  Front end of the model of sec-annex-d-elements-rblocks for `tools/gen-lean-elements-blocks-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-elements-blocks-run.lean < input.txt`.

  Each input line is `n s0 s1 … s(n-1)` followed by a fragment of the core language of
  SvelteRender in prefix form. `s0 … s(n-1)` are the values (ASCII words) of the state variable
  `s` at the mount and after each update. Names, texts and expressions have no spaces:

  * `T text`: a static text run; `X expr`: a text run with one expression tag; `Y text expr`: a
    text followed by an expression tag;
  * `E name nAttrs (k v)* nChildren child*`: a regular element, where `v` is `s:text` (a static
    value) or `e:expr` (an expression, which may contain `:`);
  * `I cond nCons cons* nAlt alt*`: an `#if` block;
  * `L coll pat nBody body* nFb fb*`: an `#each` block without key, with a fallback;
  * `K coll pat key nBody body*`: a keyed `#each` block;
  * `Q expr nBody body*`: a `#key` block.

  The programs run with `execA`, `execRefX` on an array of records, which computes what `execRefX`
  computes (`execA_sound`, `SvelteElements/RendererBlocksArray.lean`).

  The fragment is mounted with `SvelteRender.mount` (generation 0) in the scope `s = s0` and the
  tiny oracle, and updated with `SvelteRender.update` (generations 1, 2, …) in the scopes
  `s = s1`, …. On the reference store, a fragment `0` that already has one child, an element `pre`
  (node 1), receives the mount program of the first instances (`mountList` of
  `stripL (iOfInstL is0)`), then the update program `updL` of each following instances from the
  layout that the previous program left (the steps of `runProg`, `run_client_store`). Each
  listener has an `ok` outcome. The output is JSON: `steps`, one entry per state, with

  * `store`: the tree of the fragment (`Store.view`), attributes sorted by name;
  * `client`: the fragment `pre` followed by `aOfTreeL` of `SvelteRender.render` in that state
    (`run_update_store_render` proves it equal to `store` up to the order of attributes);
  * `keep` (updates only): for each text or element node of the fragment in document order, the
    index of the same store node in the document order of the previous step, or -1 for a store
    node that the update created;
  * `fresh` (updates only): for each node in the same order, whether its client identity has the
    generation of the update (a node that `SvelteRender.update` created; `upd_keeps` and
    `run_update_keeps` prove that such a node is a new store node and that every other node keeps
    its store node);
  * `reqs`: the requirements that the step exercises, read from the client model's instances
    before and after the step (`evsL`): a kept text whose data changes, a kept element whose
    attributes change, an `#if` that keeps or switches its branch, an unkeyed `#each` that keeps,
    adds or removes positions, a keyed `#each` that reuses, inserts, removes or reorders items, the
    fallback of an `#each` shown or removed, a `#key` whose key stays or changes. Blocks inside
    content that the step creates are not counted.
-/
import SvelteElements.RendererBlocksRun
import SvelteElements.RendererBlocksArray
import SvelteRender.Command

open SvelteCore SvelteRender SvelteElements SvelteElements.Ext SvelteElements.Ext.Blk

def js (t : String) : Js := { kind := .expression, span := ⟨0, 0⟩, text := t }
def pat (t : String) : Js := { kind := .pattern, span := ⟨0, 0⟩, text := t }

partial def parseN : List String → Option (RNode × List String)
  | "T" :: t :: r => some (.text [.text t], r)
  | "X" :: e :: r => some (.text [.expr (js e)], r)
  | "Y" :: t :: e :: r => some (.text [.text t, .expr (js e)], r)
  | "E" :: name :: na :: r => do
    let na ← na.toNat?
    let (as, r) ← (List.range na).foldlM (fun (acc : List RAttr × List String) _ =>
      match acc.2 with
      | k :: v :: r =>
        match v.splitOn ":" with
        | ["s", t] => some (acc.1 ++ [.attr k (.text t)], r)
        | "e" :: t => some (acc.1 ++ [.attr k (.expr (js (":".intercalate t)))], r)
        | _ => none
      | _ => none) ([], r)
    let (cs, r) ← parseL r
    pure (.element .html name as cs, r)
  | "I" :: c :: r => do
    let (cs, r) ← parseL r
    let (as, r) ← parseL r
    pure (.ifb (js c) cs as, r)
  | "L" :: coll :: p :: r => do
    let (body, r) ← parseL r
    let (fb, r) ← parseL r
    pure (.each (js coll) (some (pat p)) none none body fb, r)
  | "K" :: coll :: p :: key :: r => do
    let (body, r) ← parseL r
    pure (.each (js coll) (some (pat p)) none (some (js key)) body [], r)
  | "Q" :: e :: r => do
    let (body, r) ← parseL r
    pure (.key (js e) body, r)
  | _ => none
where
  parseL : List String → Option (List RNode × List String)
    | n :: r => do
      let n ← n.toNat?
      (List.range n).foldlM (fun (acc : List RNode × List String) _ => do
        let (x, r) ← parseN acc.2
        pure (acc.1 ++ [x], r)) ([], r)
    | [] => none

def jstr (s : String) : String :=
  "\"" ++ (s.toList.map (fun c => if c = '"' then "\\\"" else if c = '\\' then "\\\\" else c.toString)).foldl (· ++ ·) "" ++ "\""

def sortAttrs (as : List (String × String)) : List (String × String) :=
  as.mergeSort (fun a b => decide (a.1 ≤ b.1))

partial def jtree : ATree String → String
  | .text s => "{\"text\":" ++ jstr s ++ "}"
  | .comment _ => "null"
  | .frag cs => "{\"frag\":[" ++ ",".intercalate (cs.map jtree) ++ "]}"
  | .elem n as cs =>
    "{\"el\":" ++ jstr n ++ ",\"attrs\":[" ++
      ",".intercalate ((sortAttrs as).map fun (k, v) => "[" ++ jstr k ++ "," ++ jstr v ++ "]") ++
      "],\"children\":[" ++ ",".intercalate (cs.map jtree) ++ "]}"

def treeOf (st : Store Nat String) : String :=
  match st.view 200 0 with
  | some t => jtree t
  | none => "null"

/-- The text and element nodes under `x`, in document order. -/
partial def docOrder (st : Store Nat String) (x : Nat) : List Nat :=
  match st x with
  | some r => r.children.flatMap (fun c => c :: docOrder st c)
  | none => []

/-- The identity of each store node of a layout. -/
def idMap (pns : List PN) : List (Nat × SvelteRender.NodeId) := (idPosL pns).map (fun q => (q.2, q.1))

def jlist (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"

/-! ## The requirements that a step exercises -/

/-- Whether an instance shows the fallback of an `#each` block somewhere (each.fallback). -/
partial def showsFb : SvelteRender.Inst Tiny.TV → Bool
  | .each items fbOn fb => (fbOn && true) || items.any showsFb || fb.any showsFb
  | .elem _ _ _ _ cs | .ifb _ cs | .item _ cs | .key _ cs | .await _ cs | .call _ cs | .comp cs
  | .dyn _ cs | .boundary _ cs => cs.any showsFb
  | _ => false

def svz (a b : Tiny.TV) : Bool := Tiny.ctx.sameValueZero a b

def itemKey : SvelteRender.Inst Tiny.TV → Option Tiny.TV
  | .item k _ => some k
  | _ => none

def itemContent : SvelteRender.Inst Tiny.TV → List (SvelteRender.Inst Tiny.TV)
  | .item _ c => c
  | _ => []

def sortedAsc : List Nat → Bool
  | a :: b :: r => a < b && sortedAsc (b :: r)
  | _ => true

mutual
/-- The requirements that an update of the instance `x0` of node `n` to `x` exercises
    (sec-annex-d-elements-rblocks); content that the update creates is not visited. -/
partial def evsN : RNode → SvelteRender.Inst Tiny.TV → SvelteRender.Inst Tiny.TV → List String
  | .text _, .text _ s0, .text _ s =>
    if s0 ≠ s then ["markup.expression-tag.update", "renderer.tree.text-update"] else []
  | .element _ _ _ cs, .elem _ _ _ d0 k0, .elem _ _ _ d k =>
    (if d0.attrs ≠ d.attrs then ["renderer.attr.update"] else []) ++ evsL cs k0 k
  | .ifb _ c a, .ifb b0 k0, .ifb b k =>
    if b0 = b then "if.update.same-branch" :: evsL (if b then c else a) k0 k else ["if.update.switch"]
  | .each _ _ _ key body fb, .each items0 fbOn0 fb0, .each items fbOn fbI =>
    let fbE := (if fbOn0 && fbOn then evsL fb fb0 fbI else []) ++
      (if fbOn0 && !fbOn then ["each.fallback"] else [])
    match key with
    | none =>
      let m := min items0.length items.length
      fbE ++ (if m > 0 then ["each.unkeyed.positional"] else []) ++
        (if items.length > items0.length then ["each.unkeyed.grow"] else []) ++
        (if items.length < items0.length then ["each.unkeyed.shrink"] else []) ++
        ((items0.zip items).take m).flatMap (fun (a, b) => evsL body (itemContent a) (itemContent b))
    | some _ =>
      let old := items0.filterMap (fun x => (itemKey x).map (fun k => (k, itemContent x)))
      let idxOld (k : Tiny.TV) : Option Nat := old.findIdx? (fun q => svz q.1 k)
      let kept := items.filterMap (fun x => (itemKey x).bind idxOld)
      let reuse := items.flatMap (fun x =>
        match itemKey x with
        | some k => match old.find? (fun q => svz q.1 k) with
          | some q => "each.keyed.reuse" :: evsL body q.2 (itemContent x)
          | none => ["each.keyed.insert"]
        | none => [])
      let removed := old.any (fun q => !(items.any (fun x => match itemKey x with
        | some k => svz q.1 k
        | none => false)))
      fbE ++ reuse ++ (if removed then ["each.keyed.remove"] else []) ++
        (if items.length > 0 then ["each.keyed.order"] else []) ++
        (if !(sortedAsc kept) then ["renderer.construct.keyed-each"] else [])
  | .key _ body, .key k0 c0, .key k c =>
    if svz k0 k then "key.same" :: evsL body c0 c else ["key.change"]
  | _, _, _ => []

/-- `evsN` for the nodes of a fragment and their instances, in order. -/
partial def evsL : List RNode → List (SvelteRender.Inst Tiny.TV) → List (SvelteRender.Inst Tiny.TV) → List String
  | n :: ns, x0 :: xs0, x :: xs => evsN n x0 x ++ evsL ns xs0 xs
  | _, _, _ => []
end

def dedup (xs : List String) : List String := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def jreqs (xs : List String) : String := jlist ((dedup xs).map jstr)

/-! ## The store as an array

The programs run with `execA` on the array store `AStore` of `SvelteElements/RendererBlocksArray.lean`:
`execRefX` on the model's function stores, evaluated by `lean --run`, takes time exponential in the
number of operations. `execA_sound` proves that when `execA` completes, `execRefX` completes on the
store that the array stands for and leaves the store that the resulting array stands for
(`AStore.toStore`), on which the trees are read with `Store.view`. -/

def runLine (line : String) : String :=
  match (line.splitOn " ").filter (· ≠ "") with
  | n :: rest =>
    match n.toNat? with
    | none => "{\"error\":\"parse\"}"
    | some n =>
      let states := rest.take n
      match parseN.parseL (rest.drop n) with
      | some (ns, []) =>
        let P : SvelteRender.Prog := { snippets := [], comps := [] }
        let scOf (s : String) : Scope Tiny.TV := [("s", .val (.str s))]
        match states with
        | [] => "{\"error\":\"parse\"}"
        | s0 :: more =>
          match SvelteRender.mount P Tiny.ctx 0 64 [] (scOf s0) ns, SvelteRender.render P Tiny.ctx 64 (scOf s0) ns with
          | .ok is0, .ok trees0 =>
            let st0 : AStore := ((⟨#[]⟩ : AStore).alloc 0 .fragment).alloc 1 (.element "pre" [])
            let B : AStore × List (Reg Nat) := (st0.insertX 0 1 none, [])
            let first := iOfInstL is0
            let τ : List (Out String Unit) := List.replicate (evNT.evNL (stripL first)) .ok
            match execA (mountList 0 (stripL first) 2 (fun _ => .done)) B 2 τ with
            | some (B1, _) =>
              let pre : ATree String := .elem "pre" [] []
              let step0 := "{\"store\":" ++ treeOf B1.toStore ++ ",\"client\":" ++ jtree (.frag (pre :: aOfTreeL trees0)) ++
                ",\"reqs\":" ++ jreqs (if is0.any showsFb then ["each.fallback"] else []) ++ "}"
              let init := (some (B1, pnOfL first 2, 2 + sizeL (stripL first), is0, [step0]) :
                Option (AStore × List PN × Nat × List (SvelteRender.Inst Tiny.TV) × List String))
              let res := (more.zip (List.range more.length)).foldl (fun acc (s, i) =>
                match acc with
                | none => none
                | some (B, pns, len, is, out) =>
                  if !(SvelteRender.Inst.healthyL is) then none else
                  match SvelteRender.update P Tiny.ctx (i + 1) 64 [] (scOf s) ns is,
                    SvelteRender.render P Tiny.ctx 64 (scOf s) ns with
                  | .ok is', .ok trees =>
                    let news := iOfInstL is'
                    let τ : List (Out String Unit) := List.replicate (evL pns news) .ok
                    match execA (updL 0 pns news len (fun _ => .done)) (B, []) len τ with
                    | some (B', _) =>
                      let r := resL pns news len
                      let before := docOrder B.toStore 0
                      let after := docOrder B'.toStore 0
                      let ids := idMap r.1
                      let keep := after.map (fun y => match before.idxOf? y with
                        | some j => toString j
                        | none => "-1")
                      let fresh := after.map (fun y => match ids.lookup y with
                        | some id => if id.1 = i + 1 then "true" else "false"
                        | none => "false")
                      let step := "{\"store\":" ++ treeOf B'.toStore ++ ",\"client\":" ++
                        jtree (.frag (pre :: aOfTreeL trees)) ++ ",\"keep\":" ++ jlist keep ++
                        ",\"fresh\":" ++ jlist fresh ++ ",\"reqs\":" ++
                        jreqs (evsL ns is is' ++ (if is'.any showsFb then ["each.fallback"] else [])) ++ "}"
                      some (B', r.1, r.2, is', out ++ [step])
                    | _ => none
                  | _, _ => none) init
              match res with
              | some (_, _, _, _, out) => "{\"steps\":" ++ jlist out ++ "}"
              | none => "{\"error\":\"update\"}"
            | _ => "{\"error\":\"program\"}"
          | _, _ => "{\"error\":\"mount\"}"
      | _ => "{\"error\":\"parse\"}"
  | _ => "{\"error\":\"parse\"}"

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    if (line.splitOn " ").any (· ≠ "") then IO.println (runLine line)
  return 0
