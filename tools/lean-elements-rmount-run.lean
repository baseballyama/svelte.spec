/-
  Front end of the model of sec-annex-d-elements-rmount for `tools/gen-lean-elements-rmount-tests.js`:
  `cd formal/lean && lake env lean --run ../../tools/lean-elements-rmount-run.lean < input.txt`.

  Each input line is `A B` followed by a fragment of the core language of SvelteRender in prefix
  form. `A` and `B` are the values (ASCII words) of the state variable `s` at the mount and after
  the update. Names, texts and expressions have no spaces:

  * `T text`: a static text run; `X expr`: a text run with one expression tag; `Y text expr`: a
    text followed by an expression tag;
  * `E name nAttrs (k v)* nChildren child*`: a regular element, where `v` is `s:text` (a static
    value) or `e:expr` (an expression, which may contain `:`);
  * `I cond nCons cons* nAlt alt*`: an `#if` block;
  * `L coll pat nBody body*`: an `#each` block without key, index or fallback.

  The fragment is mounted with `SvelteRender.mount` in the scope `s = A` and the tiny oracle,
  compiled to the template `tOfInstL`, and the program `mountList` runs on the reference store
  (`execRefX`) into a fragment `0` that already has one child, an element `pre` (node 1), with an
  `ok` outcome for each listener. The instances are then updated with `SvelteRender.update` in the
  scope `s = B`, and the derived update program `updTL` runs after the mount program
  (`mount_update_store_render`). The output is JSON with:

  * `store`, `client`: the tree of the fragment after the mount (`Store.view`), as `renderer.js`
    of the generated tests writes it (attributes sorted by name), and the fragment `pre` followed
    by the client model's DOM of `SvelteRender.render` in `s = A` through `aOfTreeL`, which
    `mount_store_render` proves equal;
  * `same`: whether the update keeps every node (`sameL`, the hypothesis of
    `mount_update_store_render`);
  * `store2`, `client2`: the same after the update program, and for `SvelteRender.render` in
    `s = B`, which `mount_update_store_render` proves equal up to the order of attributes (the
    JSON sorts them).
-/
import SvelteElements.RendererMount
import SvelteRender.Command

open SvelteCore SvelteRender SvelteElements SvelteElements.Ext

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
    pure (.each (js coll) (some (pat p)) none none body [], r)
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

def treeOf (B : XRef String) : String :=
  match B.1.view 100 0 with
  | some t => jtree t
  | none => "null"

def runLine (line : String) : String :=
  match (line.splitOn " ").filter (· ≠ "") with
  | a :: b :: rest =>
    match parseN.parseL rest with
    | some (ns, []) =>
      let P : SvelteRender.Prog := { snippets := [], comps := [] }
      let sc0 : Scope Tiny.TV := [("s", .val (.str a))]
      let sc1 : Scope Tiny.TV := [("s", .val (.str b))]
      match SvelteRender.mount P Tiny.ctx 0 64 [] sc0 ns, SvelteRender.render P Tiny.ctx 64 sc0 ns,
        SvelteRender.render P Tiny.ctx 64 sc1 ns with
      | .ok is, .ok trees, .ok trees1 =>
        match SvelteRender.update P Tiny.ctx 1 64 [] sc1 ns is with
        | .ok is' =>
          let ts := tOfInstL is
          let ts' := tOfInstL is'
          -- a fragment 0 with one child, the element `pre` (node 1); new nodes from 2 on
          let st0 : Store Nat String := (Store.empty.alloc 0 .fragment).alloc 1 (.element "pre" [])
          let B : XRef String := (st0.insertX 0 1 none, [])
          let τ : List (Out String Unit) := List.replicate (evNT.evNL ts) .ok
          let pre : ATree String := .elem "pre" [] []
          let same := sameL ts ts'
          let healthy := SvelteRender.Inst.healthyL is
          match execRefX (mountList 0 ts 2 (fun _ => .done)) B 2 τ,
            execRefX (mountList 0 ts 2 (fun _ => updTL ts ts' 2 .done)) B 2 τ with
          | some (B1, _, none, _), some (B2, _, none, _) =>
            "{\"store\":" ++ treeOf B1 ++ ",\"client\":" ++ jtree (.frag (pre :: aOfTreeL trees)) ++
              ",\"same\":" ++ (if same && healthy then "true" else "false") ++
              ",\"store2\":" ++ treeOf B2 ++ ",\"client2\":" ++ jtree (.frag (pre :: aOfTreeL trees1)) ++ "}"
          | _, _ => "{\"error\":\"program\"}"
        | _ => "{\"error\":\"update\"}"
      | _, _, _ => "{\"error\":\"mount\"}"
    | _ => "{\"error\":\"parse\"}"
  | _ => "{\"error\":\"parse\"}"

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  for line in input.splitOn "\n" do
    if (line.splitOn " ").any (· ≠ "") then IO.println (runLine line)
  return 0
