/-
  Annex D.12 (SvelteElements), area "ce-int": the subcommand `elements-ce-int` of `svelte-model`
  (sec-annex-d-core-executable), which runs the models of `CEIntHost.lean`, `CEIntDoc.lean` and
  `CEIntDispatch.lean` for the generated tests (sec-annex-d-elements-ce-int). Input: one object with a
  field `mode`:

    { "mode": "doc", "classes": [{ "css": true }],
      "hosts": [{ "cls": 0, "shadow": "none", "in": 1 }],   -- "in": inserted in the shadow root of host 1
      "ops": [{ "op": "connect" | "disconnect", "host": 0 } | { "op": "settle" | "flushSync" | "observe" }] }
      -- writes, for each `observe`, the classes of the style elements of the document's `head`
      -- in document order (`styleSeq`) and, for each host, the number of style elements in its
      -- shadow root and their classes in order (null without one)
    { "mode": "recreate", "slots": ["default", "a"],
      "ops": [{ "op": "connect" | "disconnect" | "settle" | "observe" }
             | { "op": "append", "child": { "slot": "a" | null } | "text" | "comment" }
             | { "op": "removeChild", "k": 0 }
             | { "op": "setAttr", "name": "children", "value": "x" } | { "op": "removeAttr", "name": "children" }] }
      -- writes, for each `observe`, `$$slots` of the instance (sorted, `cstep`), or null without one
    { "mode": "nested", "trees": [[1, 2], [3]], "inner": [4], "composed": true, "bubbles": false,
      "listeners": [[<node>, "t", 7, true]], "acts": [[7, "stop"]], "type": "t" }
      -- <node>: {"anc": [lvl, k]} | {"host": j} | "tgt"; writes the listeners called, in order

  Scheduling of `doc`: the microtasks of all elements run in the order they were queued (one queue
  for the document), and `flushSync` flushes the elements in the order their instances were
  created. This scheduling is part of the executable only; the theorems of `CEIntDoc.lean` hold for
  every interleaving of the operations of the elements.

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ce-int).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteElements.Command
import SvelteElements.ExtCommand
import SvelteElements.CEIntDispatch

namespace SvelteElements.CEInt.Cmd

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.CEInt SvelteElements.Concrete
open SvelteElements.Cmd (optStr optBool arrField)
open SvelteElements.Ext.Cmd (parseShadow parseChild)

/-- The component of the generated classes: no props (sec-annex-d-elements-ce-int). -/
def comp0 : Comp Val := { defs := [], declared := [], fallback := fun _ => none }

/-- The state of the executable for `doc`: the document, the queue of microtasks of the document
    (the index of the element of each pending microtask), and the elements with an instance in
    the order of creation. -/
structure DState where
  d : Doc Val
  mq : List Nat
  born : List Nat

def qlen (d : Doc Val) (i : Nat) : Nat := ((d.hosts[i]?).map (·.2.h.queue.length)).getD 0

def hasInst (d : Doc Val) (i : Nat) : Bool := ((d.hosts[i]?).map (·.2.h.inst.isSome)).getD false

/-- Remove the entries of element `i` of the document queue whose task in the element's queue
    `q` is a flush (they are cancelled by `flushSync`, sec-flush). -/
def dropFlush (i : Nat) : List Nat → List Task → List Nat
  | [], _ => []
  | j :: mq, q =>
    if j = i then
      match q with
      | t :: q' => if t = .flush then dropFlush i mq q' else j :: dropFlush i mq q'
      | [] => j :: dropFlush i mq []
    else j :: dropFlush i mq q

def step1 (cls : Nat → Cls Val) (s : DState) (i : Nat) (op : XOp Val) (popped : Bool) :
    Except String DState := do
  let n := s.d.hosts.length
  let d' ← match dstep cls s.d i op with
    | .ok d' => pure d'
    | .error e => throw ("exception " ++ e.show)
  -- the element of the operation first, then the others: an insertion or a removal queues the
  -- microtasks of the element and then those of the elements inside it (`dstep`)
  let order := i :: (List.range n).filter (· != i)
  let mq := order.foldl (fun mq k =>
    let base := if popped && k == i then qlen s.d k - 1 else qlen s.d k
    mq ++ List.replicate (qlen d' k - base) k) s.mq
  let born := order.foldl (fun b k =>
    if !hasInst s.d k && hasInst d' k then b ++ [k]
    else if hasInst s.d k && !hasInst d' k then b.erase k else b) s.born
  pure { d := d', mq, born }

def settleD (cls : Nat → Cls Val) : Nat → DState → Except String DState
  | 0, s => pure s
  | k + 1, s =>
    match s.mq with
    | [] => pure s
    | i :: rest => do
      let s' ← step1 cls { s with mq := rest } i .microtask true
      settleD cls k s'

def flushAll (cls : Nat → Cls Val) (s : DState) : Except String DState := do
  let order := s.born ++ ((List.range s.d.hosts.length).filter fun i => !s.born.contains i)
  order.foldlM (fun s i => do
    let q := ((s.d.hosts[i]?).map (·.2.h.queue)).getD []
    let nflush := (q.filter (· == .flush)).length
    let s1 := { s with mq := dropFlush i s.mq q }
    let before := qlen s.d i
    let s2 ← step1 cls s1 i .flushSync false
    -- the flush tasks were removed from the element's queue by flushSync
    let extra := qlen s2.d i + nflush - before
    pure { s2 with mq := s1.mq ++ List.replicate extra i }) s

def runDoc (j : Json) : Except String Json := do
  let classes ← (arrField j "classes").mapM fun c => do
    return ({ C := comp0, O := oracle, tpl := [], css := optBool c "css" } : Cls Val)
  let cls : Nat → Cls Val := fun k => classes.getD k { C := comp0, O := oracle, tpl := [], css := false }
  let hosts ← (arrField j "hosts").mapM fun h => do
    let c : Root := match h.getObjValAs? Nat "in" with
      | .ok p => .own p
      | .error _ => .doc
    return ((← h.getObjValAs? Nat "cls"), (← parseShadow (← h.getObjValAs? String "shadow")), c)
  let d0 : Doc Val := Doc.new hosts
  let σ := sig d0
  let rec go (s : DState) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      match (← o.getObjValAs? String "op") with
      | "connect" => go (← step1 cls s (← o.getObjValAs? Nat "host") .connect false) os
      | "disconnect" => go (← step1 cls s (← o.getObjValAs? Nat "host") .disconnect false) os
      | "settle" => go (← settleD cls (4 * s.mq.length + 8) s) os
      | "flushSync" => go (← flushAll cls s) os
      | "observe" =>
        let head := Json.arr ((styleSeq σ .doc s.d.log).map fun (k : Nat) => Json.num (k : JsonNumber)).toArray
        let own := Json.arr ((List.range s.d.hosts.length).map fun i =>
          match s.d.hosts[i]? with
          | some (_, xs) => if xs.shadow.isSome then Json.num ((styleSeq σ (.own i) s.d.log).length : JsonNumber)
            else Json.null
          | none => Json.null).toArray
        let ownSeq := Json.arr ((List.range s.d.hosts.length).map fun i =>
          match s.d.hosts[i]? with
          | some (_, xs) => if xs.shadow.isSome then
              Json.arr ((styleSeq σ (.own i) s.d.log).map fun (k : Nat) => Json.num (k : JsonNumber)).toArray
            else Json.null
          | none => Json.null).toArray
        let inst := Json.arr ((List.range s.d.hosts.length).map fun i => Json.bool (hasInst s.d i)).toArray
        return Json.mkObj [("head", head), ("own", own), ("ownSeq", ownSeq), ("instances", inst)] :: (← go s os)
      | other => throw s!"unknown op {other}"
  let out ← go { d := d0, mq := [], born := [] } (arrField j "ops")
  return Json.mkObj [("results", Json.arr out.toArray)]

/-- The state of the executable for `recreate`: the composed host, the entry `children` of [[Data]]
    (`cstep`) and the observation of the last creation. -/
structure RState where
  xs : XHost Val
  S : Option ChildrenVal
  last : Option CObs

def rstep (tpl : List SlotEl) (st : RState) (op : XOp Val) : Except String RState :=
  match cstep comp0 oracle tpl false st.xs st.S op with
  | .ok (xs', S', o) => .ok { xs := xs', S := S', last := o.orElse fun _ => st.last }
  | .error e => .error ("exception " ++ e.show)

def rsettle (tpl : List SlotEl) : Nat → RState → Except String RState
  | 0, st => pure st
  | k + 1, st =>
    if st.xs.h.queue.isEmpty then pure st
    else do rsettle tpl k (← rstep tpl st .microtask)

def runRecreate (j : Json) : Except String Json := do
  let names ← (arrField j "slots").mapM fun s => s.getStr?
  let tpl : List SlotEl := names.map fun n => { name := n, fallback := [] }
  let rec go (st : RState) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      match (← o.getObjValAs? String "op") with
      | "connect" => go (← rstep tpl st .connect) os
      | "disconnect" => go (← rstep tpl st .disconnect) os
      | "settle" => go (← rsettle tpl (2 * st.xs.h.queue.length + 4) st) os
      | "append" => go (← rstep tpl st (.append (← parseChild (← o.getObjVal? "child")))) os
      | "removeChild" => go (← rstep tpl st (.removeChild (← o.getObjValAs? Nat "k"))) os
      | "setAttr" =>
        go (← rstep tpl st (.setAttribute (← o.getObjValAs? String "name") (← o.getObjValAs? String "value"))) os
      | "removeAttr" => go (← rstep tpl st (.removeAttribute (← o.getObjValAs? String "name"))) os
      | "observe" =>
        let r := match st.xs.h.inst, st.last with
          | some _, some c =>
            Json.arr (c.slots.eraseDups.mergeSort (fun a b => decide (a ≤ b)) |>.map Json.str).toArray
          | _, _ => Json.null
        return r :: (← go st os)
      | other => throw s!"unknown op {other}"
  let out ← go { xs := XHost.new .absent false, S := none, last := none } (arrField j "ops")
  return Json.mkObj [("results", Json.arr out.toArray)]

def parseNode (j : Json) : Except String NNode :=
  match j with
  | .str "tgt" => pure .tgt
  | _ =>
    match j.getObjVal? "host" with
    | .ok h => do return .host (← h.getNat?)
    | .error _ => do
      match (← j.getObjVal? "anc") with
      | .arr #[a, b] => return .anc (← a.getNat?) (← b.getNat?)
      | _ => throw "bad node"

def nodeJson : NNode → Json
  | .tgt => Json.str "tgt"
  | .host j => Json.mkObj [("host", Json.num (j : JsonNumber))]
  | .anc l k => Json.mkObj [("anc", Json.arr #[Json.num (l : JsonNumber), Json.num (k : JsonNumber)])]

def runNested (j : Json) : Except String Json := do
  let trees ← (arrField j "trees").mapM fun t => (match t with
    | .arr a => a.toList.mapM fun x => x.getNat?
    | _ => throw "bad tree")
  let inner ← (arrField j "inner").mapM fun x => x.getNat?
  let ls ← (arrField j "listeners").mapM fun l => do
    match l with
    | .arr #[n, t, i, c] => return ((← parseNode n), (← t.getStr?), (← i.getNat?), (← c.getBool?))
    | _ => throw "bad listener"
  let acts ← (arrField j "acts").mapM fun a => do
    match a with
    | .arr #[i, s] =>
      let act ← match (← s.getStr?) with
        | "stop" => pure Act.stop
        | "imm" => pure Act.imm
        | _ => pure Act.none
      return ((← i.getNat?), act)
    | _ => throw "bad act"
  let L : NNode → List (String × Nat × Bool) := fun n =>
    (ls.filter (·.1 == n)).map fun x => (x.2.1, x.2.2.1, x.2.2.2)
  let act : Nat → Act := fun i => (acts.lookup i).getD .none
  let t ← j.getObjValAs? String "type"
  let calls := dispatchS L act t (optBool j "bubbles") (nestPath trees inner (optBool j "composed"))
  return Json.mkObj [("calls", Json.arr (calls.map fun c => Json.arr #[nodeJson c.1, Json.num (c.2 : JsonNumber)]).toArray)]

/-- `svelte-model elements-ce-int` (sec-annex-d-elements-ce-int). -/
def elementsCeInt : SvelteCore.Command where
  name := "elements-ce-int"
  summary := "several custom element hosts in a document with their style elements; $$slots across re-creations; DOM events through nested hosts with stopPropagation (modes doc, recreate, nested), sec-annex-d-elements-ce-int"
  run j := match j.getObjVal? "mode" with
    | .ok (.str "doc") => runDoc j
    | .ok (.str "recreate") => runRecreate j
    | .ok (.str "nested") => runNested j
    | _ => .error "unknown mode"

end SvelteElements.CEInt.Cmd
