/-
  Annex D (SvelteStdlib, area "ext"): the subcommand `stdlib-ext` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-stdlib-ext). The input is an object whose `kind`
  selects the model:

  - `set-iter`: { elems: [n, ...], ops: [{ add: n } | { delete: n } | "clear" | { next: i } |
    "iter"] } → { yields, elems }: a `SvelteSet` with the elements, iterators created by "iter"
    (`values()`, numbered from 0 in order) and advanced by { next: i }, between writes
    (SvelteStdlib/ExtServer.lean). `yields` has, for each `next`, the element yielded or null when
    the iterator is done; `elems` the elements at the end.
  - `tostore-parent`: { g0, ops: ["sub" | "unsub" | { write: v } | "flush" | "destroyP" |
    "rerunP"] } → { log, model }: the log of `toStore(get)` called in an effect P that is destroyed
    or re-run by the operations (SvelteStdlib/ExtToStore.lean), and the log of the model without P
    (`trun`), which the theorem `tostore_outlives_parent` says are equal when the store is started
    only while P is alive.
-/
import SvelteCore.Command
import SvelteStdlib.FullCommand
import SvelteStdlib.ExtServer
import SvelteStdlib.ExtToStore
import SvelteStdlib.ExtURL

namespace SvelteStdlib.ExtCmd

open Lean SvelteStdlib.FullCmd

/-! ### set-iter -/

/-- The state of the `set-iter` kind: [[SetData]], the iterators and the yields so far. -/
structure IState where
  sd : SSet.Ext.SD Nat
  its : List SSet.Ext.It
  yields : List Json

def iterOp (σ : IState) (o : Json) : Except String IState := do
  match o with
  | .str "clear" => return { σ with sd := SSet.Ext.sdWrite σ.sd .clear }
  | .str "iter" => return { σ with its := σ.its ++ [SSet.Ext.It.new] }
  | _ =>
    match o.getObjVal? "add", o.getObjVal? "delete", o.getObjVal? "next" with
    | .ok k, _, _ => return { σ with sd := SSet.Ext.sdWrite σ.sd (.add (← nat k)) }
    | _, .ok k, _ => return { σ with sd := SSet.Ext.sdWrite σ.sd (.delete (← nat k)) }
    | _, _, .ok i =>
      let i ← nat i
      match σ.its[i]? with
      | none => throw s!"no iterator {i}"
      | some it =>
        let r := SSet.Ext.next σ.sd it
        return { σ with its := σ.its.set i r.2,
                        yields := σ.yields ++ [match r.1 with | some k => toJson k | none => Json.null] }
    | _, _, _ => throw s!"unknown operation {o.compress}"

def setIter (j : Json) : Except String Json := do
  let elems ← (← arr j "elems").mapM nat
  let sd : SSet.Ext.SD Nat := (elems.foldl SSet.Ext.bAdd []).map some
  let mut σ : IState := ⟨sd, [], []⟩
  for o in ← arr j "ops" do
    σ ← iterOp σ o
  return Json.mkObj [("yields", Json.arr σ.yields.toArray),
    ("elems", Json.arr ((SSet.Ext.compact σ.sd).map toJson).toArray)]

/-! ### tostore-parent -/

def tostoreParent (j : Json) : Except String Json := do
  let ops ← (← arr j "ops").mapM (fun o => match o with
    | .str "sub" => pure (FullStore.Ext.POp.t FullStore.TOp.sub)
    | .str "unsub" => pure (.t .unsub)
    | .str "flush" => pure (.t .flush)
    | .str "destroyP" => pure .destroyP
    | .str "rerunP" => pure .rerunP
    | _ => do return .t (.write (← nfield o "write")))
  let g0 ← nfield j "g0"
  return Json.mkObj [("log", tlog (FullStore.Ext.prun .spec (FullStore.Ext.pinit g0) ops).ts.log),
    ("model", tlog (FullStore.trun .spec (FullStore.tinit g0) (FullStore.Ext.onlyT ops)).log)]

def extCmd (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "set-iter" => setIter j
  | "tostore-parent" => tostoreParent j
  | k => throw s!"unknown kind {k}"

/-- The subcommand `stdlib-ext` (sec-annex-d-stdlib-ext). -/
def stdlibExt : SvelteCore.Command :=
  { name := "stdlib-ext",
    summary := "the models of SvelteStdlib/Ext*.lean: SvelteSet iterators over [[SetData]] and toStore with its parent effect",
    run := extCmd }

end SvelteStdlib.ExtCmd
