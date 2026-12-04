/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-handle): the
  command `async-row08-handle` of `svelte-model`.

  It reads the programs of `async-row08b` mode `nest` (sec-annex-d-async-row08b-tests), where each
  boundary has, instead of `handles`, the values of its properties `onerror` and `failed`
  (`"fn"`, `"snippet"`, `"undefined"`, `"null"`, `"false"`, `"0"`; default `"undefined"`). It runs
  the machine with the boundary tasks (`hstep`, Row08Handle.lean) with the ECMAScript values `PV`,
  negative outcomes as rejections and `transformError` the identity, together with the machine of
  `async-row08b` for its flags, and writes after mounting and after each input the observation of
  `nest`, the actions of the runtime of the input (`log`, as `["remove", B]`, `["onerror", B, v]`,
  `["throwOn", B, T]`, `["render", B, v]`, `["uncaught", v]`), the `failed` snippets of the DOM
  with their arguments (`snips`, from `domH`), `multiErr`: a boundary that failed in the input
  handles more than one expression whose committed outcome is a rejection (which error the boundary
  takes then depends on the order in which the runtime meets them; the model takes the first
  expression), and `lateHide`: the boundary task of a boundary that failed in the input does nothing
  only because a boundary that failed in a later round of the same input encloses it (step 3.a is
  modelled with the failed boundaries at the end of the input; sec-annex-d-async-row08c-not-proved).
  Values are integers; the theorems do not use this instance.
-/
import SvelteAsync.Row08Handle
import SvelteAsync.Row08bExe

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full SvelteAsync.Full.Conn

open SvelteCore
open SvelteAsync (Rid)
open Lean (Json)

/-! ## ECMAScript values of the properties -/

/-- The values that the generated tests give to `onerror` and `failed` (sec-svelte-boundary-client;
  sec-annex-d-async-row08-handle): undefined, null, `false`, `0`, a function, a snippet. -/
inductive PV where
  | undef | null | fls | zero | fn | snip
  deriving DecidableEq, Repr

/-- ToBoolean, "undefined or null" and IsCallable on these values (ECMA-262, ToBoolean,
  IsCallable: a function and a snippet are callable objects; sec-annex-d-async-row08-handle). -/
def pvJ : BJ PV :=
  ⟨fun v => match v with | .fn | .snip => true | _ => false,
   fun v => match v with | .undef | .null => true | _ => false,
   fun v => match v with | .fn | .snip => true | _ => false⟩

/-- The oracle of the executable satisfies the laws of ToBoolean, so the theorems that assume them
  are not vacuous (sec-annex-d-async-row08-handle). -/
theorem pvJ_lawful : pvJ.Lawful :=
  ⟨fun x => by cases x <;> decide, fun x => by cases x <;> decide⟩

/-- A value of a property from its JSON form (sec-annex-d-async-row08-handle). -/
def pvOfJson : Json → Except String PV
  | .null => pure .undef
  | .str "undefined" => pure .undef
  | .str "null" => pure .null
  | .str "false" => pure .fls
  | .str "0" => pure .zero
  | .str "fn" => pure .fn
  | .str "snippet" => pure .snip
  | v => .error s!"unknown property value {v.compress}"

/-! ## The machine of the executable -/

/-- The state (sec-annex-d-async-row08-handle): the machine of `async-row08b` for its flags, and the
  machine with the boundary tasks. -/
structure HX where
  x : YX
  h : HSt Int
  late : Bool := false

/-- The boundary task of a boundary that failed in the rounds `tr` with the errors `es` does
  nothing only because a boundary that failed in a later round of the same input encloses it
  (sec-boundaryhandleerrornow step 3.a; sec-annex-d-async-row08-handle). -/
def lateHide (A : App Int) (H : HP Int PV) (es : List (Nat × Int)) (tr : List (List Nat × St Int))
    (Fend : List Nat) : Bool :=
  es.any (fun p => p.1 != 0 && hidB H.bpar Fend (H.bpar p.1) &&
    tr.any (fun q => !(q.1.contains p.1) && (addFail A (H.fp A) q.1 q.2).contains p.1 &&
      !hidB H.bpar (addFail A (H.fp A) q.1 q.2) (H.bpar p.1)))

/-- One input of both machines (sec-annex-d-async-row08-handle); the second is `hstep`. -/
def hxstep (A : App Int) (H : HP Int PV) (s : HX) (e : Event Int) : HX :=
  let p := postE A (H.fp A) s.h.z (step A s.h.z.st e)
  { x := yxstep A (H.fp A) s.x e, h := hfinish H s.h p, late := s.late || lateHide A H p.2.1 p.2.2 p.1.failed }

theorem hxstep_h (A : App Int) (H : HP Int PV) (s : HX) (e : Event Int) : (hxstep A H s e).h = hstep A H s.h e := rfl

/-- Settle every started pending run with key `(j, req)`, as `yxsettleKey`
  (sec-annex-d-async-row08-handle). -/
def hxsettleKey (A : App Int) (H : HP Int PV) (s : HX) (j : Nat) (req v : Int) : HX :=
  let rids := ((livePending s.h.z.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun s r => hxstep A H s (.resolve r v)) s

/-- Apply an input, as `yxapply` (sec-annex-d-async-row08-handle). -/
def hxapply (A : App Int) (H : HP Int PV) (s : HX) : XInput → HX × Option (Nat × Int × Int)
  | .f (.update _ ws) => (hxstep A H s (.update s.h.z.st.clock ws), none)
  | .f (.resolveAll j req v) => (hxsettleKey A H s j req v, none)
  | .f (.pick k) =>
    let ps := zPending (H.fp A) s.h.z
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (hxsettleKey A H s j req (answerF j req), some (j, req, answerF j req))
    | none => (s, none)
  | .reject k =>
    let ps := zPending (H.fp A) s.h.z
    match ps[k % (max ps.length 1)]? with
    | some (j, req) =>
      let held := s.h.z.st.held.any (fun r => r.rid.expr == j && r.req == req && r.out.isNone)
      (hxsettleKey A H s j req (-answerF j req), some (j, req, if held then -answerF j req - 1000000000 else -answerF j req))
    | none => (s, none)

/-- An action of the runtime as JSON (sec-annex-d-async-row08-handle). -/
def hevJson : HEv Int → Json
  | .remove B => Json.arr #[Json.str "remove", nat B]
  | .onerror B v => Json.arr #[Json.str "onerror", nat B, int v]
  | .throwOn B T => Json.arr #[Json.str "throwOn", nat B, nat T]
  | .render B v => Json.arr #[Json.str "render", nat B, int v]
  | .uncaught v => Json.arr #[Json.str "uncaught", int v]

/-- A boundary that fails in the input handles more than one expression whose committed outcome is
  a rejection (sec-annex-d-async-row08-handle). -/
def multiErr (A : App Int) (H : HP Int PV) (h : HSt Int) (new : List (HEv Int)) : Bool :=
  new.any (fun e => match e with
    | .remove B => decide (((List.range A.nA).filter (fun j => decide ((H.fp A).eb j = B) &&
        match h.z.st.shown j with
        | some c => H.isRej c.val
        | none => false)).length > 1)
    | _ => false)

/-- The observation of `async-row08-handle` (sec-annex-d-async-row08-handle). -/
def hObs (A : App Int) (H : HP Int PV) (s : HX) (new : List (HEv Int)) : Json :=
  let snips := (domH A H s.h).filterMap (fun t => match t with
    | .snip B v => some (Json.arr #[nat B, match v with | some x => int x | none => .null])
    | _ => none)
  match nObs A H.bpar H.able s.x.y.f with
  | .obj kvs => Json.obj (((((kvs.insert "log" (.arr (new.map hevJson).toArray)).insert "snips" (.arr snips.toArray)).insert
      "multiErr" (.bool (multiErr A H s.h new))).insert "agree" (.bool (decide (s.h.z.failed = s.x.y.f.failed)))).insert
      "lateHide" (.bool s.late))
  | o => o

/-- `async-row08-handle` on one program (sec-annex-d-async-row08-handle). -/
def runHandle (A : App Int) (H : HP Int PV) (inputs : List XInput) : Json :=
  let P := H.fp A
  let p0 := postE A P ⟨init A, [], []⟩ (init A)
  let s0 : HX := { x := { y := yinit A P (Dc Rid String) (strErr.newError "") (wd0 Rid String) }, h := hinit A H,
                   late := lateHide A H p0.2.1 p0.2.2 p0.1.failed }
  let (_, obs) := inputs.foldl (fun (acc : HX × List Json) i =>
      let n0 := acc.1.h.log.length
      let (s, picked) := hxapply A H { acc.1 with x := { acc.1.x with ovl := false, mv := false }, late := false } i
      let new := s.h.log.drop n0
      let o := match hObs A H s new, picked with
        | .obj kvs, some (j, req, v) =>
          Json.obj (((kvs.insert "resolved" (Json.arr #[nat j, int req, int v])).insert "asyncOverlapPre" (.bool s.x.ovl)).insert
            "mergeView" (.bool s.x.mv))
        | .obj kvs, none => Json.obj ((kvs.insert "asyncOverlapPre" (.bool s.x.ovl)).insert "mergeView" (.bool s.x.mv))
        | o, _ => o
      (s, acc.2 ++ [o])) (s0, [])
  Json.mkObj [("nestOk", .bool (TmplNest A H.bpar [] A.tmpl)), ("mount", hObs A H s0 s0.h.log), ("steps", .arr obs.toArray)]

/-! ## The command -/

/-- `svelte-model async-row08-handle` on one program (sec-annex-d-async-row08-handle). -/
def runRow08Handle (j : Json) : Except String Json := do
  let A ← extAppOfJson j
  let inputsJ ← match j.getObjValD "inputs" with
    | .null => pure #[]
    | v => v.getArr?
  let inputs ← (List.range inputsJ.size).mapM (fun n => xinputOfJson n inputsJ[n]!)
  let bsJ ← match j.getObjValD "boundaries" with
    | .null => pure #[]
    | v => v.getArr?
  let pars ← bsJ.toList.mapM (fun b => match b.getObjValD "parent" with
    | .null => pure 0
    | v => v.getNat?)
  let ons ← bsJ.toList.mapM (fun b => pvOfJson (b.getObjValD "onerror"))
  let fls ← bsJ.toList.mapM (fun b => pvOfJson (b.getObjValD "failed"))
  let H : HP Int PV :=
    { isRej := fun v => decide (v < 0), bpar := fun B => pars.getD B 0, J := pvJ,
      onerror := fun B => ons.getD B .undef, failed := fun B => fls.getD B .undef, tf := id }
  return runHandle A H inputs

/-- `runRow08Handle` on an object or on each object of an array (sec-annex-d-async-row08-handle). -/
def runRow08HandleMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runRow08Handle)
  | _ => runRow08Handle j

/-- The command of the model of the boundary tasks (sec-annex-d-core-executable,
  sec-annex-d-async-row08-handle). -/
def row08HandleCommands : List Command :=
  [{ name := "async-row08-handle",
     summary := "the boundary tasks: onerror, the failed snippet and its argument, errors thrown out of the flush, on the programs of async-row08b (sec-annex-d-async-row08-handle)",
     run := runRow08HandleMany }]

end SvelteAsync.Full.Row08
