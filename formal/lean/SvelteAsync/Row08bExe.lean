/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-nest,
  sec-annex-d-async-row08-destroy): the command `async-row08b` of `svelte-model`.

  `async-row08b` reads the programs of `async-row08` mode `fail` (sec-annex-d-async-row08-tests), with
  a field `mode`:
  * `"nest"`: the machine with failed boundaries (`zstep`) with the parameters of the template
    (`nestFP`: the innermost enclosing boundary that handles errors handles them, a boundary handling
    errors unless its field `handles` is `false` (svelte-boundary.able), and a failed boundary other
    than the root destroys the expressions whose nearest boundary it encloses, the parents being the
    `parent` fields of the boundaries). It also writes `mergeView` (an input without a commit changed the view of a
    batch that stays open, by a merge into a batch included in it, so that a run of the batch read a
    signal whose value its view no longer has), `uncaught` (the root has failed: an error was
    thrown out of the flush, async.error.no-boundary, where the model stops following the
    specification) and `destroyed` (the expressions inside a failed boundary). It writes the observation of `fail` (`zObs`), `asyncOverlap` also before the
    settlement of each input (`asyncOverlapPre`, as `async-row08` mode `merge`), whether a run of an
    open batch read a derived with a value other than its committed value (`sharedDer`), whether the template places every
    boundary under its parent (`nestOk`, `TmplNest`), the marks that `domN` shows (`marks`, as
    `["aw", j]` and `["fl", B]`) and whether they are the visible marks of the template (`marksOk`,
    true by `row08_nest_dom` when `nestOk` holds; written as a check of the executable).
  * `"destroy"`: the same machine with the world of signals `Dc` (`ystep`, Row08Destroy.lean) and the
    reason `"Error"` (`strErr`). After each input, for every new evaluation that requested a signal,
    user code makes `AbortSignal.any([signal])` (`dep`). It writes the observation of `fail` and
    `sigs`, for every evaluation that requested a signal, as `[expression, request, signal aborted,
    dep aborted, destroyed]`.
  Values are integers; the theorems do not use this instance.
-/
import SvelteAsync.Row08Exe
import SvelteAsync.Row08Nest
import SvelteAsync.Row08Destroy
import SvelteAsync.FullExamples

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full SvelteAsync.Full.Conn

open SvelteCore
open SvelteAsync (Rid)
open Lean (Json)

/-! ## Non-vacuity of the hypotheses -/

/-- An ECMAScript in which every value of `new Error(message)` is the string `"Error"`, and the
  `Error` objects are that string (sec-annex-d-async-row08-destroy): it satisfies the law of `Error`,
  so `row08_destroy_reason_error` is not vacuous; the executable uses it. -/
def strErr : ErrO String := ⟨fun _ => "Error", fun r => r = "Error"⟩

theorem strErr_lawful : strErr.Lawful := fun _ => rfl

/-- The parents of the boundaries of `Examples.nested` (sec-annex-d-async-row08-nest). -/
def nestedPar (B : Nat) : Nat := if B == 2 then 1 else 0

theorem nestedPar_lt : ∀ B, B ≠ 0 → nestedPar B < B := by
  intro B hB
  unfold nestedPar
  by_cases h : B = 2
  · subst h; decide
  · simp only [beq_iff_eq, h, ↓reduceIte]; omega

/-- `Examples.nested` (two nested boundaries with `pending` snippets) satisfies `NestWF`
  (sec-annex-d-async-row08-nest), so `row08_nest_dom` is not vacuous for its nesting. -/
theorem nested_nestWF : NestWF Examples.nested nestedPar where
  bpar_lt := nestedPar_lt
  tmpl := by decide
  reads j := by
    show (Examples.ex (.src 0)).Reads _
    simp [Examples.ex, FExpr.prog, KProg.Reads]

/-- `Examples.nested` where the await expressions of the two nested boundaries read the async signal
  of the expression before them, whose nearest boundary encloses their own
  (sec-async-derived-runtime; sec-annex-d-async-row08-nest). -/
def nestedAsy : App Int :=
  { Examples.nested with
    req := fun j => if j = 1 then Examples.ex (.add (.asy 0) (.src 0))
      else if j = 2 then Examples.ex (.add (.asy 1) (.src 0)) else Examples.ex (.src 0) }

/-- `nestedAsy` satisfies `NestWF`, with reads of async signals from the root into boundary 1 and from
  boundary 1 into boundary 2 (sec-annex-d-async-row08-nest), so `NestWF.reads` is not vacuous for
  reads of async signals. -/
theorem nestedAsy_nestWF : NestWF nestedAsy nestedPar where
  bpar_lt := nestedPar_lt
  tmpl := by decide
  reads j := by
    by_cases h1 : j = 1
    · subst h1
      show (Examples.ex (.add (.asy 0) (.src 0))).Reads _
      simp [Examples.ex, FExpr.prog, KProg.Reads]
      -- boundary 0, the root, encloses boundary 1
      exact .up (by decide) (.refl 0)
    · by_cases h2 : j = 2
      · subst h2
        show (Examples.ex (.add (.asy 1) (.src 0))).Reads _
        simp [Examples.ex, FExpr.prog, KProg.Reads]
        -- boundary 1 is the parent of boundary 2
        exact .up (by decide) (.refl 1)
      · show (if j = 1 then _ else if j = 2 then _ else Examples.ex (.src 0)).Reads _
        simp [h1, h2, Examples.ex, FExpr.prog, KProg.Reads]

/-- An instance of `heb` (sec-annex-d-async-row08-nest): in the nesting of `Examples.nested`, when
  boundary 2 does not handle errors, its errors go to its parent 1, and when only boundary 2 handles
  errors, the errors of boundary 1 are thrown out of the flush (the root `0`). -/
theorem nested_heb : heb nestedPar (fun B => B != 2) 2 = 1 ∧ heb nestedPar (fun B => B == 2) 1 = 0 := by decide

/-- The function `encl` of `async-row08` is `bencl` (sec-annex-d-async-row08-nest), so the parameters of
  mode `fail` are those of the template when the nearest boundary of every expression is at most the
  number of boundaries. -/
theorem encl_eq_bencl : encl = bencl := by
  funext par n
  induction n with
  | zero => rfl
  | succ n ih => funext B C; simp [encl, bencl, ih]

theorem fparams_nest (A : App Int) (par : Nat → Nat) (hlt : ∀ B, B ≠ 0 → par B < B) (B j : Nat)
    (hj : A.nb j ≤ A.nB) :
    (fparams A par).eb j = (nestFP A (fun v => decide (v < 0)) par (fun _ => true)).eb j ∧
    (fparams A par).inB B j = (nestFP A (fun v => decide (v < 0)) par (fun _ => true)).inB B j := by
  refine ⟨(heb_all par (A.nb j)).symm, ?_⟩
  simp only [fparams, nestFP, encl_eq_bencl]
  cases hb : (B != 0)
  · rfl
  · simp only [Bool.true_and]
    cases h1 : bencl par (A.nb j) B (A.nb j)
    · cases h2 : bencl par A.nB B (A.nb j)
      · rfl
      · rw [(bencl_iff hlt (Nat.le_refl _)).2 (bencl_sound _ _ _ h2)] at h1; cases h1
    · exact (bencl_iff hlt hj).2 (bencl_sound _ _ _ h1)

/-! ## `nest` -/

/-- A run of an open batch read a synchronous derived with a value other than its committed value
  (sec-annex-d-async-row08-nest): in a batch created next, where the derived has its committed value,
  whether the expressions that read it are evaluated again is implementation-defined
  (sec-annex-e-async: the reference implementation evaluates them again; the model, whose
  dependencies are per view, does not). The tests stop at an update made in such a state. -/
def sharedDer (A : App Int) (st : St Int) : Bool :=
  st.bs.any (fun b => b.runs.any (fun r => !r.blk && r.deps.any (fun d =>
    match d.1 with
    | .sig (.der _) => decide (d.2 ≠ K A st d.1)
    | _ => false)))

/-- A mark as JSON (sec-annex-d-async-row08-nest). -/
def markJson : Mark → Json
  | .aw j => Json.arr #[Json.str "aw", nat j]
  | .fl B => Json.arr #[Json.str "fl", nat B]

/-- The fields of the observation on failure (sec-annex-d-async-row08-nest): `uncaught`, the root has
  failed, so an error was thrown out of the flush (async.error.no-boundary), after which the model no
  longer follows the specification; `destroyed`, the expressions inside a failed boundary. -/
def failJson (A : App Int) (P : FP Int) (f : ZSt Int) : List (String × Json) :=
  [("uncaught", .bool (decide (0 ∈ f.failed))),
   ("destroyed", .arr (((List.range A.nA).filter (fun j => dz P.inB f.failed j)).map nat).toArray)]

/-- The observation of `nest` (sec-annex-d-async-row08-nest). -/
def nObs (A : App Int) (par : Nat → Nat) (hnd : Nat → Bool) (f : ZSt Int) : Json :=
  let P := nestFP A (fun v => decide (v < 0)) par hnd
  let marks := (domN A f).filterMap NTok.mark
  let ok := !(decide (0 ∈ f.st.rev)) || marks == (tMarks A.tmpl).filter (visM A par f.failed f.st.rev)
  match zObs A P f with
  | .obj kvs => Json.obj ((((kvs.insert "marks" (.arr (marks.map markJson).toArray)).insert "marksOk" (.bool ok)).insert
      "sharedDer" (.bool (sharedDer A f.st))).insertMany (failJson A P f))
  | o => o


/-! ## `destroy` -/

/-- The world of the executable: `Dc` with string reasons (sec-annex-d-async-row08-destroy). -/
abbrev YWd := Wd Rid String

/-- The state of `destroy` (sec-annex-d-async-row08-destroy): the machine with the world, the
  evaluations seen, and for each the handle of `dep`. -/
structure YX where
  y : YSt Int YWd
  seen : List (Rid × Int) := []
  deps : List (Rid × Nat) := []
  ovl : Bool := false
  mv : Bool := false
  outs : List (Nat × Nat) := []

/-- One input of the machine (sec-annex-d-async-row08-destroy). -/
def yxstep (A : App Int) (P : FP Int) (z : YX) (e : Event Int) : YX :=
  -- `asyncOverlap` before the settlement of the input, where a commit can end it, as `mev` of
  -- `async-row08` (sec-annex-d-async-row08-tests), also for outcomes that a batch recorded and that a
  -- merge replaced (`outs`): whether a batch writes the async signal of an expression when it records
  -- an outcome is implementation-defined (sec-annex-e-async)
  let s := pre z.y.f.st e
  let outs := z.outs ++ (s.bs.map (fun b => (b.runs.filter (fun r => r.out.isSome)).flatMap
    (fun r => b.ids.map (fun i => (i, r.rid.expr))))).flatten
  let rec_ (b : Batch Int) (j : Nat) : Bool := b.ids.any (fun i => outs.contains (i, j))
  let hist := s.bs.any (fun b => s.bs.any (fun b2 => decide (b.id < b2.id) && !inter b b2 &&
    (List.range A.nA).any (fun j => rec_ b j && rec_ b2 j)))
  let y := ystep A P (Dc Rid String) (strErr.newError "") z.y (.mach e)
  -- an input without a commit changes the view of a batch that stays open: a later batch was merged
  -- into a batch included in its view (sec-mergebatch); when the batch evaluates its expressions
  -- again in its new view is not specified, and the reference implementation does it later than the
  -- model (sec-annex-d-async-row08b-findings)
  let st0 := z.y.f.st
  let st1 := y.f.st
  let srcs := (st0.bs.map (fun b => b.ws.map (·.src))).flatten
  -- and a run of that batch read a signal whose value its new view changes
  let mv := decide (st0.done.length = st1.done.length) && st0.bs.any (fun b => st1.bs.any (fun b' =>
    decide (b'.id = b.id) && srcs.any (fun i => decide (view A st0 b i ≠ view A st1 b' i)) &&
    b.runs.any (fun r => !r.blk && r.deps.any (fun d => match d.1 with
      | .sig x => decide (ov A (view A st1 b') x ≠ d.2)
      | .asy _ => false))))
  { z with y := y, ovl := z.ovl || asyncOverlap A s || hist, mv := z.mv || mv, outs := outs }

/-- Settle every started pending run with key `(j, req)`, as `zsettleKey`
  (sec-annex-d-async-row08-destroy). -/
def yxsettleKey (A : App Int) (P : FP Int) (z : YX) (j : Nat) (req v : Int) : YX :=
  let rids := ((livePending z.y.f.st).filter (fun r => r.rid.expr == j && r.req == req)).map (·.rid)
  rids.foldl (fun z r => yxstep A P z (.resolve r v)) z

/-- Apply an input, as `zapply` (sec-annex-d-async-row08-destroy). -/
def yxapply (A : App Int) (P : FP Int) (z : YX) : XInput → YX × Option (Nat × Int × Int)
  | .f (.update _ ws) => (yxstep A P z (.update z.y.f.st.clock ws), none)
  | .f (.resolveAll j req v) => (yxsettleKey A P z j req v, none)
  | .f (.pick k) =>
    let ps := zPending P z.y.f
    match ps[k % (max ps.length 1)]? with
    | some (j, req) => (yxsettleKey A P z j req (answerF j req), some (j, req, answerF j req))
    | none => (z, none)
  | .reject k =>
    let ps := zPending P z.y.f
    match ps[k % (max ps.length 1)]? with
    | some (j, req) =>
      let held := z.y.f.st.held.any (fun r => r.rid.expr == j && r.req == req && r.out.isNone)
      (yxsettleKey A P z j req (-answerF j req), some (j, req, if held then -answerF j req - 1000000000 else -answerF j req))
    | none => (z, none)

/-- User code on the new evaluations: `AbortSignal.any([signal])` (sec-annex-d-async-row08-destroy). -/
def yxnew (A : App Int) (P : FP Int) (z : YX) : YX :=
  -- the machine still starts runs of destroyed expressions, which it withdraws in the same input
  -- (sec-annex-d-async-row08-destroy-not-proved); they are not calls of the component, and are not
  -- observed
  let live := (sigEvals A z.y.f.st).filter (fun e => !dz P.inB z.y.f.failed e.1.expr || z.seen.any (fun y => y.1 == e.1))
  let new := (addSeen z.seen live).drop z.seen.length
  let z1 := new.foldl (fun z e =>
      let n0 := z.y.nxt
      { z with y := ystep A P (Dc Rid String) (strErr.newError "") z.y (.userAny [.spec e.1]),
               deps := z.deps ++ [(e.1, n0)] }) z
  { z1 with seen := z.seen ++ new }

/-- The observation of `destroy` (sec-annex-d-async-row08-destroy). -/
def yxObs (A : App Int) (P : FP Int) (z : YX) : Json :=
  let D := Dc Rid String
  let sigs := z.seen.map (fun e =>
    let dep := match z.deps.find? (fun d => d.1 == e.1) with
      | some (_, n) => D.aborted z.y.w (.user n)
      | none => false
    Json.arr #[nat e.1.expr, int e.2, .bool (D.aborted z.y.w (.spec e.1)), .bool dep,
      .bool (dz P.inB z.y.f.failed e.1.expr)])
  match zObs A P z.y.f with
  | .obj kvs => Json.obj (((kvs.insert "sigs" (.arr sigs.toArray)).insert "sharedDer" (.bool (sharedDer A z.y.f.st))).insertMany
      (failJson A P z.y.f))
  | o => o

/-- `destroy` on one program (sec-annex-d-async-row08-destroy). -/
def runDestroy (A : App Int) (par : Nat → Nat) (hnd : Nat → Bool) (inputs : List XInput) : Json :=
  let P := nestFP A (fun v => decide (v < 0)) par hnd
  let z0 := yxnew A P { y := yinit A P (Dc Rid String) (strErr.newError "") (wd0 Rid String) }
  let (_, obs) := inputs.foldl (fun (acc : YX × List Json) i =>
      let (z, picked) := yxapply A P { acc.1 with ovl := false, mv := false } i
      let z := yxnew A P z
      let o := match yxObs A P z, picked with
        | .obj kvs, some (j, req, v) =>
          Json.obj (((kvs.insert "resolved" (Json.arr #[nat j, int req, int v])).insert "asyncOverlapPre" (.bool z.ovl)).insert
            "mergeView" (.bool z.mv))
        | .obj kvs, none => Json.obj ((kvs.insert "asyncOverlapPre" (.bool z.ovl)).insert "mergeView" (.bool z.mv))
        | o, _ => o
      (z, acc.2 ++ [o])) (z0, [])
  Json.mkObj [("nestOk", .bool (TmplNest A par [] A.tmpl)), ("mount", yxObs A P z0), ("steps", .arr obs.toArray)]

/-- `nest` on one program (sec-annex-d-async-row08-nest): the machine of `destroy`, whose world does
  not change the machine, observed as `nObs`. -/
def runNest (A : App Int) (par : Nat → Nat) (hnd : Nat → Bool) (inputs : List XInput) : Json :=
  let P := nestFP A (fun v => decide (v < 0)) par hnd
  let z0 : YX := { y := yinit A P (Dc Rid String) (strErr.newError "") (wd0 Rid String) }
  let (_, obs) := inputs.foldl (fun (acc : YX × List Json) i =>
      let (z, picked) := yxapply A P { acc.1 with ovl := false, mv := false } i
      let o := match nObs A par hnd z.y.f, picked with
        | .obj kvs, some (j, req, v) =>
          Json.obj (((kvs.insert "resolved" (Json.arr #[nat j, int req, int v])).insert "asyncOverlapPre" (.bool z.ovl)).insert
            "mergeView" (.bool z.mv))
        | .obj kvs, none => Json.obj ((kvs.insert "asyncOverlapPre" (.bool z.ovl)).insert "mergeView" (.bool z.mv))
        | o, _ => o
      (z, acc.2 ++ [o])) (z0, [])
  Json.mkObj [("nestOk", .bool (TmplNest A par [] A.tmpl)), ("mount", nObs A par hnd z0.y.f), ("steps", .arr obs.toArray)]

/-! ## The command -/

/-- `svelte-model async-row08b` on one program (sec-annex-d-async-row08-nest). -/
def runRow08b (j : Json) : Except String Json := do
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
  let par := fun B => pars.getD B 0
  -- a boundary handles errors unless its field `handles` is `false` (no `failed` snippet and no
  -- `onerror`, svelte-boundary.able)
  let hnds ← bsJ.toList.mapM (fun b => match b.getObjValD "handles" with
    | .null => pure true
    | v => v.getBool?)
  let hnd := fun B => hnds.getD B true
  match j.getObjValD "mode" with
  | .str "nest" => return runNest A par hnd inputs
  | .str "destroy" => return runDestroy A par hnd inputs
  | m => .error s!"unknown mode {m.compress}"

/-- `runRow08b` on an object or on each object of an array (sec-annex-d-async-row08-nest). -/
def runRow08bMany (j : Json) : Except String Json :=
  match j with
  | .arr xs => do return .arr (← xs.mapM runRow08b)
  | _ => runRow08b j

/-- The command of the row-08 models of template nesting and destroyed signals
  (sec-annex-d-core-executable, sec-annex-d-async-row08-nest, sec-annex-d-async-row08-destroy). -/
def row08bCommands : List Command :=
  [{ name := "async-row08b",
     summary := "failed boundaries with the parameters of the template, and the signals of destroyed content, on the programs of async-row08 (sec-annex-d-async-row08-nest, sec-annex-d-async-row08-destroy)",
     run := runRow08bMany }]

end SvelteAsync.Full.Row08
