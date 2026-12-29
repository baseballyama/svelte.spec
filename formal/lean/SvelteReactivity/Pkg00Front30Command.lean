/-
  Annex D.1, package 00-front-30: the subcommand `js-values` of `svelte-model` (sec-annex-d-core-executable).

  It runs a program with all kinds of values on the store of `Pkg00Front30Store.lean`, with the instance `jsVals` that the theorems are
  about: a script, expressions of a template that are shown as text, as an attribute, as the key of a block and as the items of a list,
  effects, and event handlers. This is a test bench for values and not a machine for components: the blocks are evaluated in order, then the
  texts and attributes, then the effects, until nothing is to be done. The machine for components is that of `SvelteSSR/Pkg00Front27.lean`.

  Input (JSON):
    { "fns": [{"ps": [[P, E?]...], "rest": x?, "body": E, "arrow": bool}...],
      "cls": [{"fields": [[key, "plain" | "state" | "raw" | "der", slot, code, E]...], "meths": [[key, code] | [key, getter?, setter?]...], "ctor": code?,
               "parent": E?, "statics": as "meths", "sfields": as "fields", "name": x?}...],
      "lib": {name: code}, "script": E, "watch": [kind...], "acts": [i...], "safe": bool?, "deep": n?, "loops": n? }
  With "safe", every signal has SafeEquals, as in a component in legacy mode; "deep" and "loops" are the bounds of `Cx`.
  The value of the script is an array of functions: one for each entry of `watch`, then the event handlers.
    kind ::= "text" | "attr" | "key" | "each" | "keyed" | "effect"
    E ::= [constructor of `Ex`, argument...], P ::= [constructor of `Pt`, argument...]
  Output: {"steps": [{"log": [...], "out": [...], "threw": s?}...]}, for the first run and after each handler, or {"error": ...}. An exception of an effect, or of the
  check of one, ends the flush (reactivity.error.effect-no-boundary-ends-flush): "threw" shows it, and there are no more steps. If "phase" is 1, the exception is one of a text
  or an attribute; which of the others of the fragment have been set then is not what a component does, whose effect sets all of them at its end. `out` has the text, the
  attribute, whether the block has a new content, the texts, or for each item the place that it had.
-/
import SvelteReactivity.Pkg00Front30Inst
import SvelteCore.Command

namespace SvelteReactivity.Pkg00Front30.Cmd

open Lean SvelteReactivity.StateExt SvelteReactivity.Pkg00Front30

/-! ## Input -/

def arrOf : Json → List Json
  | .arr a => a.toList
  | _ => []
def natOf (j : Json) : Nat := j.getNat?.toOption.getD 0
def strOf (j : Json) : String := j.getStr?.toOption.getD ""
def boolOf (j : Json) : Bool := j.getBool?.toOption.getD false
def field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def optOf {α : Type} (f : Json → α) : Json → Option α
  | .null => none
  | j => some (f j)

/-- A key: a number is an index, `{"sym": n}` a Symbol. -/
def pkeyOf : Json → PKey
  | .str s => keyOf s
  | .num n => .idx n.mantissa.toNat
  | j => symK (natOf (field j "sym"))

/-- A primitive: `{"bits": "digits"}` (a Number, by its 64 bits), `{"big": "digits"}`, `{"sym": n}`, or a String, a Boolean or `null` as it is. -/
def primOf : Json → Prim
  | .str s => .str s
  | .bool b => .bool b
  | .null => .null
  | j => match j.getObjVal? "bits", j.getObjVal? "big" with
    | .ok (.str s), _ => .num (.of (Float.ofBits (UInt64.ofNat (s.toNat?.getD 0))))
    | _, .ok (.str s) => .big (s.toInt?.getD 0)
    | _, _ => .sym (natOf (field j "sym"))

mutual
partial def exOf (j : Json) : Ex :=
  let l := arrOf j
  let a := l.getD 1 .null
  let b := l.getD 2 .null
  let c := l.getD 3 .null
  match strOf (l.getD 0 .null) with
  | "lit" => .lit (primOf a)
  | "this" => .this
  | "var" => .var (natOf a) | "cell" => .cell (natOf a) | "sig" => .sig (natOf a) | "der" => .der (natOf a)
  | "letv" => .letv (natOf a) (exOf b) (exOf c)
  | "letC" => .letC (natOf a) (exOf b) (exOf c)
  | "letS" => .letS (boolOf a) (natOf b) (exOf c) (exOf (l.getD 4 .null))
  | "letD" => .letD (natOf a) (natOf b) (exOf c)
  | "letP" => .letP (ptOf a) (exOf b) (exOf c)
  | "asgC" => .asgC (natOf a) (exOf b)
  | "asgS" => .asgS (boolOf a) (natOf b) (exOf c)
  | "asgD" => .asgD (natOf a) (exOf b)
  | "letU" => .letU (natOf a) (exOf b)
  | "iniC" => .iniC (natOf a) (exOf b)
  | "acc" => .acc (optOf natOf a) (optOf natOf b)
  | "sup" => .sup (exOf a)
  | "supC" => .supC (argsOf a)
  | "callT" => .callT (exOf a) (exOf b) (argsOf c)
  | "lab" => .lab (natOf a) (exOf b)
  | "brk" => .brk (natOf a)
  | "fin" => .fin (exOf a) (exOf b)
  | "arr" => .arr (argsOf a)
  | "obj" => .obj ((arrOf a).map fun q => match arrOf q with | [k, v] => (optOf exOf k, exOf v) | _ => (none, .undef))
  | "get" => .get (exOf a) (exOf b)
  | "opt" => .opt (exOf a) (natOf b) (exOf c)
  | "set" => .set (exOf a) (exOf b) (exOf c)
  | "del" => .del (exOf a) (exOf b)
  | "has" => .has (exOf a) (exOf b)
  | "keys" => .keys (exOf a)
  | "fn" => .fn (natOf a)
  | "cls" => .cls (natOf a)
  | "call" => .call (exOf a) (argsOf b)
  | "callM" => .callM (exOf a) (exOf b) (argsOf c)
  | "new" => .new (exOf a) (argsOf b)
  | "un" => .un (strOf a) (exOf b)
  | "bin" => .bin (strOf a) (exOf b) (exOf c)
  | "str" => .str (exOf a)
  | "and" => .and (exOf a) (exOf b) | "or" => .or (exOf a) (exOf b) | "coal" => .coal (exOf a) (exOf b)
  | "cond" => .cond (exOf a) (exOf b) (exOf c)
  | "seq" => .seq (exOf a) (exOf b)
  | "thr" => .thr (exOf a)
  | "try" => .try_ (exOf a) (natOf b) (exOf c)
  | "ret" => .ret (exOf a)
  | "whl" => .whl (exOf a) (exOf b)
  | "untrack" => .untrack (exOf a)
  | "snap" => .snap (exOf a)
  | "eager" => .eager (exOf a)
  | "host" => .host (natOf a) (argsOf b)
  | "print" => .print (strOf a) (exOf b)
  | _ => .undef
partial def argsOf (j : Json) : List (Bool × Ex) := (arrOf j).map fun q => match arrOf q with | [s, e] => (boolOf s, exOf e) | _ => (false, .undef)
partial def ptOf (j : Json) : Pt :=
  let l := arrOf j
  let a := l.getD 1 .null
  let b := l.getD 2 .null
  let c := l.getD 3 .null
  match strOf (l.getD 0 .null) with
  | "var" => .var (natOf a)
  | "cell" => .cell (natOf a)
  | "sig" => .sig (boolOf a) (natOf b)
  | "prop" => .prop (pkeyOf a) (optOf exOf b) (ptOf c) (ptOf (l.getD 4 .null))
  | "elem" => .elem (natOf a) (optOf exOf b) (ptOf c) (ptOf (l.getD 4 .null))
  | "restO" => .restO ((arrOf a).map pkeyOf) (ptOf b)
  | "restA" => .restA (natOf a) (ptOf b)
  | "iter" => .iter (optOf natOf a) (ptOf b)
  | _ => .done
end

def fnOf (j : Json) : FnD :=
  ⟨(arrOf (field j "ps")).map fun q => match arrOf q with | [p, d] => (ptOf p, optOf exOf d) | _ => (.done, none), optOf natOf (field j "rest"), exOf (field j "body"), boolOf (field j "arrow")⟩

def fieldsOf (j : Json) : List (PKey × FieldK × Ex) := (arrOf j).map fun q =>
  let l := arrOf q
  let slot := natOf (l.getD 2 .null)
  (pkeyOf (l.getD 0 .null), (match strOf (l.getD 1 .null) with | "state" => .state false slot | "raw" => .state true slot | "der" => .der slot (natOf (l.getD 3 .null)) | _ => .plain),
    exOf (l.getD 4 .null))

def methsOf (j : Json) : List (PKey × MemK) := (arrOf j).map fun q => match arrOf q with
  | [k, f] => (pkeyOf k, .meth (natOf f))
  | [k, g, s] => (pkeyOf k, .acc (optOf natOf g) (optOf natOf s))
  | _ => (symK 0, .acc none none)

def clsOf (j : Json) : ClsD :=
  { fields := fieldsOf (field j "fields"), meths := methsOf (field j "meths"), ctor := optOf natOf (field j "ctor"), parent := optOf exOf (field j "parent"),
    statics := methsOf (field j "statics"), sfields := fieldsOf (field j "sfields"), name := optOf natOf (field j "name") }

/-! ## The host -/

/-- The functions of the host for the tests: 0 is a function of its arguments (the number of them that are Strings), 1 gives a new
    number at each call, which no evaluation can know. The count is the number of warnings in the memory, which nothing else uses here. -/
def host : Nat → List XV → MM XV
  | 0, vs => M.pure (.prim (.nat (vs.filter fun v => match v with | .prim (.str _) => true | _ => false).length))
  | _, _ => fun h => .ret (.ok (.prim (.nat h.warns.length)) { h with warns := h.warns ++ ["tick"] })

def progOf (j : Json) : Cx :=
  let fns := ((arrOf (field j "fns")).map fnOf).toArray
  let cls := ((arrOf (field j "cls")).map clsOf).toArray
  let lib := match field j "lib" with | .obj m => m.toList.map fun (q : String × Json) => (q.1, natOf q.2) | _ => []
  { fns := fun f => fns.getD f ⟨[], none, .undef, true⟩
    cls := fun c => cls.getD c ⟨[], [], none, none, [], [], none⟩
    lib := fun k => match k with | .str s => lib.lookup s | k => if k = iterK then lib.lookup "@@iterator" else none
    host := host
    base := none
    deep := (optOf natOf (field j "deep")).getD 2000
    loops := (optOf natOf (field j "loops")).getD 1000000
    safe := fun _ => boolOf (field j "safe") }

theorem host_ok (j : Json) : HostOk (progOf j) := by
  intro ro n f vs h hh hn
  show _ ∧ _
  simp only [progOf]
  unfold host
  split
  · exact U.pure _ h hh hn
  · exact ⟨up_flags hh rfl rfl rfl rfl, fun _ => trivial⟩

/-! ## The bench -/

/-- An expression of the template or an effect: its function, its dependencies (`none` before the first run), its last items, and what the
    document shows. -/
structure Watch where
  kind : String
  fn : XV
  deps : Option Deps := none
  marked : Bool := true
  vals : List XV := []
  out : Json := .null

/-- The dependencies of a reaction, each once (sec-commitdependencies). -/
def Watch.commit (w : Watch) (ds : Deps) : Watch := { w with deps := some ds.eraseDups, marked := false }

structure Bench where
  S : Sto (SV Prim)
  ws : List Watch
  acts : List XV
  /-- The phase that runs. -/
  ph : Nat := 0

section
variable (K : Vals (SV Prim))

/-- The depth of deriveds. -/
def deep : Nat := 200

/-- Why the bench stops: the model cannot run the program, or an exception ends the flush and leaves the bench as it is. -/
inductive Stop where
  | err (s : String)
  | threw (B : Bench) (v : XV)

/-- A result, or the error of the run. -/
def got {α : Type} : Except (Option XV) α → Except String α
  | .ok a => .ok a
  | .error (some _) => .error "an exception"
  | .error none => .error "ban"

/-- A result, or the exception of the run that left the store `S`. -/
def gotB {α : Type} (B : Bench) (S : Sto (SV Prim)) : Except (Option XV) α → Except Stop α
  | .ok a => .ok a
  | .error (some v) => .error (.threw { B with S := S } v)
  | .error none => .error (.err "ban")

/-- The call of a function that the script gave. -/
def callEx (f : XV) : Ex × Scope := (.call (.var 0) [], [(.idx 0, f)])

/-- Marks what the writes `ws` reach (sec-markreactions), after a run that began in the state of `B` and ended in `S`: through the dependencies that the deriveds had at
    its start, since a derived that ran in between can have others (`rec_mark`). -/
def mark (B : Bench) (S : Sto (SV Prim)) (ws : List Nat) : Bench :=
  { B with S := S, ws := B.ws.map fun w => { w with marked := w.marked || (match w.deps with | some ds => ds.any fun d => hit B.S ws deep d.1 | none => true) } }

/-- The memory of the bench, and its log. -/
def memOf (S : Sto (SV Prim)) : HH := match S.world with | .mem h => h | _ => mem0

/-- Whether a `{#key}` block that runs again keeps its content (key.equality, key.same; key.legacy-object: in legacy mode an object that is not callable is never
    the same key). The flag of the memory cell, signal 0, tells the mode of the component. -/
def keptKey (C : Cx) (h : HH) (u v : XV) : Bool := keyEq u v && !(C.safe 0 && typeofV h v == "object" && v != .prim .null)

/-- One run of a watcher, with what it wrote. -/
def visit (C : Cx) (B : Bench) (w : Watch) (S : Sto (SV Prim)) : Except Stop (Sto (SV Prim) × Watch × List Nat) := do
  if w.kind = "effect" then
    let r := run K deep (doP C (some .effect) (callEx w.fn).1 (callEx w.fn).2) S
    let _ ← gotB B r.1 r.2.1
    pure (r.1, w.commit r.2.2.1, r.2.2.2)
  else if w.kind = "text" then
    let r := run K deep (tagP C (callEx w.fn).1 (callEx w.fn).2) S
    let s ← gotB B r.1 r.2.1
    pure (r.1, { w.commit r.2.2.1 with out := .str s }, [])
  else if w.kind = "each" || w.kind = "keyed" then
    let one := fun (S : Sto (SV Prim)) (v : XV) => do
      let r := run K deep (textP C v) S
      pure (r.1, (← gotB B r.1 r.2.1), r.2.2.1)
    let q := run K deep (listP C (callEx w.fn).1 (callEx w.fn).2) S
    let vs ← gotB B q.1 q.2.1
    if w.kind = "keyed" then
      if vs.zipIdx.any fun a => vs.zipIdx.any fun b => a.2 < b.2 && keyEq a.1 b.1 then throw (.err "each_key_duplicate")
      pure (q.1, { w.commit q.2.2.1 with vals := vs, out := .arr (vs.map fun v => match w.vals.findIdx? (keyEq v) with | some i => .num i | none => .num (-1 : Int)).toArray }, [])
    else
      let (S, ss, ds) ← vs.foldlM (fun acc v => do let (S, s, ds) ← one acc.1 v; pure (S, acc.2.1 ++ [Json.str s], acc.2.2 ++ ds)) (q.1, [], [])
      pure (S, { w.commit (q.2.2.1 ++ ds) with out := .arr ss.toArray }, [])
  else
    let r := run K deep (exprP C (callEx w.fn).1 (callEx w.fn).2) S
    let v ← gotB B r.1 r.2.1
    if w.kind = "attr" then
      -- an attribute is applied again when its value changes: the same object is not converted again (sec-attribute-runtime-client)
      if w.vals.any (strictV v) then pure (r.1, w.commit r.2.2.1, []) else
      let q := run K deep (attrP C v) r.1
      let s ← gotB B q.1 q.2.1
      pure (q.1, { w.commit (r.2.2.1 ++ q.2.2.1) with vals := [v], out := match s with | some s => .str s | none => .null }, [])
    else pure (r.1, { w.commit r.2.2.1 with vals := [v], out := .bool (w.out == .bool true || (match w.vals with | [u] => !keptKey C (memOf r.1) u v | _ => true)) }, [])

/-- The deriveds of `todo` and those that they depend on. -/
def reach (S : Sto (SV Prim)) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, s :: todo, seen =>
    if s % 2 = 0 || seen.contains s then reach S n todo seen else reach S n (((S.dd s).getD []).map (·.1) ++ todo) (s :: seen)

/-- The deriveds that the effects depend on are connected (sec-reactivity-connection). -/
def connect (B : Bench) : Bench :=
  let l := reach B.S 1000000 (B.ws.flatMap fun w => (w.deps.getD []).map (·.1)) []
  { B with S := { B.S with conn := l.contains } }

/-- Whether a marked watcher is dirty (sec-isdirty). An effect that a handler schedules is maybe-dirty, whatever was
    written (step 4 of sec-scheduleeffect). The check can end with an exception (`Sto.fail`). -/
def dirty (w : Watch) (S : Sto (SV Prim)) : Sto (SV Prim) × Bool := match w.deps with
  | none => (S, true)
  | some ds => chk K (bring K deep) ds { S with fail := none, trip := false }

/-- The phase of a watcher: the blocks of a fragment run before the effect that sets its texts and attributes, and the effects of the script after both. -/
def phase (kind : String) : Nat := if kind = "effect" then 2 else if kind = "text" || kind = "attr" then 1 else 0

/-- One pass over the watchers of one phase; whether one ran. -/
def pass (C : Cx) (ph : Nat) (B : Bench) : Except Stop (Bench × Bool) :=
  (List.range B.ws.length).foldlM (init := ({ B with ph := ph }, false)) fun acc i => do
    let B := acc.1
    if B.S.stuck then throw (.err "a derived reads itself")
    match B.ws[i]? with
    | none => pure acc
    | some w =>
      if phase w.kind != ph || !w.marked then pure acc else
        let q := dirty K w B.S
        if let some x := q.1.fail then
          throw (match fromSV x with | .error (.thr v) => .threw { B with S := q.1 } v | _ => .err "no exception")
        else if !q.2 then pure ({ B with S := q.1, ws := B.ws.set i { w with marked := false } }, acc.2) else
          let (S, w, ws) ← visit K C B w q.1
          pure (connect (mark { B with ws := B.ws.set i w } S ws), true)

/-- The expressions of the template and then the effects, until none is dirty. -/
def settle (C : Cx) : Nat → Bench → Except Stop Bench
  | 0, _ => throw (.err "effect_update_depth_exceeded")
  | n + 1, B => do
    let (B, a) ← pass K C 0 B
    let (B, b) ← pass K C 1 B
    let (B, c) ← pass K C 2 B
    if a || b || c then settle C n B else pure B

/-- What a step shows; the log starts anew. A block with a key is new for one step only. -/
def report (B : Bench) (threw : Option XV := none) : Except String (Bench × Json) := do
  if B.S.stuck then throw "a derived reads itself"
  let h := memOf B.S
  pure ({ B with S := B.S.move (.mem { h with log := [] }), ws := B.ws.map fun w => if w.kind = "key" then { w with out := .bool false } else w },
    Json.mkObj [("log", .arr (h.log.map .str).toArray), ("out", .arr ((B.ws.filter (·.kind != "effect")).map (·.out)).toArray)] |>.mergeObj (match threw with | some v => Json.mkObj [("threw", .str (showV h v)), ("phase", .num (B.ph : Int))] | none => Json.mkObj []))

/-- The bench of a part that must not throw: an exception there is one of `mount` or of the handler. -/
def calm {α : Type} : Except Stop α → Except String α
  | .ok a => .ok a
  | .error (.err s) => .error s
  | .error (.threw _ _) => .error "an exception"

end

/-- The subcommand: runs the program (sec-annex-d-core-executable). -/
def runJson (j : Json) : Except String Json := do
  let C := progOf j
  let K := jsVals C (host_ok j)
  let kinds := (arrOf (field j "watch")).map strOf
  let S0 : Sto (SV Prim) := { val := fun s => if s = 0 then .mem mem0 else .unset, ver := fun _ => 0, dd := fun _ => none, over := fun _ => false, now := 0, busy := [], stuck := false }
  let r := run K deep (doP C (some .effect) (exOf (field j "script")) []) S0
  let v ← calm (gotB { S := r.1, ws := [], acts := [] } r.1 r.2.1)
  let fs := match v with
    | .ho a => match (memOf r.1).objs[a]? with | some (.ord _ ps _) => ps.map (·.2) | _ => []
    | _ => []
  let B : Bench := { S := r.1, ws := (kinds.zip fs).map fun q => { kind := q.1, fn := q.2 }, acts := fs.drop kinds.length }
  -- the server shows the expressions before any effect
  let (B, _) ← calm (pass K C 0 B)
  let (B, _) ← calm (pass K C 1 B)
  let server := (B.ws.filter (·.kind != "effect")).map (·.out)
  let B ← calm (settle K C 100 B)
  let (B, first) ← report B
  let (_, steps, _) ← (arrOf (field j "acts")).foldlM (init := (B, [first], false)) fun acc a => do
    let B := acc.1
    if acc.2.2 then pure acc else
    match a with
    | .str _ =>
      -- unmount: nothing watches any more
      let (B, o) ← report (connect { B with ws := [] })
      pure (B, acc.2.1 ++ [o], false)
    | a => match B.acts[natOf a]? with
      | none => throw "no such handler"
      | some f =>
        let q := callEx f
        let r := run K deep (doP C none q.1 q.2) B.S
        let _ ← calm (gotB B r.1 r.2.1)
        match settle K C 100 (mark B r.1 r.2.2.2) with
        | .ok B =>
          let (B, o) ← report B
          pure (B, acc.2.1 ++ [o], false)
        | .error (.err s) => throw s
        | .error (.threw B v) =>
          let (B, o) ← report B (some v)
          pure (B, acc.2.1 ++ [o], true)
  pure (Json.mkObj [("server", .arr server.toArray), ("steps", .arr steps.toArray)])

/-- The commands of the package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command :=
  [{ name := "js-values",
     summary := "run programs with all kinds of ECMAScript values, closures, classes, patterns and state proxies on the store of components (Annex D.1, package 00-front-30)",
     run := runJson }]

end SvelteReactivity.Pkg00Front30.Cmd
