/-
  Annex D.6 (SvelteRender), work package 11-bindings-06: a page of forms with bound inputs and bound selects.

  * `FEnv`: the environment of `SvelteRender/Pkg11Bindings05Page.lean` for all the controls `0, ..., n - 1` in document order, which
    of them are selects, the form of each control, and what makes new arrays and new FileLists.
  * `FPage`: a page of work package 11-bindings-05, the state of the selects, the queued microtasks, the warnings, and a
    counter that names the objects that the bindings create.
  * `resetForm`: the `reset` event of a form (sec-bind-form-reset): its listeners, the reset algorithm of the host, and the
    microtask that runs the reset handlers (`handler`).
  * `observe`: the microtask of the runtime after the options of a `select` changed (sec-bind-select).
  * `selEffect`, `changeSel`: the effect and the `change` listener of `bind:value` on a `select` (sec-bindselectvalue).
  * `flush`, `drain`, `tick`, `step`, `run`, `mount`: the machine; `micro`, `runMicro`: the same with a flush that is due before the reset handlers. The inputs use the effects, the setup and the listeners of
    work package 11-bindings-05.

  The command `bindings-forms` (`Pkg11Bindings06Command.lean`) runs these definitions.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-pkg-11-06.
-/
import SvelteRender.Pkg11Bindings06

namespace SvelteRender.Pkg11Bindings06

open SvelteRender.BindEvents
open SvelteRender.Pkg11Bindings05 (JsOps Host Store Env Page El Ctl Kind Edit Err upd setEl setChecked toBound)

variable {V : Type}

/-- An environment: the bindings of all controls in document order (a `select` has the kind `plain` there and its variable),
    the selects, the form owner of each control, IsArray, the test for undefined, the array and the FileList of a new
    `DataTransfer` that a binding creates as its `k`-th object (none if the host has no `DataTransfer`), and what a FileList
    is after the reset algorithm of the host has emptied it. -/
structure FEnv (V : Type) where
  base : Env V
  sel : Nat → Option (SelCtl V)
  form : Nat → Option Nat
  isArr : V → Bool
  isUndef : V → Bool
  newArr : Nat → List V → V
  newFiles : Option (Nat → V)
  emptied : V → V

/-- The operations for the selects. -/
def FEnv.S (E : FEnv V) : SelOps V := ⟨E.base.J, E.isArr, E.isUndef⟩

/-- The environment of the inputs, in which a new array is the `k`-th object. -/
def FEnv.at (E : FEnv V) (k : Nat) : Env V := { E.base with J := { E.base.J with arr := E.newArr k } }

/-- The controls of a form in document order (the `elements` of the form). -/
def FEnv.members (E : FEnv V) (k : Nat) : List Nat := (List.range E.base.n).filter (fun i => E.form i == some k)

/-- A microtask: the runtime looks at the changed options of a `select`, or runs the reset handlers of a form. -/
inductive Pend where
  | observe (i : Nat)
  | handlers (k : Nat)
  deriving DecidableEq, Repr

/-- The state of a page (see the header). `warns` are the selects for which `select_multiple_invalid_value` was emitted, in
    order. -/
structure FPage (V : Type) where
  base : Page V
  sels : Nat → Sel V
  fresh : Nat
  pend : List Pend
  warns : List Nat

/-- The tables of a page, so that an executable computes them once; the same page (`memo_eq`). -/
def memo (n : Nat) (p : FPage V) : FPage V :=
  let l := (List.range n).map p.sels
  { p with base := Pkg11Bindings05.memo n p.base, sels := fun i => (l[i]?).getD (p.sels i) }

@[simp] theorem memo_eq (n : Nat) (p : FPage V) : memo n p = p := by
  have h : ∀ {α : Type} (f : Nat → α) (i : Nat), (((List.range n).map f)[i]?).getD (f i) = f i := by
    intro α f i
    by_cases hi : i < n
    · simp [hi]
    · simp [Nat.not_lt.mp hi]
  unfold memo
  simp only [h, Pkg11Bindings05.memo_eq]

/-- [[Set]] by a binding (sec-bindingaccessors). -/
def setv (E : FEnv V) (b : Nat) (v : V) (p : FPage V) : FPage V := { p with base := Pkg11Bindings05.setVar E.base b v p.base }

/-- An assignment by the program. -/
def assign (E : FEnv V) (b : Nat) (v : V) (p : FPage V) : FPage V :=
  { p with base := Pkg11Bindings05.assignVar E.base b v p.base }

/-- Replaces a `select`. -/
def setSel (i : Nat) (s : Sel V) (p : FPage V) : FPage V := { p with sels := upd p.sels i s }

/-! ## bind:value on a select -/

/-- The effect of a bound `select` (sec-bindselectvalue step 5), which is then no longer scheduled. -/
def selEffect (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) : FPage V :=
  let b := (E.base.ctl i).var
  let v := p.base.vars b
  let s := p.sels i
  let mounting := s.current.isNone
  let r := selectOptions E.S c.mult v mounting s.opts
  let p1 : FPage V := { p with
    base := { p.base with dirty := upd p.base.dirty i false }
    sels := upd p.sels i { s with opts := r.1, current := some v }
    warns := if r.2 then p.warns ++ [i] else p.warns }
  if mounting && E.isUndef v && r.1.any (·.sel) then
    let w := readSel E.base.J (E.newArr p.fresh) c.mult (·.sel) r.1
    let p2 : FPage V := { p1 with sels := upd p1.sels i { p1.sels i with current := some w }, fresh := p.fresh + 1 }
    setv E b w p2
  else p1

/-- The `change` listener of a bound `select` with the query `q` (sec-bindselectvalue step 3): it assigns what ReadSelection
    gives and remembers it. -/
def changeSel (E : FEnv V) (i : Nat) (c : SelCtl V) (q : Opt V → Bool) (p : FPage V) : FPage V :=
  let w := readSel E.base.J (E.newArr p.fresh) c.mult q (p.sels i).opts
  let p1 := setv E (E.base.ctl i).var w p
  { p1 with sels := upd p1.sels i { p1.sels i with current := some w }, fresh := p.fresh + 1 }

/-- The options of a `select` after its default value, if it has one, was applied again. -/
def withDefault (E : FEnv V) (c : SelCtl V) (s : Sel V) : List (Opt V) :=
  match s.dfltV with
  | some d => applyDefault E.S c.mult c.size1 false d s.opts
  | none => s.opts

/-- What the runtime does at the microtask after the options of a `select` changed (sec-bind-select): the default value is applied
    again, then SelectOptions with the current value. It assigns nothing (bind.select.options-change). -/
def observe (E : FEnv V) (i : Nat) (c : SelCtl V) (p : FPage V) : FPage V :=
  let s := p.sels i
  let os := withDefault E c s
  match s.current with
  | some v =>
    let r := selectOptions E.S c.mult v false os
    { p with sels := upd p.sels i { s with opts := r.1 }, warns := if r.2 then p.warns ++ [i] else p.warns }
  | none => { p with sels := upd p.sels i { s with opts := os } }

/-! ## Form reset -/

/-- The reset algorithm of the host for an input or a textarea (HTML): the value and the checkedness follow the default values
    again, and a file input has no files any more. -/
def resetEl (E : FEnv V) (i : Nat) (p : Page V) : Page V :=
  let e := p.els i
  setChecked i e.dfltChecked (setEl i { e with value := none, entry := "", files := e.files.map E.emptied } p)

/-- The reset algorithm of the host for the controls of the form `k` (HTML). -/
def hostReset (E : FEnv V) (k : Nat) (p : FPage V) : FPage V :=
  { p with
    base := (E.members k).foldl (fun q i => if (E.sel i).isSome then q else resetEl E i q) p.base
    sels := fun i => match E.sel i with
      | some c => if i ∈ E.members k then { p.sels i with opts := resetOpts c.mult c.size1 (p.sels i).opts } else p.sels i
      | none => p.sels i }

/-- The reset handler of the binding of the control `i` (sec-bind-form-reset): `bind:value` assigns the default value, converted
    as for an `input` event (sec-bindvalue step 3), `bind:checked` the default checkedness (sec-bindchecked step 2), `bind:group` a
    new empty array or null (sec-bindgroup step 4), `bind:files` the files of the input after it got a new empty FileList
    (sec-bindfiles step 2), and `bind:value` on a `select` what ReadSelection gives for the options with the `selected` attribute
    (sec-bindselectvalue step 4). -/
def handler (E : FEnv V) (p : FPage V) (i : Nat) : FPage V :=
  let b := (E.base.ctl i).var
  let e := p.base.els i
  match E.sel i with
  | some c => changeSel E i c (·.dflt) p
  | none => match (E.base.ctl i).kind with
    | .value =>
      if E.base.dev && e.type == "checkbox" then { p with base := { p.base with rejected := p.base.rejected ++ [.checkbox] } }
      else
        let q := setv E b (e.conv E.base.J e.dflt) p
        { q with base := { q.base with resync := q.base.resync ++ [(i, e.conv E.base.J e.dflt)] } }
    | .checked => setv E b (E.base.J.bool e.dfltChecked) p
    | .group _ box _ => { setv E b (if box then E.newArr p.fresh [] else E.base.J.null) p with fresh := p.fresh + 1 }
    | .files =>
      let e' := match E.newFiles with | some mk => { e with files := some (mk p.fresh) } | none => e
      let q : FPage V := { p with base := setEl i e' p.base, fresh := p.fresh + 1 }
      setv E b (e'.files.getD E.base.J.null) q
    | .content _ | .plain => p

/-- A listener of the `reset` event: whether it calls `preventDefault()`, and the variables that it assigns. -/
structure Lst (V : Type) where
  prevent : Bool
  assigns : List (Nat × V)

/-- Calls the listeners of an event in order. -/
def callAll (E : FEnv V) (ls : List (Lst V)) (p : FPage V) : FPage V :=
  ls.foldl (fun p l => l.assigns.foldl (fun p a => assign E a.1 a.2 p) p) p

/-- `form.reset()` on the form `k` (HTML; sec-bind-form-reset): the listeners of the `reset` event run; if one of them prevented the
    default action, nothing else happens (bind.form-reset.canceled); otherwise the host resets the controls, and the reset handlers
    run at the next microtask. -/
def resetForm (E : FEnv V) (k : Nat) (ls : List (Lst V)) (p : FPage V) : FPage V :=
  let q := callAll E ls p
  if ls.any (·.prevent) then q else
    let r := hostReset E k q
    { r with pend := r.pend ++ [.handlers k] }

/-- A microtask. -/
def runPend (E : FEnv V) (p : FPage V) : Pend → FPage V
  | .observe i => match E.sel i with
    | some c => observe E i c p
    | none => p
  | .handlers k => (E.members k).foldl (fun q i => memo E.base.n (handler E q i)) p

/-- Runs the queued microtasks. -/
def drain (E : FEnv V) (p : FPage V) : FPage V :=
  if p.base.error.isSome then p
  else p.pend.foldl (fun q m => memo E.base.n (runPend E q m)) { p with pend := [] }

/-! ## Flush and tick -/

section
variable [DecidableEq V]

/-- Updates the contents, the options and the default values to the current state. -/
def updateAll (E : FEnv V) (p : FPage V) : FPage V :=
  { p with
    base := Pkg11Bindings05.updateContents E.base p.base
    sels := fun i => match E.sel i with
      | some c => if i < E.base.n then updateSel E.S p.base.vars c (p.sels i) else p.sels i
      | none => p.sels i
    pend := p.pend ++ (List.range E.base.n).filterMap (fun i => match E.sel i with
      | some c => if touched E.base.J (p.sels i).opts (c.opts p.base.vars) then some (.observe i) else none
      | none => none) }

/-- The first scheduled binding effect of an input (`false`) or of a `select` (`true`). -/
def firstOf (E : FEnv V) (sel : Bool) (p : FPage V) : Option Nat :=
  (List.range E.base.n).find? (fun i => p.base.dirty i && ((E.sel i).isSome == sel))

/-- Runs a scheduled effect. -/
def runOne (E : FEnv V) (i : Nat) (p : FPage V) : FPage V :=
  match E.sel i with
  | some c => selEffect E i c p
  | none => { p with base := Pkg11Bindings05.runEffect E.base false i p.base }

/-- A flush of at most `fuel` steps (sec-flush): the contents and the options are updated when a variable has changed, then the
    scheduled effects of the inputs (kind `render`) run in document order, then those of the selects (kind `user`). -/
def flushLoop (E : FEnv V) : Nat → FPage V → FPage V
  | 0, p =>
    if p.base.error.isNone && (p.base.stale || (firstOf E false p).isSome || (firstOf E true p).isSome) then
      { p with base := { p.base with error := some .depth } } else p
  | fuel + 1, p =>
    if p.base.error.isSome then p
    else if p.base.stale then flushLoop E fuel (memo E.base.n (updateAll E p))
    else match (firstOf E false p).or (firstOf E true p) with
      | some i => flushLoop E fuel (memo E.base.n (runOne E i p))
      | none => p

/-- `flushSync()` (sec-flush). -/
def flush (E : FEnv V) (p : FPage V) : FPage V := flushLoop E Pkg11Bindings05.flushFuel p

/-- The resynchronisations of the inputs after a tick (bind.value.resync). -/
def resyncAll (E : FEnv V) (p : FPage V) : FPage V :=
  let b : Page V := { p.base with resync := [] }
  { p with base := p.base.resync.foldl (fun q r => Pkg11Bindings05.memo E.base.n (Pkg11Bindings05.runResync E.base r q)) b }

/-- What has happened after `await tick()` (sec-tick): the queued microtasks, a flush, the microtasks that it queued, and the
    resynchronisations of the inputs. (If the flush was scheduled before a reset, it comes before the reset handlers: `micro`.) -/
def tick (E : FEnv V) (p : FPage V) : FPage V :=
  let q := drain E (flush E (drain E p))
  if q.base.error.isSome then q else resyncAll E q

/-! ## Steps -/

/-- A step of a program and its user: an assignment, an edit of an input, with the event of its binding or without, a choice in a
    `select` with a `change` event or without, a reset of a form with the listeners of its `reset` event, a flush, or a
    tick. -/
inductive Step (V : Type) where
  | assign (b : Nat) (v : V)
  | user (i : Nat) (x : Edit V)
  | silent (i : Nat) (x : Edit V)
  | pick (i : Nat) (ks : List Nat) (event : Bool)
  | reset (k : Nat) (ls : List (Lst V))
  | flush
  | tick

/-- An edit of an input, and the listener of its binding. -/
def userInput (E : FEnv V) (i : Nat) (x : Edit V) (p : FPage V) : FPage V :=
  { p with
    base := Pkg11Bindings05.listener (E.at p.fresh) i (Pkg11Bindings05.edit E.base.H i p.base x)
    fresh := p.fresh + 1 }

/-- A choice in a `select`, and the listener of its binding. -/
def userPick (E : FEnv V) (i : Nat) (c : SelCtl V) (ks : List Nat) (event : Bool) (p : FPage V) : FPage V :=
  let q := setSel i { p.sels i with opts := pick c.mult ks (p.sels i).opts } p
  if event then changeSel E i c (·.sel) q else q

/-- One step. After an error of an effect the page does nothing any more. -/
def step (E : FEnv V) (p : FPage V) (s : Step V) : FPage V :=
  if p.base.error.isSome then p else
  memo E.base.n (match s with
  | .assign b v => assign E b v p
  | .user i x => if i < E.base.n ∧ E.sel i = none then userInput E i x p else p
  | .silent i x =>
    if i < E.base.n ∧ E.sel i = none then { p with base := Pkg11Bindings05.edit E.base.H i p.base x } else p
  | .pick i ks ev => match E.sel i with
    | some c => if i < E.base.n then userPick E i c ks ev p else p
    | none => p
  | .reset k ls => resetForm E k ls p
  | .flush => flush E p
  | .tick => tick E p)

/-- A run. -/
def run (E : FEnv V) (p : FPage V) (l : List (Step V)) : FPage V := l.foldl (step E) p

/-- Whether a flush is due: a variable has changed or an effect is scheduled since the last flush (batch.microtask-order: its
    microtask has been queued). -/
def due (E : FEnv V) (p : FPage V) : Bool := p.base.stale || (firstOf E false p).isSome || (firstOf E true p).isSome

/-- One step with the order of the microtasks (bind.form-reset.pending-flush). The Boolean says that a flush was due when a form was reset; the
    next tick then begins with this flush, before the reset handlers. A flush that is scheduled only by the listeners of the reset or after
    it comes after the handlers (implementation-defined). -/
def micro (E : FEnv V) (q : FPage V × Bool) (s : Step V) : FPage V × Bool :=
  match s with
  | .reset _ _ => (step E q.1 s, q.2 || due E q.1)
  | .flush => (step E q.1 s, false)
  | .tick => (step E (if q.2 then step E q.1 .flush else q.1) .tick, false)
  | _ => (step E q.1 s, q.2)

/-- A run with the order of the microtasks. By `micro_run` it is a page of `run`. -/
def runMicro (E : FEnv V) (p : FPage V) (l : List (Step V)) : FPage V := (l.foldl (micro E) (p, false)).1

end

/-! ## Mount -/

/-- The setup of the binding of `i` on a client mount (sec-bind-runtime-setup): that of an input, or, for a `select`, its effect is
    scheduled (kind `user`). -/
def setup (E : FEnv V) (i : Nat) (p : FPage V) : FPage V :=
  if p.base.error.isSome then p
  else match E.sel i with
  | some _ => { p with base := { p.base with dirty := upd p.base.dirty i true } }
  | none => { p with base := Pkg11Bindings05.setup E.base false i p.base }

/-- The setups of the first `k` bindings, in document order. -/
def setups (E : FEnv V) (p : FPage V) : Nat → FPage V
  | 0 => p
  | k + 1 => memo E.base.n (setup E k (setups E p k))

section
variable [DecidableEq V]

/-- The page before the setups: the variables, the inputs, and the selects as a client mount creates them. -/
def start (E : FEnv V) (σ : Store V) (els : Nat → El V) : FPage V :=
  ⟨Page.start σ els, fun i => match E.sel i with
    | some c => createSel E.S σ c
    | none => ⟨[], none, none⟩, 0, [], []⟩

/-- The page after `mount` and `flushSync()`. -/
def mount (E : FEnv V) (σ : Store V) (els : Nat → El V) : FPage V :=
  flush E (setups E (memo E.base.n (start E σ els)) E.base.n)

end

end SvelteRender.Pkg11Bindings06
