/-
  Annex D.1, package 10-template-tags-14 (sec-debug-tag): debug tags and what they write to the console.

  * **The object of a debug tag** (`collect`, `put`): the arguments are evaluated in order, each value is copied by `$state.snapshot`
    (`Pkg04State11.snapshotCall`), and the copies become the properties of one new object (step 1 of sec-renderdebugtag). In legacy
    mode the reads of the copy are untracked, and the read of the argument is not (`copyOf`, sec-annex-f-debug-legacy).
  * **The system** (`S`): the memory with the state proxies, the values of the signals, the deriveds, the debug tags that were
    instantiated, each with what its effect depends on (`Tag`, `Rec`), and the console (`Entry`).
  * **What happens to it**: code of the program outside reactions (`act`: a script, an event handler) changes signals and marks the
    effects that depend on them; a fragment with a debug tag is instantiated (`mount`) or destroyed (`unmount`); a flush (`flush`)
    runs the effects that are dirty, in the order of their creation, until none is.
  * **The server** (`renderS`): the markup and the calls of `console.log` of a template with debug tags.

  Clause references: sec-debug-tag, sec-renderdebugtag, sec-debug-tag-server, sec-state-snapshot, sec-updatereaction, sec-isdirty,
  sec-markreactions, sec-flush, sec-createeffect, sec-safeequals.
-/
import SvelteReactivity.Pkg04State11Track
import SvelteReactivity.Pkg06Props08
import SvelteReactivity.Pkg06Props06

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State11
open SvelteReactivity.Pkg06Props08 (Der changes derive)

variable {P : Type} [DecidableEq P]

/-- What an effect records (sec-commitdependencies): `Pkg06Props08.Rec`. -/
abbrev Rcd (P : Type) : Type := Pkg06Props08.Rec P

/-- The mode of the component (sec-runes-mode). -/
inductive Mode where
  | runes
  | legacy
  deriving DecidableEq, Repr

/-- An argument of a debug tag, an identifier (debug.invalid-arguments): its name, and its evaluation, which reads the signal of a
  state variable, a derived or a prop, or is a constant. -/
structure Arg (P : Type) where
  name : String
  read : M P (XJ P)

/-- [[Equals]] of the sources: StrictEquals in runes mode, SafeEquals in legacy mode (sec-createsource, sec-safeequals). -/
def eqOf (O : POracle P) : Mode → Nat → SV P → SV P → Bool
  | .runes => fun _ => svEq O
  | .legacy => fun _ => Pkg06Props06.safeEq O

/-! ### The logged object -/

/-- CreateDataPropertyOrThrow on an ordinary extensible object with the properties `ps` (ECMA-262 7.3.7): the value of an existing
  property is replaced, and a new property comes last. -/
def put (ps : List (PKey × XJ P)) (k : PKey) (v : XJ P) : List (PKey × XJ P) :=
  if ps.any (fun q => decide (q.1 = k)) then ps.map (fun q => if q.1 = k then (k, v) else q) else ps ++ [(k, v)]

/-- `$state.snapshot(value)` in step 1.b.ii of sec-renderdebugtag: in runes mode its reads are tracked; in legacy mode they are
  untracked (sec-annex-f-debug-legacy). No comment covers the call, so it warns in development mode (debug.log.uncloneable). -/
def copyOf (C : Ctx P) (md : Mode) (v : XJ P) : M P (XJ P) :=
  match md with
  | .runes => snapshotCall C [] v
  | .legacy => untrack (snapshotCall C [] v)

/-- Step 1.b of sec-renderdebugtag: the properties of the object after the arguments `as`, those before them being `ps`. -/
def collect (C : Ctx P) (md : Mode) : List (Arg P) → List (PKey × XJ P) → M P (List (PKey × XJ P))
  | [], ps => M.pure ps
  | a :: as, ps => M.bind a.read (fun v => M.bind (copyOf C md v) (fun w => collect C md as (put ps (.str a.name) w)))

/-! ### The system -/

/-- A call of `console.log` by a debug tag: its only argument is a new object with the properties `obj`; `mem` is the memory at that
  time, where the values of the properties are. `tag` is instrumentation: the number of the debug tag. -/
structure Entry (P : Type) where
  tag : Nat
  obj : List (PKey × XJ P)
  mem : H P

/-- A debug tag that was instantiated: its arguments, whether its effect exists, and what the last run of the effect recorded
  (sec-commitdependencies). -/
structure Tag (P : Type) where
  args : List (Arg P)
  live : Bool
  rcd : Rcd P

/-- The state (sec-reactivity-agent-state): the memory, the values of the signals, the deriveds, the debug tags in the order of their
  instantiation, and the console. -/
structure S (P : Type) where
  h : H P
  σ : Nat → SV P
  ders : List (Der P)
  tags : List (Tag P)
  log : List (Entry P)

/-- The value of the signal `x` (sec-get). -/
def S.cur (s : S P) (x : Nat) : SV P := M.resolve s.h x (s.σ x)

/-- Whether the signal `x` is a derived. -/
def S.isDer (s : S P) (x : Nat) : Bool := s.ders.any (fun d => d.src == x)

/-- Whether the derived `x` has another value than the effect with the record `r` saw (sec-isdirty). -/
def S.moved (E : Env P) (s : S P) (r : Rcd P) (x : Nat) : Bool :=
  s.isDer x && decide (s.cur x ≠ r.seen x) && !svEq E.O (s.cur x) (r.seen x)

/-- IsDirty(effect) (sec-isdirty) for an effect with the record `r`: a source that it depends on was changed, or a derived that it
  depends on has another value. -/
def S.dirty (E : Env P) (s : S P) (r : Rcd P) : Bool := r.stale || r.deps.any (s.moved E r)

/-- Whether the debug tag number `i` has to run. -/
def S.due (E : Env P) (s : S P) (i : Nat) : Bool :=
  match s.tags[i]? with
  | some t => t.live && s.dirty E t.rcd
  | none => false

/-- MarkReactions for the changed sources `ch` (sec-markreactions). -/
def Tag.mark (ch : List Nat) (t : Tag P) : Tag P := { t with rcd := t.rcd.mark ch }

/-- The state after a program that was run from the memory `h0`: `r` is its result, and `ch` are the sources that it changed. The
  deriveds are brought up to date, and the effects that depend on a changed source are marked. -/
def S.after (E : Env P) (s : S P) (h : H P) (σ : Nat → SV P) (ch : List Nat) : S P :=
  { s with h := h, σ := if ch = [] then σ else derive E s.ders h σ, tags := s.tags.map (Tag.mark ch) }

/-- Code of the program outside every reaction: a script or an event handler (sec-reactivity-agent-state). An exception ends it, and
  what it did before stays. -/
def act (C : Ctx P) (md : Mode) (m : M P Unit) (s : S P) : S P :=
  let r := (m (endRun s.h)).exec (eqOf C.E.O md) s.σ
  s.after C.E (endRun r.1.mem) r.2.2 (changes (eqOf C.E.O md) s.σ (m (endRun s.h)))

/-- `$derived(e)`: a new signal with the value `f` of the signals (sec-derived). -/
def newDerived (f : (Nat → SV P) → SV P) (s : S P) : S P :=
  { s with h := { s.h with nsrc := s.h.nsrc + 1, inits := s.h.inits ++ [(s.h.nsrc, f s.cur)] }, ders := s.ders ++ [⟨s.h.nsrc, f⟩] }

/-- RunEffect of the effect of the debug tag `t`, the number `i` (sec-runeffect, sec-renderdebugtag): its function evaluates the
  arguments, and, if none throws, calls `console.log` once with the object. The effect then depends on the signals that it read with a
  Get. The `debugger` statement has no effect when no debugger is attached. -/
def runTag (C : Ctx P) (md : Mode) (i : Nat) (t : Tag P) (s : S P) : Option Err × S P :=
  let m := collect C md t.args [] (startRun .effect s.h)
  let r := m.exec (eqOf C.E.O md) s.σ
  let s1 := s.after C.E (endRun r.1.mem) r.2.2 (changes (eqOf C.E.O md) s.σ m)
  let s2 : S P := { s1 with tags := lset s1.tags i { t with rcd := ⟨Prg.Act.tracked r.2.1, s1.cur, false⟩ } }
  match r.1 with
  | .ok ps h => (none, { s2 with log := s2.log ++ [⟨i, ps, h⟩] })
  | .err e _ => (some e, s2)

/-- One pass over the debug tags: the effects that exist and are dirty run (sec-traverseeffecttree). An exception ends the pass. -/
def pass (C : Ctx P) (md : Mode) : List Nat → S P → Option Err × S P
  | [], s => (none, s)
  | i :: is, s =>
    match s.tags[i]? with
    | none => pass C md is s
    | some t =>
      if (t.live && s.dirty C.E t.rcd) = true then
        match runTag C md i t s with
        | (some e, s') => (some e, s')
        | (none, s') => pass C md is s'
      else pass C md is s

/-- Flush() (sec-flush): passes until no effect is dirty, at most `n` (batch.depth-exceeded). -/
def flush (C : Ctx P) (md : Mode) : Nat → S P → Option Err × S P
  | 0, s => (if (List.range s.tags.length).any (s.due C.E) then some (.rt "effect_update_depth_exceeded") else none, s)
  | n + 1, s =>
    if (List.range s.tags.length).any (s.due C.E) then
      match pass C md (List.range s.tags.length) s with
      | (some e, s') => (some e, s')
      | (none, s') => flush C md n s'
    else (none, s)

/-- A fragment that contains a debug tag with the arguments `args` is instantiated (step 1 of sec-renderdebugtag): CreateEffect runs
  the effect at once. An exception of the run destroys it (step 5.c of sec-createeffect). -/
def mount (C : Ctx P) (md : Mode) (args : List (Arg P)) (s : S P) : Option Err × S P :=
  let i := s.tags.length
  let t : Tag P := ⟨args, true, ⟨[], s.cur, true⟩⟩
  match runTag C md i t { s with tags := s.tags ++ [t] } with
  | (none, s') => (none, s')
  | (some e, s') => (some e, { s' with tags := lset s'.tags i { t with live := false } })

/-- The fragment that contains the debug tag number `i` is destroyed (sec-destroyeffect). -/
def unmount (i : Nat) (s : S P) : S P :=
  match s.tags[i]? with
  | some t => { s with tags := lset s.tags i { t with live := false } }
  | none => s

/-- What happens to a component with debug tags: code of the program, a new derived, the instantiation and the destruction of a fragment
  with a debug tag, a flush. -/
inductive Op (P : Type) where
  | act (m : M P Unit)
  | derived (f : (Nat → SV P) → SV P)
  | mount (args : List (Arg P))
  | unmount (i : Nat)
  | flush

/-- One step. `n` bounds the passes of a flush. The exception, if any, propagates to the host. -/
def step (C : Ctx P) (md : Mode) (n : Nat) (s : S P) : Op P → Option Err × S P
  | .act m => (none, Pkg10TemplateTags14.act C md m s)
  | .derived f => (none, newDerived f s)
  | .mount args => Pkg10TemplateTags14.mount C md args s
  | .unmount i => (none, Pkg10TemplateTags14.unmount i s)
  | .flush => Pkg10TemplateTags14.flush C md n s

/-- The state in which nothing exists, with the memory `h` and the values `σ` of the signals. -/
def S.init (h : H P) (σ : Nat → SV P) : S P := ⟨h, σ, [], [], []⟩

/-! ### The server -/

/-- A template during server rendering (sec-debug-tag-server): text, elements, `{#if}` blocks, `{#each}` blocks (a list of items, the body for an item, the
  `{:else}` branch) and debug tags. The script of the component
  has run, and rendering changes nothing, so the expressions and the arguments are functions of the memory. -/
inductive Node (P : Type) where
  | text (s : String)
  | el (tag : String) (kids : List (Node P))
  | cond (c : H P → Bool) (a b : List (Node P))
  | each (items : H P → List (XJ P)) (body : XJ P → List (Node P)) (els : List (Node P))
  | debug (args : List (String × (H P → XJ P)))

/-- What the server does: it writes markup, calls `console.log` with an object with the properties `obj`, or executes a `debugger` statement (which a
  debugger that is attached to the process observes). -/
inductive Out (P : Type) where
  | html (s : String)
  | log (obj : List (PKey × XJ P))
  | debugger

/-- The object that a debug tag logs on the server (req debug.server): one property for each argument, whose value is the value of the
  argument, not a copy. -/
def objS (h : H P) (args : List (String × (H P → XJ P))) (ps : List (PKey × XJ P)) : List (PKey × XJ P) :=
  args.foldl (fun ps a => put ps (.str a.1) (a.2 h)) ps

mutual
/-- Rendering of a node on the server. The comments that delimit blocks are left out. -/
def renderS (h : H P) : Node P → List (Out P)
  | .text s => [.html s]
  | .el t kids => .html s!"<{t}>" :: (renderL h kids ++ [.html s!"</{t}>"])
  | .cond c a b => if c h then renderL h a else renderL h b
  | .each items body els => if (items h).isEmpty then renderL h els else (items h).flatMap (fun v => renderL h (body v))
  | .debug args => [.log (objS h args []), .debugger]
/-- Rendering of nodes in order. -/
def renderL (h : H P) : List (Node P) → List (Out P)
  | [] => []
  | n :: ns => renderS h n ++ renderL h ns
end

/-- The markup of what the server did. -/
def markup : List (Out P) → String
  | [] => ""
  | .html s :: l => s ++ markup l
  | .log _ :: l => markup l
  | .debugger :: l => markup l

/-- The arguments of the calls of `console.log`, in order. -/
def logged : List (Out P) → List (List (PKey × XJ P))
  | [] => []
  | .html _ :: l => logged l
  | .debugger :: l => logged l
  | .log o :: l => o :: logged l

/-- What the server did except for the markup. -/
def calls : List (Out P) → List (Out P)
  | [] => []
  | .html _ :: l => calls l
  | .log o :: l => .log o :: calls l
  | .debugger :: l => .debugger :: calls l

end SvelteReactivity.Pkg10TemplateTags14
