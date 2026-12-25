/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-04: the classes of `svelte/reactivity`
  in a context (sec-stdlib-reactivity-common, sec-stdlib-reactivity-creation-run,
  sec-createinstancesource, sec-istrackingcontext, sec-checkmutation, sec-get).

  The other modules of this library give the state of an instance before and after a method. Here every
  method is the list of the steps that the clauses of chapter 20 print, on the primitives of the
  reactivity model: Get, CheckMutation, InternalSet, CreateSource, CreateInstanceSource. The
  primitives act on the state of the agent (`Core`): the instances with their [[CreationRun]], the
  sources, and the runs in progress, each with the kind of its reaction, its runes flag, its owned
  sources, the dependencies and the writes that it recorded. So whether a method records a dependency,
  throws `state_unsafe_mutation` or invalidates the run is a result of its steps, and not a part
  of its definition.

  User code is a tree (`Code`): what it does next is any function of the results so far, it can
  catch exceptions, call `untrack`, and run other reactions inside a run (a derived that it reads,
  a child effect). `exec` runs it, and records every method call with the state before and after it
  (`Ev`). A system (`Sys`) adds effects that run again when a dependency changed. The command
  `reactive-context` runs `Sys.step`. See spec/93-annex-d-formal/10-stdlib.md
  (sec-annex-d-stdlib-pkg-context).
-/
import SvelteStdlib.Pkg20StdlibReactivity03
import SvelteStdlib.FullURL

set_option linter.unusedVariables false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity04

open FullURL (Comp Setter POp PList affected searchStr pHas pDelete pGetAll pSet)
open Pkg20StdlibReactivity03 (SetOp push symmStep interStep)

/-! ### Values, sources, instances -/

/-- An ECMAScript value; `ref i` is the instance with the number `i`. Its equality is SameValueZero. -/
abbrev Val := Pkg20StdlibReactivity01.Val

/-- IsStrictlyEqual (ECMA-262), the [[Equals]] of every source of this chapter: `nan` differs from
    itself. -/
abbrev Val.seq : Val → Val → Bool := Pkg20StdlibReactivity01.Val.seq

/-- A time value (ECMA-262 Date objects); `none` is NaN. -/
abbrev T := Option Int

def T.val : T → Val
  | some n => .num n
  | none => .nan

/-- Which source of an instance: [[VersionSource]], [[SizeSource]], a key or value source (`n` tells a
    source from an earlier one of the same key, which `delete` and `clear` removed), [[TimeSource]], the
    derived of a reading method of a date, a component source, [[HrefSource]], [[OriginSource]]. -/
inductive Role where
  | ver
  | size
  | key (k : Val) (n : Nat)
  | time
  | meth (m : String)
  | comp (c : Comp)
  | href
  | origin
deriving DecidableEq, Repr

/-- A source, named by the instance that it belongs to and its role there. -/
structure Sig where
  obj : Nat
  role : Role
deriving DecidableEq, Repr

/-- The data of a map or of a set: [[MapData]] (for a set, its elements with the value undefined), and
    [[KeySources]] or [[ValueSources]]. -/
structure Coll where
  data : List (Val × Val)
  ks : List (Val × Nat)

/-- The internal slots of an instance other than its sources and [[CreationRun]]: of a `SvelteMap`
    (sec-sveltemap), a `SvelteSet` (sec-svelteset), a `SvelteDate` (sec-sveltedate: [[DateValue]], and
    for each derived of [[MethodDeriveds]] the version of [[TimeSource]] it read), a `SvelteURL`
    (sec-svelteurl: the URL record and [[SearchParams]]), a `SvelteURLSearchParams`
    (sec-svelteurlsearchparams: the list, [[URLObject]], [[Updating]]). -/
inductive Body (U : Type) where
  | map (m : Coll)
  | set (m : Coll)
  | date (t : T) (ms : List (String × Nat))
  | url (u : U) (p : Nat)
  | params (L : PList) (url : Option Nat) (upd : Bool)

/-- An instance: [[CreationRun]] and its other slots. -/
structure Inst (U : Type) where
  cre : Option Nat
  body : Body U

/-! ### The state of the agent -/

/-- The kind of a reaction (sec-reactivity-reactions, sec-reactivity-effect-kinds). `async` is an async
    reaction up to its first `await` (sec-async). -/
inductive Kind where
  | derived | block | async | eager | render | pre | user
deriving DecidableEq, Repr

/-- The reactions that may not write the state of others (step 4 of sec-checkmutation). -/
def Kind.pure : Kind → Bool
  | .derived | .block | .async | .eager => true
  | _ => false

/-- A run in progress (sec-updatereaction, sec-stdlib-reactivity-creation-run): its number, which no other
    run has; the kind and the runes flag of its reaction; its owned sources
    (sec-reactivity-owned-sources); [[Reads]] with [[ReadVersions]]; [[Writes]]. -/
structure Frame where
  id : Nat
  kind : Kind
  runes : Bool
  own : List Sig
  reads : List (Sig × Nat)
  writes : List Sig

/-- How a source that an instance creates after its construction gets its owner. `written` is step 1 of
    sec-createinstancesource (and step 5.b of sec-sveltedate-reading) as printed: the current run owns
    the source if it created the instance. Then a source that a run nested in the creation run creates (a
    derived that reads a key first) belongs to no run, and the creation run depends on it when it reads the
    key later, which contradicts lib.reactivity.owned.effect (`written_nested`). `fixed`: the creation run
    owns the source whenever it is in progress. -/
inductive Rule where
  | written
  | fixed
deriving DecidableEq, Repr

/-- The host, and what does not change: the URL Standard, the methods of `Date.prototype` (the result of
    a reading method for a name, arguments and a time value; the time value and the result of
    a writing one), whether experimental async mode is on, the choice that step 8.b of
    sec-sveltemap-set leaves to the implementation, and the rule for owners. -/
structure Env (U : Type) where
  url : FullURL.Oracle U
  dres : String → List Val → T → Val
  dset : String → List Val → T → T × Val
  async : Bool
  bump : Bool
  rule : Rule

/-- The state of the agent: the instances by number, the sources, the runs in progress (the first one is
    that of ActiveReaction; none if ActiveReaction is null), Untracking, and the numbers of the next
    key source and of the next run. -/
structure Core (U : Type) where
  insts : List (Inst U)
  cells : Sig → Cell Val
  gen : Nat
  frames : List Frame
  untracking : Bool
  nextRun : Nat

inductive Err where
  | typeError
  | unsafeMutation
  | thrown (v : Val)
deriving DecidableEq, Repr

variable {U : Type}

/-- A step of an algorithm: it completes with a value or an exception, and changes the state. -/
def M (U : Type) (α : Type) := Core U → Except Err α × Core U

def M.pure {α : Type} (a : α) : M U α := fun c => (.ok a, c)

/-- `?`: an exception ends the algorithm. -/
def M.bind {α β : Type} (m : M U α) (f : α → M U β) : M U β := fun c =>
  match m c with
  | (.ok a, c) => f a c
  | (.error e, c) => (.error e, c)

instance : Monad (M U) where
  pure := M.pure
  bind := M.bind

def fail {α : Type} (e : Err) : M U α := fun c => (.error e, c)

/-! ### The primitives of the reactivity model -/

/-- The current run (sec-stdlib-reactivity-creation-run), or none when ActiveReaction is null. -/
def Core.cur (c : Core U) : Option Nat := c.frames.head?.map (·.id)

/-- IsTrackingContext (sec-istrackingcontext). -/
def Core.tracking (c : Core U) : Bool := !c.frames.isEmpty && !c.untracking

/-- A change of the record of the current run. -/
def Core.top (c : Core U) (g : Frame → Frame) : Core U :=
  { c with frames := match c.frames with
      | [] => []
      | f :: fs => g f :: fs }

/-- Get(s) (sec-get) of a source, with AddDependency (sec-adddependency): the dependency is recorded
    unless ActiveReaction is null, Untracking is true, or the source is an owned source of the run. -/
def get (s : Sig) : M U Val := fun c =>
  (.ok (c.cells s).val,
    if c.tracking then c.top fun f =>
      if s ∈ f.own ∨ s ∈ f.reads.map (·.1) then f
      else { f with reads := f.reads ++ [(s, (c.cells s).ver)] }
    else c)

/-- The condition of steps 1 to 4 of CheckMutation (sec-checkmutation). -/
def Core.blocked (c : Core U) (s : Sig) : Bool :=
  match c.frames with
  | [] => false
  | f :: _ => (!c.untracking || f.kind = .eager) && f.runes && f.kind.pure && !decide (s ∈ f.own)

/-- CheckMutation(s) (sec-checkmutation). -/
def check (s : Sig) : M U Unit := fun c =>
  if c.blocked s then (.error .unsafeMutation, c) else (.ok (), c)

def setCell (cells : Sig → Cell Val) (s : Sig) (x : Cell Val) : Sig → Cell Val :=
  fun s' => if s' = s then x else cells s'

/-- InternalSet(s, v) (sec-internalset): the version changes unless the values are IsStrictlyEqual, and the
    write is recorded for the run if its runes flag is true (step 8). -/
def iset (s : Sig) (v : Val) : M U Unit := fun c =>
  (.ok (),
    if Val.seq (c.cells s).val v then c
    else { c with cells := setCell c.cells s ⟨v, (c.cells s).ver + 1⟩ }.top fun f =>
      if f.runes then { f with writes := f.writes ++ [s] } else f)

/-- The value of a counter plus one (sec-incrementsource). -/
def next : Val → Val
  | .num n => .num (n + 1)
  | _ => .num 1

/-- IncrementSource(s) (sec-incrementsource). -/
def increment (s : Sig) : M U Unit := fun c => iset s (next (c.cells s).val) c

/-- Whether the run of a reaction owns the sources that it creates (step 3 of sec-createsource). -/
def Frame.owns (E : Env U) (f : Frame) : Bool := f.kind = .derived || !E.async

/-- CreateSource(v) (sec-createsource), for the source named `s`. -/
def createSource (E : Env U) (s : Sig) (v : Val) : M U Unit := fun c =>
  (.ok (), { c with cells := setCell c.cells s ⟨v, 0⟩ }.top fun f =>
    if f.owns E then { f with own := s :: f.own } else f)

/-- [[CreationRun]] of the instance `o`. -/
def Core.cre (c : Core U) (o : Nat) : Option Nat := c.insts[o]?.bind (·.cre)

/-- Whether a run can own a signal with this role: with experimental async mode on, no run owns a derived (step 3 of
    sec-createderived), so not the derived of a method of a date either. -/
def Role.ownable (E : Env U) : Role → Bool
  | .meth _ => !E.async
  | _ => true

/-- Whether the run `f` gets the new source of an instance whose [[CreationRun]] is `n`, and the change. -/
def Frame.adopt (E : Env U) (n : Option Nat) (s : Sig) (f : Frame) : Frame :=
  if n = some f.id ∧ f.owns E = true ∧ s.role.ownable E = true then { f with own := s :: f.own } else f

/-- CreateInstanceSource(object, v) (sec-createinstancesource), for the source named `s`, under both rules:
    the source is owned by the run that created the instance, if that is the current run (`written`) or
    a run in progress (`fixed`). -/
def createInstance (E : Env U) (s : Sig) (v : Val) : M U Unit := fun c =>
  let c' := { c with cells := setCell c.cells s ⟨v, 0⟩ }
  (.ok (), match E.rule with
    | .written => c'.top (Frame.adopt E (c.cre s.obj) s)
    | .fixed => { c' with frames := c'.frames.map (Frame.adopt E (c.cre s.obj) s) })

/-! ### Slots of instances -/

/-- The slots of the instance `o`; a TypeError if there is none (RequireInternalSlot). -/
def slots (o : Nat) : M U (Body U) := fun c =>
  match c.insts[o]? with
  | some i => (.ok i.body, c)
  | none => (.error .typeError, c)

def update (o : Nat) (g : Body U → Body U) : M U Unit := fun c =>
  (.ok (), { c with insts := c.insts.modify o fun i => { i with body := g i.body } })

/-- The version of a source, which no Get reads. -/
def version (s : Sig) : M U Nat := fun c => (.ok (c.cells s).ver, c)
def peek (s : Sig) : M U Val := fun c => (.ok (c.cells s).val, c)

/-- RequireInternalSlot([[KeySources]]) or RequireInternalSlot([[ValueSources]]). -/
def coll (o : Nat) : M U Coll := slots o >>= fun
  | .map m => pure m
  | .set m => pure m
  | _ => fail .typeError

def Body.onColl (g : Coll → Coll) : Body U → Body U
  | .map m => .map (g m)
  | .set m => .set (g m)
  | b => b

def Body.onDate (g : T → List (String × Nat) → T × List (String × Nat)) : Body U → Body U
  | .date t ms => .date (g t ms).1 (g t ms).2
  | b => b

def Body.onUrl (u : U) : Body U → Body U
  | .url _ p => .url u p
  | b => b

def Body.onParams (g : PList → Bool → PList × Bool) : Body U → Body U
  | .params L o upd => .params (g L upd).1 o (g L upd).2
  | b => b

/-- The new source of the key `k`: CreateInstanceSource, and its entry in [[KeySources]]. -/
def newKey (E : Env U) (o : Nat) (k v : Val) : M U Nat := fun c =>
  let n := c.gen
  let r := (createInstance E ⟨o, .key k n⟩ v >>= fun _ =>
    update o (Body.onColl fun m => { m with ks := m.ks ++ [(k, n)] })) { c with gen := n + 1 }
  (.ok n, r.2)

/-- For each element of a list, in order. -/
def each {α : Type} (f : α → M U Unit) : List α → M U Unit
  | [] => pure ()
  | a :: l => f a >>= fun _ => each f l

def when (b : Bool) (m : M U Unit) : M U Unit := if b then m else pure ()

/-- The result of a method: a value, or what an iterator, `forEach` or `getAll` gives. -/
inductive Out where
  | val (v : Val)
  | list (l : List Val)
  | pairs (l : List (Val × Val))
deriving DecidableEq, Repr

/-! ### SvelteMap and SvelteSet -/

/-- KeySource(map, key) (sec-sveltemap-keysource), and steps 4 and 5 of `SvelteSet.prototype.has`
    (sec-svelteset-has): the source of a key, created if the key is there and has none. `v` is the first
    value of the source. -/
def keySource (E : Env U) (o : Nat) (k v : Val) : M U (Option Nat) := coll o >>= fun m =>
  match alookup m.ks k with
  | some n => pure (some n)
  | none => if k ∈ akeys m.data then newKey E o k v >>= fun n => pure (some n) else pure none

/-- Get of the source of a key, or of [[VersionSource]] if the key is absent. -/
def readKey (E : Env U) (o : Nat) (k v : Val) : M U Unit := keySource E o k v >>= fun
  | some n => get ⟨o, .key k n⟩ >>= fun _ => pure ()
  | none => get ⟨o, .ver⟩ >>= fun _ => pure ()

/-- ReadAllEntries(map) (sec-sveltemap-readall). -/
def readAll (E : Env U) (o : Nat) : M U Unit :=
  get ⟨o, .ver⟩ >>= fun _ => coll o >>= fun m =>
  each (fun k => keySource E o k (.num 0) >>= fun _ => pure ()) (akeys m.data) >>= fun _ => coll o >>= fun m =>
  each (fun p => get ⟨o, .key p.1 p.2⟩ >>= fun _ => pure ()) m.ks

/-- The reading methods of a `SvelteMap` (sec-sveltemap-reading). `values` also stands for `entries`,
    `forEach` and iteration, which read the same sources. -/
def mapRead (E : Env U) (o : Nat) : SMap.Read Val → M U Out
  | .get k => readKey E o k (.num 0) >>= fun _ => coll o >>= fun m => pure (.val ((alookup m.data k).getD .undef))
  | .has k => readKey E o k (.num 0) >>= fun _ => coll o >>= fun m => pure (.val (.bool (decide (k ∈ akeys m.data))))
  | .keys => get ⟨o, .ver⟩ >>= fun _ => coll o >>= fun m => pure (.list (akeys m.data))
  | .values => readAll E o >>= fun _ => coll o >>= fun m => pure (.pairs m.data)
  | .size => get ⟨o, .size⟩ >>= fun _ => coll o >>= fun m => pure (.val (.num m.data.length))

/-- The reading methods of a `SvelteSet` without a set as the argument (sec-svelteset-reading,
    sec-svelteset-read-methods). `values` also stands for `keys`, `entries`, `forEach` and iteration. A
    set has no method `get`. -/
def setRead (E : Env U) (o : Nat) : SMap.Read Val → M U Out
  | .has k => readKey E o k (.bool true) >>= fun _ => coll o >>= fun m => pure (.val (.bool (decide (k ∈ akeys m.data))))
  | .size => get ⟨o, .size⟩ >>= fun v => pure (.val v)
  | .get _ => fail .typeError
  | _ => get ⟨o, .ver⟩ >>= fun _ => coll o >>= fun m => pure (.list (akeys m.data))

/-- The reading methods of the collection `o`. -/
def readColl (E : Env U) (o : Nat) (r : SMap.Read Val) : M U Out := slots o >>= fun
  | .map _ => mapRead E o r
  | .set _ => setRead E o r
  | _ => fail .typeError

/-- `SvelteMap.prototype.set` (sec-sveltemap-set). -/
def mapSet (E : Env U) (o : Nat) (k v : Val) : M U Out := coll o >>= fun m =>
  check ⟨o, .ver⟩ >>= fun _ =>
  update o (Body.onColl fun m => { m with data := aset m.data k v }) >>= fun _ =>
  (match alookup m.ks k with
    | none => newKey E o k (.num 0) >>= fun _ => iset ⟨o, .size⟩ (.num (aset m.data k v).length) >>= fun _ => increment ⟨o, .ver⟩
    | some n => when (!Val.seq ((alookup m.data k).getD .undef) v)
        (increment ⟨o, .key k n⟩ >>= fun _ => when E.bump (increment ⟨o, .ver⟩))) >>= fun _ =>
  pure (.val (.ref o))

/-- `delete` of a map or of a set (sec-sveltemap-delete, sec-svelteset-delete); `gone` is the value
    that the source of the key gets. -/
def collDelete (o : Nat) (k gone : Val) : M U Out := coll o >>= fun m =>
  check ⟨o, .ver⟩ >>= fun _ =>
  update o (Body.onColl fun m => { data := aerase m.data k, ks := aerase m.ks k }) >>= fun _ =>
  (match alookup m.ks k with
    | some n => iset ⟨o, .key k n⟩ gone
    | none => pure ()) >>= fun _ =>
  when (decide (k ∈ akeys m.data)) (iset ⟨o, .size⟩ (.num (aerase m.data k).length) >>= fun _ => increment ⟨o, .ver⟩) >>= fun _ =>
  pure (.val (.bool (decide (k ∈ akeys m.data))))

/-- `clear` of a map or of a set (sec-sveltemap-clear, sec-svelteset-clear). -/
def collClear (o : Nat) (gone : Val) : M U Out := coll o >>= fun m =>
  check ⟨o, .ver⟩ >>= fun _ =>
  when (!m.data.isEmpty)
    (update o (Body.onColl fun _ => { data := [], ks := [] }) >>= fun _ =>
      iset ⟨o, .size⟩ (.num 0) >>= fun _ =>
      each (fun p => iset ⟨o, .key p.1 p.2⟩ gone) m.ks >>= fun _ =>
      increment ⟨o, .ver⟩) >>= fun _ =>
  pure (.val .undef)

/-- `SvelteSet.prototype.add` (sec-svelteset-add). -/
def setAdd (o : Nat) (k : Val) : M U Out := coll o >>= fun m =>
  check ⟨o, .ver⟩ >>= fun _ =>
  when (decide (k ∉ akeys m.data))
    (update o (Body.onColl fun m => { m with data := aset m.data k .undef }) >>= fun _ =>
      iset ⟨o, .size⟩ (.num (aset m.data k .undef).length) >>= fun _ => increment ⟨o, .ver⟩) >>= fun _ =>
  pure (.val (.ref o))

/-- `SvelteMap.prototype.getOrInsert` (sec-sveltemap-getorinsert). -/
def mapGetOrInsert (E : Env U) (o : Nat) (k v : Val) : M U Out := coll o >>= fun m =>
  (if k ∈ akeys m.data then pure () else mapSet E o k v >>= fun _ => pure ()) >>= fun _ => mapRead E o (.get k)

/-- Steps 3, 3.a and 3.b of `SvelteMap.prototype.getOrInsertComputed`
    (sec-sveltemap-getorinsertcomputed): whether `callbackfn` is to be called. -/
def computedStart (o : Nat) (k : Val) : M U Bool := slots o >>= fun
  | .map m => if k ∈ akeys m.data then pure false else check ⟨o, .ver⟩ >>= fun _ => pure true
  | _ => fail .typeError

/-- Steps 3.d and 4 of `getOrInsertComputed`, after `callbackfn` returned `v`; for a key that was there,
    `v` is none and only step 4 is performed. -/
def computedEnd (E : Env U) (o : Nat) (k : Val) (v : Option Val) : M U Out :=
  (match v with
    | some v => mapSet E o k v >>= fun _ => pure ()
    | none => pure ()) >>= fun _ => mapRead E o (.get k)

/-! ### Construction -/

/-- A new instance (the next number), whose [[CreationRun]] is the current run. -/
def alloc (b : Body U) : M U Nat := fun c => (.ok c.insts.length, { c with insts := c.insts ++ [⟨c.cur, b⟩] })

/-- The sources that a constructor creates with CreateSource, with their values. -/
def Body.initial (E : Env U) : Body U → List (Role × Val)
  | .map m => [(.ver, .num 0), (.size, .num m.data.length)]
  | .set m => [(.ver, .num 0), (.size, .num m.data.length)]
  | .date t _ => [(.time, t.val)]
  | .url u _ => Comp.all.map (fun c => (.comp c, .str (E.url.get u c))) ++
      [(.href, .str (E.url.href u)), (.origin, .str (E.url.origin u))]
  | .params _ _ _ => [(.ver, .num 0)]

/-- The slots and the sources of a new instance, created together. -/
def construct (E : Env U) (b : Body U) : M U Nat := fun c =>
  let o := c.insts.length
  (.ok o, (each (fun p => createSource E ⟨o, p.1⟩ p.2) (b.initial E) (alloc b c).2).2)

/-- The arguments of a constructor: the entries of a map, the elements of a set, the time value of a
    date, the URL record of a URL, the list of search params. How the constructors compute them from
    their arguments is modelled in other packages. -/
inductive Init (U : Type) where
  | map (l : List (Val × Val))
  | set (l : List Val)
  | date (t : T)
  | url (u : U)
  | params (L : PList)

/-- `new SvelteMap(...)` and the other constructors (sec-sveltemap-constructor, sec-svelteset-constructor,
    sec-sveltedate-constructor, sec-svelteurl-constructor, sec-svelteurlsearchparams-constructor). A
    `SvelteURL` is followed by its [[SearchParams]] (step 6). -/
def new (E : Env U) : Init U → M U Out
  | .map l => construct E (.map ⟨l.foldl (fun d p => aset d p.1 p.2) [], []⟩) >>= fun o => pure (.val (.ref o))
  | .set l => construct E (.set ⟨l.foldl (fun d k => aset d k .undef) [], []⟩) >>= fun o => pure (.val (.ref o))
  | .date t => construct E (.date t []) >>= fun o => pure (.val (.ref o))
  | .url u => fun c =>
    (construct E (.url u (c.insts.length + 1)) >>= fun o =>
      construct E (.params (E.url.params u) (some o) false) >>= fun _ => pure (.val (.ref o))) c
  | .params L => construct E (.params L none false) >>= fun o => pure (.val (.ref o))

/-! ### The set methods with an argument -/

/-- The argument of a set method: an instance, or a built-in `Set` with its elements. -/
inductive Arg where
  | obj (i : Nat)
  | native (l : List Val)

def Arg.objs : Arg → List Nat
  | .obj i => [i]
  | .native _ => []

/-- Get(other, "size") (ECMA-262 GetSetRecord): NaN, and so a TypeError, for an object without it. -/
def argSize (E : Env U) : Arg → M U Int
  | .native l => pure l.length
  | .obj i => readColl E i .size >>= fun
    | .val (.num n) => pure n
    | _ => fail .typeError

/-- `other.has(k)`. -/
def argHas (E : Env U) (a : Arg) (k : Val) : M U Bool :=
  match a with
  | .native l => pure (decide (k ∈ l))
  | .obj i => readColl E i (.has k) >>= fun x => pure (decide (x = .val (.bool true)))

/-- `other.keys()`, drained. -/
def argKeys (E : Env U) : Arg → M U (List Val)
  | .native l => pure l
  | .obj i => readColl E i .keys >>= fun
    | .list l => pure l
    | _ => pure []

/-- The calls `other.has(e)` for the elements in order, until one gives `stop`: the elements with their
    results. -/
def hasLoop (E : Env U) (a : Arg) (stop : Option Bool) : List Val → M U (List (Val × Bool))
  | [] => pure []
  | e :: l => argHas E a e >>= fun b =>
    if stop = some b then pure [(e, b)] else hasLoop E a stop l >>= fun r => pure ((e, b) :: r)

/-- `new SvelteSet(result)` (step 5 of sec-svelteset-read-methods). -/
def newSet (E : Env U) (l : List Val) : M U Out := new E (.set l)

def bool (b : Bool) : M U Out := pure (.val (.bool b))

/-- The seven methods of sec-svelteset-read-methods with a set as the argument, with the steps of ECMA-262
    (`Pkg20StdlibReactivity03.runOp`): Get([[VersionSource]]), the reads of the argument, the result. -/
def setMethod (E : Env U) (o : Nat) (op : SetOp) (a : Arg) : M U Out :=
  slots o >>= fun
  | .set _ =>
    get ⟨o, .ver⟩ >>= fun _ => coll o >>= fun m =>
    argSize E a >>= fun size =>
    let O := akeys m.data
    let small := decide ((O.length : Int) ≤ size)
    (match op with
      | .union => argKeys E a >>= fun ks => newSet E (ks.foldl push O)
      | .symmetricDifference => argKeys E a >>= fun ks => newSet E (ks.foldl (symmStep O) O)
      | .intersection =>
        if small then hasLoop E a none O >>= fun h => newSet E ((h.filter (·.2)).map (·.1))
        else argKeys E a >>= fun ks => newSet E (ks.foldl (interStep O) [])
      | .difference =>
        if small then hasLoop E a none O >>= fun h => newSet E ((h.filter (!·.2)).map (·.1))
        else argKeys E a >>= fun ks => newSet E (ks.foldl (fun r k => r.filter (· ≠ k)) O)
      | .isSubsetOf => if small then hasLoop E a (some false) O >>= fun h => bool (h.all (·.2)) else bool false
      | .isSupersetOf =>
        if size ≤ O.length then argKeys E a >>= fun ks => bool (ks.all fun k => decide (k ∈ O)) else bool false
      | .isDisjointFrom =>
        if small then hasLoop E a (some true) O >>= fun h => bool (h.all (!·.2))
        else argKeys E a >>= fun ks => bool (ks.all fun k => decide (k ∉ O)))
  | _ => fail .typeError

/-! ### SvelteDate -/

/-- RequireInternalSlot([[TimeSource]]): [[DateValue]] and the deriveds. -/
def date (o : Nat) : M U (T × List (String × Nat)) := slots o >>= fun
  | .date t ms => pure (t, ms)
  | _ => fail .typeError

/-- Step 5 of a reading method (sec-sveltedate-reading): the derived of the method `m` is created if there
    is none, with the owner of CreateInstanceSource. Its first evaluation is included. -/
def newMethod (E : Env U) (o : Nat) (m : String) : M U Unit := date o >>= fun d =>
  version ⟨o, .time⟩ >>= fun n => fun c =>
    let r := (createInstance E ⟨o, .meth m⟩ (E.dres m [] d.1) >>= fun _ =>
      update o (Body.onDate fun t ms => (t, ms ++ [(m, n)]))) c
    (.ok (), r.2)

/-- UpdateDerived (sec-updatederived) of the derived of the method `m`: it is evaluated if the version of
    [[TimeSource]] is not the one that it read, and gets a new version if its value is not
    IsStrictlyEqual to the old one. The Get of [[TimeSource]] is made by the run of the derived. -/
def refresh (E : Env U) (o : Nat) (m : String) : M U Unit := date o >>= fun d =>
  version ⟨o, .time⟩ >>= fun n => fun c =>
    if alookup d.2 m = some n then (.ok (), c)
    else
      let s : Sig := ⟨o, .meth m⟩
      let v := E.dres m [] d.1
      let c' := { c with cells := if Val.seq (c.cells s).val v then c.cells else setCell c.cells s ⟨v, (c.cells s).ver + 1⟩ }
      update o (Body.onDate fun t ms => (t, if m ∈ akeys ms then aset ms m n else ms)) c'

/-- A reading method called with the arguments `args` (sec-sveltedate-reading). -/
def dateGet (E : Env U) (o : Nat) (m : String) (args : List Val) : M U Out := date o >>= fun d =>
  if args = [] then
    (if m ∈ akeys d.2 then refresh E o m else newMethod E o m) >>= fun _ =>
    get ⟨o, .meth m⟩ >>= fun v => pure (.val v)
  else get ⟨o, .time⟩ >>= fun _ => pure (.val (E.dres m args d.1))

/-- A writing method (sec-sveltedate-writing). -/
def dateSet (E : Env U) (o : Nat) (m : String) (args : List Val) : M U Out := date o >>= fun d =>
  check ⟨o, .time⟩ >>= fun _ =>
  update o (Body.onDate fun _ ms => ((E.dset m args d.1).1, ms)) >>= fun _ =>
  iset ⟨o, .time⟩ (E.dset m args d.1).1.val >>= fun _ =>
  pure (.val (E.dset m args d.1).2)

/-! ### SvelteURL and SvelteURLSearchParams -/

/-- The getters of `SvelteURL.prototype` (sec-svelteurl-getters); `href` also stands for `toString()` and
    `toJSON()`. -/
inductive URead where
  | comp (c : Comp)
  | host
  | origin
  | href
  | searchParams
deriving DecidableEq, Repr

/-- RequireInternalSlot of the slots of a `SvelteURL`: the URL record and [[SearchParams]]. -/
def url (o : Nat) : M U (U × Nat) := slots o >>= fun
  | .url u p => pure (u, p)
  | _ => fail .typeError

/-- RequireInternalSlot of the slots of a `SvelteURLSearchParams`. -/
def params (o : Nat) : M U (PList × Option Nat × Bool) := slots o >>= fun
  | .params L u upd => pure (L, u, upd)
  | _ => fail .typeError

/-- The sources that a getter reads (the table of sec-svelteurl-getters). -/
def URead.roles : URead → List Role
  | .comp c => [.comp c]
  | .host => [.comp .hostname, .comp .port]
  | .origin => [.comp .protocol, .comp .hostname, .comp .port, .origin]
  | .href => Comp.all.map .comp ++ [.href]
  | .searchParams => []

/-- A getter of `SvelteURL.prototype` (sec-svelteurl-getters). -/
def urlGet (E : Env U) (o : Nat) (r : URead) : M U Out := url o >>= fun x =>
  each (fun s => get ⟨o, s⟩ >>= fun _ => pure ()) r.roles >>= fun _ =>
  match r with
  | .comp c => peek ⟨o, .comp c⟩ >>= fun v => pure (.val v)
  | .host => pure (.val (.str (E.url.host x.1)))
  | .origin => pure (.val (.str (E.url.origin x.1)))
  | .href => pure (.val (.str (E.url.href x.1)))
  | .searchParams => pure (.val (.ref x.2))

/-- ReplaceParams(params, source) (sec-svelteurlsearchparams-replace). -/
def replaceParams (E : Env U) (p : Nat) (src : PList) : M U Unit := params p >>= fun x =>
  if x.2.2 then pure ()
  else if E.url.ser src = E.url.ser x.1 then pure ()
  else
    check ⟨p, .ver⟩ >>= fun _ =>
    update p (Body.onParams fun _ _ => (src, true)) >>= fun _ =>
    increment ⟨p, .ver⟩ >>= fun _ =>
    update p (Body.onParams fun L _ => (L, false))

/-- The first element of affected (step 3 of sec-svelteurl-setters). -/
def firstOf (s : Setter) : Comp := (affected s).headD .protocol

/-- A setter of `SvelteURL.prototype` (sec-svelteurl-setters). -/
def urlSet (E : Env U) (o : Nat) (s : Setter) (v : String) : M U Unit := url o >>= fun x =>
  check ⟨o, .comp (firstOf s)⟩ >>= fun _ =>
  let u := E.url.set x.1 s v
  update o (Body.onUrl u) >>= fun _ =>
  each (fun c => iset ⟨o, .comp c⟩ (.str (E.url.get u c))) (affected s) >>= fun _ =>
  iset ⟨o, .href⟩ (.str (E.url.href u)) >>= fun _ =>
  iset ⟨o, .origin⟩ (.str (E.url.origin u)) >>= fun _ =>
  if s = .href ∨ s = .comp .search then replaceParams E x.2 (E.url.params u) else pure ()

/-- UpdateURL(params) (sec-svelteurlsearchparams-updateurl). -/
def updateURL (E : Env U) (p : Nat) : M U Unit := params p >>= fun x =>
  match x.2.1 with
  | none => pure ()
  | some o =>
    if x.2.2 then pure ()
    else
      update p (Body.onParams fun L _ => (L, true)) >>= fun _ =>
      urlSet E o (.comp .search) (searchStr (E.url.ser x.1)) >>= fun _ =>
      update p (Body.onParams fun L _ => (L, false))

/-- The list after the built-in method (URL Standard), and whether the method notifies (step 6 of `delete`,
    step 7 of `set`). -/
def writeList (E : Env U) (L : PList) : POp → PList × Bool
  | .append n v => (L ++ [(n, v)], true)
  | .delete n ov => (pDelete L n ov, pHas L n ov)
  | .set n v => (pSet L n v, decide (pGetAll L n ≠ pGetAll (pSet L n v) n))
  | .sort => (E.url.sortL L, true)

/-- `append`, `delete`, `set` and `sort` (sec-svelteurlsearchparams-writing). -/
def parWrite (E : Env U) (p : Nat) (w : POp) : M U Out := params p >>= fun x =>
  check ⟨p, .ver⟩ >>= fun _ =>
  update p (Body.onParams fun _ upd => ((writeList E x.1 w).1, upd)) >>= fun _ =>
  when (writeList E x.1 w).2 (updateURL E p >>= fun _ => increment ⟨p, .ver⟩) >>= fun _ =>
  pure (.val .undef)

/-- The reading methods of `SvelteURLSearchParams.prototype` (sec-svelteurlsearchparams-reading); `entries`
    also stands for `forEach` and iteration. -/
inductive PRead where
  | get (n : String)
  | getAll (n : String)
  | has (n : String) (v : Option String)
  | keys
  | values
  | entries
  | toString
  | size
deriving DecidableEq, Repr

/-- The result of the built-in method (URL Standard). -/
def PRead.result (E : Env U) (L : PList) : PRead → Out
  | .get n => .val ((L.lookup n).elim .null .str)
  | .getAll n => .list ((pGetAll L n).map .str)
  | .has n v => .val (.bool (pHas L n v))
  | .keys => .list (L.map fun p => .str p.1)
  | .values => .list (L.map fun p => .str p.2)
  | .entries => .pairs (L.map fun p => (.str p.1, .str p.2))
  | .toString => .val (.str (E.url.ser L))
  | .size => .val (.num L.length)

def parRead (E : Env U) (p : Nat) (r : PRead) : M U Out := params p >>= fun _ =>
  get ⟨p, .ver⟩ >>= fun _ => params p >>= fun x => pure (r.result E x.1)

/-! ### Method calls -/

/-- A call of a method or an access to an accessor of an instance. -/
inductive Call where
  | read (r : SMap.Read Val)
  | setMethod (op : SetOp) (a : Arg)
  | set (k v : Val)
  | add (k : Val)
  | delete (k : Val)
  | clear
  | getOrInsert (k v : Val)
  | dateGet (m : String) (args : List Val)
  | dateSet (m : String) (args : List Val)
  | urlGet (r : URead)
  | urlSet (s : Setter) (v : String)
  | parRead (r : PRead)
  | parWrite (w : POp)

/-- The call `a` on the instance `o`. A method that the class does not have is a TypeError. -/
def call (E : Env U) (o : Nat) : Call → M U Out
  | .read r => readColl E o r
  | .setMethod op a => setMethod E o op a
  | .set k v => slots o >>= fun | .map _ => mapSet E o k v | _ => fail .typeError
  | .add k => slots o >>= fun | .set _ => setAdd o k | _ => fail .typeError
  | .delete k => slots o >>= fun
    | .map _ => collDelete o k (.num (-1))
    | .set _ => collDelete o k (.bool false)
    | _ => fail .typeError
  | .clear => slots o >>= fun
    | .map _ => collClear o (.num (-1))
    | .set _ => collClear o (.bool false)
    | _ => fail .typeError
  | .getOrInsert k v => slots o >>= fun | .map _ => mapGetOrInsert E o k v | _ => fail .typeError
  | .dateGet m args => dateGet E o m args
  | .dateSet m args => dateSet E o m args
  | .urlGet r => urlGet E o r
  | .urlSet s v => urlSet E o s v >>= fun _ => pure (.val .undef)
  | .parRead r => parRead E o r
  | .parWrite w => parWrite E o w

/-- The reading methods and accessors (the clauses "Reading" of chapter 20). -/
def Call.reads : Call → Bool
  | .read _ | .setMethod _ _ | .dateGet _ _ | .urlGet _ | .parRead _ => true
  | _ => false

/-- Whether the call `a` on an instance with these slots is a call of a mutating method
    (lib.reactivity.unsafe-mutation): a writing method of the class; `getOrInsert` writes only when the
    key is absent. -/
def mutates (b : Body U) : Call → Bool
  | .set _ _ => match b with | .map _ => true | _ => false
  | .add _ => match b with | .set _ => true | _ => false
  | .delete _ | .clear => match b with | .map _ | .set _ => true | _ => false
  | .getOrInsert k _ => match b with | .map m => decide (k ∉ akeys m.data) | _ => false
  | .dateSet _ _ => match b with | .date _ _ => true | _ => false
  | .urlSet _ _ => match b with | .url _ _ => true | _ => false
  | .parWrite _ => match b with | .params _ _ _ => true | _ => false
  | _ => false

/-! ### User code -/

/-- A run that has ended: its number, the kind and the runes flag of its reaction, its owned sources, the
    dependencies and the writes that it recorded, and the state right after it. -/
structure Ended (U : Type) where
  id : Nat
  kind : Kind
  runes : Bool
  own : List Sig
  reads : List (Sig × Nat)
  writes : List Sig
  fin : Core U

/-- What happened, in order: a run began; a method was called, with the state before it, its result and
    the state after it (`computed` is `getOrInsertComputed`); the callback of `getOrInsertComputed` was
    called; a run ended. -/
inductive Ev (U : Type) where
  | began (id : Nat) (κ : Kind)
  | call (pre : Core U) (o : Nat) (a : Call) (res : Except Err Out) (post : Core U)
  | computed (pre : Core U) (o : Nat) (k : Val) (res : Except Err Out) (post : Core U)
  | called (o : Nat) (k : Val)
  | ended (r : Ended U)

/-- The state of a program: that of the agent, and what happened. -/
structure St (U : Type) where
  c : Core U
  tr : List (Ev U)

/-- User code: it returns or throws; it constructs an instance; it calls a method, and goes on with
    the result or the exception; it calls `getOrInsertComputed` with the callback `f`; it calls
    `untrack(b)`; it runs another reaction with the function `b` (a derived that it reads for the first
    time, a child effect) to its end. -/
inductive Code (U : Type) where
  | ret (v : Val)
  | throw (e : Err)
  | new (i : Init U) (k : Except Err Out → Code U)
  | call (o : Nat) (a : Call) (k : Except Err Out → Code U)
  | computed (o : Nat) (key : Val) (f : Val → Code U) (k : Except Err Out → Code U)
  | untrack (b : Code U) (k : Except Err Val → Code U)
  | run (κ : Kind) (runes : Bool) (b : Code U) (k : Except Err Val → Code U)

/-- Code that has been started: it completes and changes the state. -/
abbrev Act (U : Type) := St U → Except Err Val × St U

/-- `getOrInsertComputed(k, F)` (sec-sveltemap-getorinsertcomputed) for a callable `F`. -/
def computed (E : Env U) (o : Nat) (k : Val) (F : Val → Act U) (s : St U) : Except Err Out × St U :=
  match computedStart o k s.c with
  | (.error e, c) => (.error e, { s with c })
  | (.ok false, c) => let r := computedEnd E o k none c; (r.1, { s with c := r.2 })
  | (.ok true, c) =>
    match F k ⟨c, s.tr ++ [.called o k]⟩ with
    | (.error e, s) => (.error e, s)
    | (.ok v, s) => let r := computedEnd E o k (some v) s.c; (r.1, { s with c := r.2 })

/-- Untrack(fn) (sec-untrack). -/
def untrack (F : Act U) (s : St U) : Except Err Val × St U :=
  let r := F { s with c := { s.c with untracking := true } }
  (r.1, { r.2 with c := { r.2.c with untracking := s.c.untracking } })

/-- The start of a run (sec-updatereaction): ActiveReaction is the reaction, Untracking is false. -/
def Core.enter (c : Core U) (κ : Kind) (runes : Bool) : Core U :=
  { c with frames := ⟨c.nextRun, κ, runes, [], [], []⟩ :: c.frames, untracking := false, nextRun := c.nextRun + 1 }

/-- The end of a run (sec-updatereaction): ActiveReaction and Untracking are those from before; the
    writes of a run that ended normally count as writes of the enclosing run. -/
def Core.leave (c : Core U) (untracking ok : Bool) : Core U :=
  let ws := match c.frames with
    | f :: _ => if ok then f.writes else []
    | [] => []
  { c with frames := c.frames.tail, untracking }.top fun f => { f with writes := f.writes ++ ws }

/-- A run of a reaction with the function `F`, from its start to its end. -/
def runReaction (κ : Kind) (runes : Bool) (F : Act U) (s : St U) : Except Err Val × St U :=
  let r := F ⟨s.c.enter κ runes, s.tr ++ [.began s.c.nextRun κ]⟩
  let c := r.2.c.leave s.c.untracking r.1.isOk
  let rec' : Ended U := match r.2.c.frames with
    | f :: _ => ⟨f.id, f.kind, f.runes, f.own, f.reads, f.writes, c⟩
    | [] => ⟨s.c.nextRun, κ, runes, [], [], [], c⟩
  (r.1, ⟨c, r.2.tr ++ [.ended rec']⟩)

/-- The execution of user code. -/
def exec (E : Env U) : Code U → Act U
  | .ret v, s => (.ok v, s)
  | .throw e, s => (.error e, s)
  | .new i k, s => let r := new E i s.c; exec E (k r.1) { s with c := r.2 }
  | .call o a k, s =>
    let r := call E o a s.c
    exec E (k r.1) ⟨r.2, s.tr ++ [.call s.c o a r.1 r.2]⟩
  | .computed o key f k, s =>
    let r := computed E o key (fun v => exec E (f v)) s
    exec E (k r.1) ⟨r.2.c, r.2.tr ++ [.computed s.c o key r.1 r.2.c]⟩
  | .untrack b k, s => let r := untrack (exec E b) s; exec E (k r.1) r.2
  | .run κ runes b k, s => let r := runReaction κ runes (exec E b) s; exec E (k r.1) r.2

/-! ### Effects and flushes -/

/-- The version of a source for IsDirty (sec-isdirty): the derived of a date method is brought up to date
    first. -/
def Core.fresh (E : Env U) (c : Core U) (s : Sig) : Nat × Core U :=
  match s.role with
  | .meth m => let r := refresh E s.obj m c; ((r.2.cells s).ver, r.2)
  | _ => ((c.cells s).ver, c)

/-- The writes of a run that make the reaction depend on a changed source at the end of the run
    (ScheduleSelfInvalidation, ReachSelfInvalidation, sec-reactivity-self-invalidation): the run read the
    source itself, or, for [[TimeSource]], the derived of a method whose version, brought up to date, is
    not the one that the run saw. Step 1.a (owned sources are skipped) is left out, so that these are at
    least the writes that the specification lets schedule the reaction. -/
def Ended.causes (E : Env U) (r : Ended U) : List Sig :=
  if r.runes then r.writes.filter fun s => r.reads.any fun x =>
    x.1 = s || (s.role = .time && x.1.obj = s.obj && (r.fin.fresh E x.1).1 ≠ x.2)
  else []

/-- Whether ScheduleSelfInvalidation (sec-scheduleselfinvalidation) schedules the reaction at the end of the run, where
    `reach s` tells whether ReachSelfInvalidation (sec-reachselfinvalidation) finds the reaction from the source `s`:
    because the run read `s`, or through any deriveds, also ones that were created outside the run. Step 1.a skips the
    owned sources. The other conditions of the operation can only prevent it. -/
def Ended.selfInvalidates (E : Env U) (r : Ended U) (reach : Sig → Bool) : Bool :=
  r.runes && r.writes.any fun s => !(!E.async && decide (s ∈ r.own)) && reach s

/-- An effect of the program: the kind, the runes flag, the function (its code may depend on the number of
    runs so far, as with a variable that counts them), the number of runs, whether it was scheduled by its
    last run, and its dependencies. -/
structure Rx (U : Type) where
  kind : Kind
  runes : Bool
  body : Nat → Code U
  runs : Nat
  again : Bool
  deps : List (Sig × Nat)

structure Sys (U : Type) where
  s : St U
  rs : List (Rx U)

/-- IsDirty (sec-isdirty). -/
def dirty (E : Env U) (c : Core U) : List (Sig × Nat) → Bool × Core U
  | [] => (false, c)
  | x :: l => let r := c.fresh E x.1; if r.1 ≠ x.2 then (true, r.2) else dirty E r.2 l

def lastEnded : List (Ev U) → Option (Ended U)
  | [] => none
  | e :: l => match lastEnded l with
    | some r => some r
    | none => match e with
      | .ended r => some r
      | _ => none

/-- A run of an effect. It is scheduled again if `causes` is not empty; otherwise its status is clean, and
    a later change of a dependency makes it dirty. -/
def Rx.run (E : Env U) (x : Rx U) (s : St U) : Rx U × St U :=
  let r := runReaction x.kind x.runes (exec E (x.body x.runs)) s
  match lastEnded r.2.tr with
  | some e =>
    let again := !(e.causes E).isEmpty
    ({ x with runs := x.runs + 1, again, deps := e.reads.map fun d => (d.1, if again then d.2 else (r.2.c.cells d.1).ver) }, r.2)
  | none => (x, r.2)

/-- One pass over the effects in order: those that have not run, were scheduled, or are dirty, run. The
    Boolean tells whether one ran. -/
def pass (E : Env U) (s : St U) : List (Rx U) → Bool × St U × List (Rx U)
  | [] => (false, s, [])
  | x :: xs =>
    let d := if x.runs = 0 || x.again then (true, s.c) else dirty E s.c x.deps
    let s := { s with c := d.2 }
    let y := if d.1 then x.run E s else (x, s)
    let r := pass E y.2 xs
    (d.1 || r.1, r.2.1, y.1 :: r.2.2)

/-- Flush() (sec-flush): passes until no effect runs, at most `n` (then `effect_update_depth_exceeded`, the
    Boolean is false). -/
def flush (E : Env U) : Nat → Sys U → Bool × Sys U
  | 0, σ => (false, σ)
  | n + 1, σ =>
    let r := pass E σ.s σ.rs
    if r.1 then flush E n ⟨r.2.1, r.2.2⟩ else (true, ⟨r.2.1, r.2.2⟩)

/-- A statement of the program: code outside every reaction (an event handler), or the creation of an
    effect. -/
inductive Stmt (U : Type) where
  | act (b : Code U)
  | effect (κ : Kind) (runes : Bool) (body : Nat → Code U)

/-- The number of passes of a flush. -/
def passes : Nat := 20

/-- A statement and the flush after it; the Boolean tells whether the flush ended. -/
def Sys.step (E : Env U) (σ : Sys U) : Stmt U → Bool × Sys U
  | .act b => flush E passes { σ with s := (exec E b σ.s).2 }
  | .effect κ runes body => flush E passes { σ with rs := σ.rs ++ [⟨κ, runes, body, 0, false, []⟩] }

/-- A program over the statements, from the start: no instance, no reaction. -/
def Sys.init : Sys U :=
  { s := { c := { insts := [], cells := fun _ => ⟨.undef, 0⟩, gen := 0, frames := [], untracking := false, nextRun := 0 }, tr := [] },
    rs := [] }

def Sys.run (E : Env U) (σ : Sys U) (p : List (Stmt U)) : Sys U := p.foldl (fun σ x => (σ.step E x).2) σ

end Pkg20StdlibReactivity04
end SvelteStdlib
