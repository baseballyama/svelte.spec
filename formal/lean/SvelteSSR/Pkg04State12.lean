/-
  Annex D.7 (SvelteSSR), package 04-state-12: state on the server (sec-state-runtime-server, sec-state-fields-runtime-server,
  sec-state-snapshot-runtime, sec-state-eager-runtime-server).

  A component is a script (declarations and expression statements) and a template. The language of the script has variables,
  functions, objects, arrays, classes with fields and a constructor, and the rune calls `$state`, `$state.raw`, `$state.eager` and
  `$state.snapshot` as expressions at any position (a declaration, a field, an argument, a template expression).

  * `evalE`, `eval`: the evaluation, on a memory of variables (`cells`) and objects (`objs`). Every write is also an event
    of a trace (`Ev`), so that "the value assigned last" can be said without the memory.
  * `clone`, `snapshot`: Clone and Snapshot (sec-snapshot-clone, sec-snapshot).
  * `render`, `component`: the template, which is evaluated after the script (sec-render).
  * `Exp.erase`: the program with `$state(e)`, `$state.raw(e)` and `$state.eager(e)` replaced by `e`.

  JavaScript enters as the operators, ToBoolean and ToString of `Prog`.

  Simplifications: no exceptions (`none` is a program that the model does not describe: an undeclared name, a property of a
  value that is no object, a hole in an array, or recursion deeper than the bound); no Map, Set, Date, EventTarget and
  `toJSON` in snapshots; the code of a class uses only `this` and its parameter; a private name is a property whose key begins with `#`,
  which neither a snapshot nor an enumeration sees; state is given back as the value itself, not as a proxy
  (implementation-defined, sec-annex-e-04-state); an each block has no index and no key.
-/
import SvelteSSR.Serialize

namespace SvelteSSR.Pkg04State12

/-- What a scope binds: names to variables. -/
abbrev Env := List (String × Nat)

/-- A JavaScript value: a primitive, an object by its address, or a function (its code and its scope). -/
inductive Val where
  | undef | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | ref (a : Nat)
  | fn (i : Nat) (env : Env)
  deriving DecidableEq, Repr, Inhabited

inductive Kind where
  | arr | plain
  | inst (c : Nat)
  deriving DecidableEq, Repr

abbrev Props := List (String × Val)

structure Obj where
  kind : Kind
  props : Props
  deriving DecidableEq, Repr

abbrev Heap := List Obj

/-- Expressions. A statement is an expression whose value is not used. -/
inductive Exp where
  | lit (v : Val)
  | var (x : String)
  | bin (op : String) (a b : Exp)
  | cond (c a b : Exp)
  | seq (a b : Exp)
  /-- `const x = e; b` in a function -/
  | letIn (x : String) (e b : Exp)
  /-- `x = e` -/
  | asg (x : String) (e : Exp)
  /-- `[]` or `{}` -/
  | obj (arr : Bool)
  /-- the literal `o` with one more property -/
  | fld (o : Exp) (k : String) (e : Exp)
  | get (o : Exp) (k : String)
  /-- `o.k = e` -/
  | set (o : Exp) (k : String) (e : Exp)
  | push (o e : Exp)
  | func (i : Nat)
  | call (f a : Exp)
  /-- `new C(a)` -/
  | new (c : Nat) (a : Exp)
  /-- `o.m(a)`, a method of the class of `o` -/
  | method (o : Exp) (m : String) (a : Exp)
  | log (e : Exp)
  /-- `$state(e)`, or `$state.raw(e)` -/
  | state (raw : Bool) (e : Exp)
  /-- `$state.eager(e)` -/
  | eager (e : Exp)
  /-- `$state.snapshot(e)`; `ign`: a `svelte-ignore state_snapshot_uncloneable` comment covers it -/
  | snap (ign : Bool) (e : Exp)
  deriving Repr

/-- The code of a function: its parameter and its body. -/
structure Fn where
  param : String
  body : Exp

/-- A class: its fields in order, its constructor, and its methods. A state field is a field whose initializer is a rune call, or
  an assignment `this.k = $state(e)` in the constructor (sec-state-fields). -/
structure Cls where
  fields : List (String × Exp)
  ctor : Fn
  methods : List (String × Fn)

structure Prog where
  code : List Fn
  classes : List Cls
  /-- development mode -/
  dev : Bool
  bin : String → Val → Val → Option Val
  truthy : Val → Bool
  toStr : Val → String

/-- What happens in a run: a variable or a property is written, an object is created with its properties, a value is logged, the
  template expression number `i` is evaluated, a warning `state_snapshot_uncloneable` is emitted. -/
inductive Ev where
  | cell (c : Nat) (v : Val)
  | prop (a : Nat) (k : String) (v : Val)
  | made (a : Nat) (ps : Props)
  | log (v : Val)
  | site (i : Nat)
  | warn
  deriving DecidableEq, Repr

/-- The memory, and the trace, newest event first. -/
structure S where
  cells : List Val
  objs : Heap
  tr : List Ev
  deriving Repr

def S.init : S := ⟨[], [], []⟩

def S.emit (s : S) (e : Ev) : S := { s with tr := e :: s.tr }

/-- A new variable. -/
def S.declare (s : S) (v : Val) : Nat × S := (s.cells.length, { s with cells := s.cells ++ [v], tr := .cell s.cells.length v :: s.tr })

def S.assign (s : S) (c : Nat) (v : Val) : Option S :=
  if c < s.cells.length then some { s with cells := s.cells.set c v, tr := .cell c v :: s.tr } else none

def S.make (s : S) (k : Kind) : Nat × S := (s.objs.length, { s with objs := s.objs ++ [⟨k, []⟩], tr := .made s.objs.length [] :: s.tr })

/-- Set a property: an existing one in its place, a new one at the end. -/
def upsert : Props → String → Val → Props
  | [], k, v => [(k, v)]
  | p :: ps, k, v => if k == p.1 then (k, v) :: ps else p :: upsert ps k v

/-- `o.k = v`. An element after the end of an array, and an assignment to the length of an array, are not described. -/
def S.put (s : S) (o : Val) (k : String) (v : Val) : Option S :=
  match o with
  | .ref a => match s.objs[a]? with
    | some ob =>
      if ob.kind = .arr ∧ (k = "length" ∨ ((ob.props.lookup k).isNone ∧ k ≠ toString ob.props.length)) then none
      else some { s with objs := s.objs.set a { ob with props := upsert ob.props k v }, tr := .prop a k v :: s.tr }
    | none => none
  | _ => none

/-- `o.k`. -/
def S.read (s : S) (o : Val) (k : String) : Option Val :=
  match o with
  | .ref a => (s.objs[a]?).map (fun ob =>
      if ob.kind = .arr ∧ k = "length" then .int ob.props.length else (ob.props.lookup k).getD .undef)
  | _ => none

/-! ## Snapshots -/

/-- A property that a snapshot sees: private names are no properties of an object. -/
def pub (p : String × Val) : Bool := !p.1.startsWith "#"

/-- The kind of a copy: a class instance becomes a plain object (HTML, StructuredSerializeInternal). -/
def Kind.copy : Kind → Kind
  | .arr => .arr
  | _ => .plain

/-- The result of Clone: a value, the objects, the Map `cloned`, and whether a value could not be cloned; an exception
  (DataCloneError) of the structured clone; or the bound of the recursion. -/
inductive CR (α : Type) where
  | ok (v : α) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool)
  | fail
  | stop

/-- The copies of the properties of an object, in order; `f` is Clone. -/
def cloneProps (f : Val → Heap → List (Nat × Nat) → Bool → CR Val) : Props → Heap → List (Nat × Nat) → Bool → CR Props
  | [], h, cl, bad => .ok [] h cl bad
  | (k, v) :: ps, h, cl, bad =>
    match f v h cl bad with
    | .ok v' h' cl' bad' =>
      match cloneProps f ps h' cl' bad' with
      | .ok ps' h'' cl'' bad'' => .ok ((k, v') :: ps') h'' cl'' bad''
      | .fail => .fail
      | .stop => .stop
    | .fail => .fail
    | .stop => .stop

/-- Clone (sec-snapshot-clone), and with `st` the structured clone (HTML, structuredClone) of step 3, which has its own memory of
  copies and fails for a function. `h0` are the objects at the call, which Clone does not change; the copies are
  added to `h`. An array or plain object that has a copy already gives this copy, so cycles are preserved. A value that cannot be
  cloned is returned as it is (step 4). -/
def clone (h0 : Heap) : Nat → Bool → Val → Heap → List (Nat × Nat) → Bool → CR Val
  | 0, _, _, _, _, _ => .stop
  | n + 1, st, v, h, cl, bad =>
    match v with
    | .ref a =>
      match cl.lookup a with
      | some b => .ok (.ref b) h cl bad
      | none =>
        match h0[a]? with
        | none => .stop
        | some o =>
          if (o.kind ≠ .arr ∧ o.kind ≠ .plain) ∧ st = false then
            match clone h0 n true (.ref a) h [] bad with
            | .ok v' h' _ bad' => .ok v' h' cl bad'
            | .fail => .ok (.ref a) h cl true
            | .stop => .stop
          else
            match cloneProps (clone h0 n st) (o.props.filter pub) (h ++ [⟨o.kind.copy, []⟩]) ((a, h.length) :: cl) bad with
            | .ok ps h' cl' bad' => .ok (.ref h.length) (h'.set h.length ⟨o.kind.copy, ps⟩) cl' bad'
            | .fail => .fail
            | .stop => .stop
    | .fn _ _ => if st then .fail else .ok v h cl true
    | _ => .ok v h cl bad

/-- The events of the creation of `os` from the address `a` on. -/
def madeAll (a : Nat) : Heap → List Ev → List Ev
  | [], tr => tr
  | o :: os, tr => madeAll (a + 1) os (.made a o.props :: tr)

/-- Snapshot(value, warn) (sec-snapshot). -/
def snapshot (dev ign : Bool) (v : Val) (s : S) : Option (Val × S) :=
  match clone s.objs (2 * s.objs.length + 3) false v s.objs [] false with
  | .ok v' h _ bad =>
    let tr := madeAll s.objs.length (h.drop s.objs.length) s.tr
    some (v', { s with objs := h, tr := if bad && dev && !ign then .warn :: tr else tr })
  | _ => none

/-! ## Evaluation -/

abbrev Eval := Env → Exp → S → Option (Val × S)

/-- A call of a function: its parameter is a new variable. -/
def callFn (ev : Eval) (f : Fn) (env : Env) (a : Val) (s : S) : Option (Val × S) :=
  let (c, s) := s.declare a
  ev ((f.param, c) :: env) f.body s

/-- The initializers of the fields of an instance, in order. -/
def initFields (ev : Eval) (env : Env) (o : Val) : List (String × Exp) → S → Option S
  | [], s => some s
  | (k, e) :: fs, s => (ev env e s).bind (fun (v, s) => (s.put o k v).bind (initFields ev env o fs))

/-- The evaluation of an expression; `ev` evaluates the code of functions and classes. On the server, `$state(e)`, `$state.raw(e)` and
  `$state.eager(e)` are evaluated by evaluating `e`; `$state.snapshot(e)` takes the snapshot of the value of `e`, at every
  position (sec-state-runtime-server, sec-state-eager-runtime-server, sec-state-snapshot-runtime). -/
def evalE (P : Prog) (ev : Eval) (env : Env) : Exp → S → Option (Val × S)
  | .lit v, s => some (v, s)
  | .var x, s => (env.lookup x).bind (fun c => (s.cells[c]?).map (·, s))
  | .bin op a b, s => (evalE P ev env a s).bind (fun (v, s) => (evalE P ev env b s).bind (fun (w, s) => (P.bin op v w).map (·, s)))
  | .cond c a b, s => (evalE P ev env c s).bind (fun (v, s) => if P.truthy v then evalE P ev env a s else evalE P ev env b s)
  | .seq a b, s => (evalE P ev env a s).bind (fun (_, s) => evalE P ev env b s)
  | .letIn x e b, s => (evalE P ev env e s).bind (fun (v, s) => let (c, s) := s.declare v; evalE P ev ((x, c) :: env) b s)
  | .asg x e, s => (evalE P ev env e s).bind (fun (v, s) => (env.lookup x).bind (fun c => (s.assign c v).map (v, ·)))
  | .obj arr, s => let (a, s) := s.make (if arr then .arr else .plain); some (.ref a, s)
  | .fld o k e, s => (evalE P ev env o s).bind (fun (o, s) => (evalE P ev env e s).bind (fun (v, s) => (s.put o k v).map (o, ·)))
  | .get o k, s => (evalE P ev env o s).bind (fun (o, s) => (s.read o k).map (·, s))
  | .set o k e, s => (evalE P ev env o s).bind (fun (o, s) => (evalE P ev env e s).bind (fun (v, s) => (s.put o k v).map (v, ·)))
  | .push o e, s => (evalE P ev env o s).bind (fun (o, s) => (evalE P ev env e s).bind (fun (v, s) =>
      match s.read o "length" with
      | some (.int n) => (s.put o (toString n) v).map (.int (n + 1), ·)
      | _ => none))
  | .func i, s => some (.fn i env, s)
  | .call f a, s => (evalE P ev env f s).bind (fun (f, s) => (evalE P ev env a s).bind (fun (v, s) =>
      match f with
      | .fn i env' => (P.code[i]?).bind (fun f => callFn ev f env' v s)
      | _ => none))
  | .new c a, s => (evalE P ev env a s).bind (fun (v, s) => (P.classes[c]?).bind (fun cl =>
      let (o, s) := s.make (.inst c)
      let (t, s) := s.declare (.ref o)
      (initFields ev [("this", t)] (.ref o) cl.fields s).bind (fun s =>
        (callFn ev cl.ctor [("this", t)] v s).map (fun (_, s) => (.ref o, s)))))
  | .method o m a, s => (evalE P ev env o s).bind (fun (o, s) => (evalE P ev env a s).bind (fun (v, s) =>
      match o with
      | .ref a => match s.objs[a]? with
        | some ⟨.inst c, _⟩ => ((P.classes[c]?).bind (fun cl => cl.methods.lookup m)).bind (fun f =>
            let (t, s) := s.declare o
            callFn ev f [("this", t)] v s)
        | _ => none
      | _ => none))
  | .log e, s => (evalE P ev env e s).map (fun (v, s) => (.undef, s.emit (.log v)))
  | .state _ e, s => evalE P ev env e s
  | .eager e, s => evalE P ev env e s
  | .snap ign e, s => (evalE P ev env e s).bind (fun (v, s) => snapshot P.dev ign v s)

/-- The evaluation, with calls at most `n` deep. -/
def eval (P : Prog) : Nat → Eval
  | 0 => fun env e s => evalE P (fun _ _ _ => none) env e s
  | n + 1 => fun env e s => evalE P (eval P n) env e s

/-! ## Components -/

/-- A statement of the script: a declaration `let x = e` or `const x = e`, or an expression statement. -/
inductive Stm where
  | decl (x : String) (e : Exp)
  | exp (e : Exp)
  deriving Repr

/-- The script: the scope that it leaves. -/
def script (P : Prog) (n : Nat) : List Stm → Env → S → Option (Env × S)
  | [], env, s => some (env, s)
  | .decl x e :: ss, env, s => (eval P n env e s).bind (fun (v, s) => let (c, s) := s.declare v; script P n ss ((x, c) :: env) s)
  | .exp e :: ss, env, s => (eval P n env e s).bind (fun (_, s) => script P n ss env s)

/-- An attribute `name={e}`; `i` is the number of the expression. -/
structure Attr where
  name : String
  i : Nat
  e : Exp
  deriving Repr

/-- The template: text, an expression tag, an element, an if block, a block `{#each e as x}body{:else}els{/each}`, each followed by the rest. -/
inductive Tpl where
  | nil
  | text (t : String) (k : Tpl)
  | expr (i : Nat) (e : Exp) (k : Tpl)
  | el (tag : String) (attrs : List Attr) (kids k : Tpl)
  | ifb (i : Nat) (c : Exp) (a b k : Tpl)
  | each (i : Nat) (e : Exp) (x : String) (body els k : Tpl)
  deriving Repr

/-- The text of an expression tag: nothing for `null` and `undefined` (markup.expression-tag.server). -/
def text (P : Prog) : Val → String
  | .undef | .null => ""
  | v => String.ofList (escText (P.toStr v).toList)

/-- An attribute: nothing for `null` and `undefined` (sec-serializeattribute). -/
def attr (P : Prog) (name : String) : Val → String
  | .undef | .null => ""
  | v => " " ++ name ++ "=\"" ++ String.ofList (escAttr (P.toStr v).toList) ++ "\""

/-- The evaluation of the template expression number `i`. -/
def site (P : Prog) (n : Nat) (env : Env) (i : Nat) (e : Exp) (s : S) : Option (Val × S) := eval P n env e (s.emit (.site i))

def renderAttrs (P : Prog) (n : Nat) (env : Env) : List Attr → S → Option (String × S)
  | [], s => some ("", s)
  | a :: as, s => (site P n env a.i a.e s).bind (fun (v, s) => (renderAttrs P n env as s).map (fun (t, s) => (attr P a.name v ++ t, s)))

/-- The items of the collection of an each block (EachCollectionToList): none for `null` and `undefined`, and the elements of an array. Other
  values are not described. -/
def items (s : S) : Val → Option (List Val)
  | .undef | .null => some []
  | .ref a => (s.objs[a]?).bind (fun o => if o.kind = .arr then some (o.props.map (·.2)) else none)
  | _ => none

/-- The body of an each block for each item, in order; `f` renders it for one item. -/
def renderItems (f : Val → S → Option (String × S)) : List Val → S → Option (String × S)
  | [], s => some ("", s)
  | v :: vs, s => (f v s).bind (fun (t, s) => (renderItems f vs s).map (fun (r, s) => (t ++ r, s)))

/-- The server rendering of a template (sec-render). -/
def render (P : Prog) (n : Nat) : Env → Tpl → S → Option (String × S)
  | _, .nil, s => some ("", s)
  | env, .text t k, s => (render P n env k s).map (fun (r, s) => (String.ofList (escText t.toList) ++ r, s))
  | env, .expr i e k, s => (site P n env i e s).bind (fun (v, s) => (render P n env k s).map (fun (r, s) => (text P v ++ r, s)))
  | env, .el tag as kids k, s => (renderAttrs P n env as s).bind (fun (a, s) => (render P n env kids s).bind (fun (c, s) =>
      (render P n env k s).map (fun (r, s) => ("<" ++ tag ++ a ++ ">" ++ c ++ "</" ++ tag ++ ">" ++ r, s))))
  | env, .ifb i c a b k, s => (site P n env i c s).bind (fun (v, s) => (if P.truthy v then render P n env a s else render P n env b s).bind (fun (c, s) =>
      (render P n env k s).map (fun (r, s) => (c ++ r, s))))
  | env, .each i e x body els k, s => (site P n env i e s).bind (fun (v, s) => (items s v).bind (fun vs =>
      (match vs with
        | [] => render P n env els s
        | vs => renderItems (fun w s => render P n ((x, (s.declare w).1) :: env) body (s.declare w).2) vs s).bind (fun (c, s) =>
      (render P n env k s).map (fun (r, s) => (c ++ r, s)))))

structure Comp where
  script : List Stm
  tpl : Tpl

/-- The server rendering of a component: the script, then the template in its scope (sec-render). -/
def component (P : Prog) (n : Nat) (C : Comp) : Option (String × S) :=
  (script P n C.script [] S.init).bind (fun (env, s) => render P n env C.tpl s)

/-! ## The program without the runes -/

/-- `$state(e)`, `$state.raw(e)` and `$state.eager(e)` replaced by `e`: the ordinary JavaScript program. A snapshot stays, as a
  call of the function that clones. -/
def Exp.erase : Exp → Exp
  | .state _ e => e.erase
  | .eager e => e.erase
  | .lit v => .lit v
  | .var x => .var x
  | .bin op a b => .bin op a.erase b.erase
  | .cond c a b => .cond c.erase a.erase b.erase
  | .seq a b => .seq a.erase b.erase
  | .letIn x e b => .letIn x e.erase b.erase
  | .asg x e => .asg x e.erase
  | .obj arr => .obj arr
  | .fld o k e => .fld o.erase k e.erase
  | .get o k => .get o.erase k
  | .set o k e => .set o.erase k e.erase
  | .push o e => .push o.erase e.erase
  | .func i => .func i
  | .call f a => .call f.erase a.erase
  | .new c a => .new c a.erase
  | .method o m a => .method o.erase m a.erase
  | .log e => .log e.erase
  | .snap ign e => .snap ign e.erase

def Fn.erase (f : Fn) : Fn := ⟨f.param, f.body.erase⟩
def Cls.erase (c : Cls) : Cls := ⟨c.fields.map (fun p => (p.1, p.2.erase)), c.ctor.erase, c.methods.map (fun p => (p.1, p.2.erase))⟩
def Prog.erase (P : Prog) : Prog := { P with code := P.code.map Fn.erase, classes := P.classes.map Cls.erase }
def Stm.erase : Stm → Stm
  | .decl x e => .decl x e.erase
  | .exp e => .exp e.erase
def Attr.erase (a : Attr) : Attr := { a with e := a.e.erase }
def Tpl.erase : Tpl → Tpl
  | .nil => .nil
  | .text t k => .text t k.erase
  | .expr i e k => .expr i e.erase k.erase
  | .el tag as kids k => .el tag (as.map Attr.erase) kids.erase k.erase
  | .ifb i c a b k => .ifb i c.erase a.erase b.erase k.erase
  | .each i e x body els k => .each i e.erase x body.erase els.erase k.erase
def Comp.erase (C : Comp) : Comp := ⟨C.script.map Stm.erase, C.tpl.erase⟩

/-- Whether the code has a rune call `$state`, `$state.raw` or `$state.eager`. -/
def Exp.stateful : Exp → Bool
  | .state _ _ => true
  | .eager _ => true
  | .bin _ a b => a.stateful || b.stateful
  | .cond c a b => c.stateful || a.stateful || b.stateful
  | .seq a b => a.stateful || b.stateful
  | .letIn _ e b => e.stateful || b.stateful
  | .asg _ e => e.stateful
  | .fld o _ e => o.stateful || e.stateful
  | .get o _ => o.stateful
  | .set o _ e => o.stateful || e.stateful
  | .push o e => o.stateful || e.stateful
  | .call f a => f.stateful || a.stateful
  | .new _ a => a.stateful
  | .method o _ a => o.stateful || a.stateful
  | .log e => e.stateful
  | .snap _ e => e.stateful
  | _ => false

/-! ## What the trace says -/

/-- The value written last to the variable `c`. -/
def lastCell : List Ev → Nat → Option Val
  | [], _ => none
  | .cell c' v :: tr, c => if c' = c then some v else lastCell tr c
  | _ :: tr, c => lastCell tr c

/-- The value written last to the property `k` of the object `a`: by an assignment, or when the object was created. -/
def lastProp : List Ev → Nat → String → Option Val
  | [], _, _ => none
  | .prop a' k' v :: tr, a, k => if a' = a ∧ k' = k then some v else lastProp tr a k
  | .made a' ps :: tr, a, k => if a' = a then ps.lookup k else lastProp tr a k
  | _ :: tr, a, k => lastProp tr a k

def Ev.siteOf : Ev → Option Nat
  | .site i => some i
  | _ => none

/-- The template expressions that were evaluated, in order. -/
def sites (tr : List Ev) : List Nat := (tr.filterMap Ev.siteOf).reverse

def logs (tr : List Ev) : List Val := (tr.filterMap (fun e => match e with | .log v => some v | _ => none)).reverse

/-- The expressions of a template, in document order, each one time. -/
def Tpl.occs : Tpl → List Nat
  | .nil => []
  | .text _ k => k.occs
  | .expr i _ k => i :: k.occs
  | .el _ as kids k => as.map (·.i) ++ kids.occs ++ k.occs
  | .ifb i _ a b k => i :: a.occs ++ b.occs ++ k.occs
  | .each i _ _ body els k => i :: body.occs ++ els.occs ++ k.occs

/-- The template expressions that one rendering evaluates, in document order: an expression one time; of an if block the condition and
  one branch; of an each block the collection, and the body one time for each item (or the else fragment). -/
inductive Path : Tpl → List Nat → Prop
  | nil : Path .nil []
  | text {t : String} {k : Tpl} {M : List Nat} : Path k M → Path (.text t k) M
  | expr {i : Nat} {e : Exp} {k : Tpl} {M : List Nat} : Path k M → Path (.expr i e k) (i :: M)
  | el {tag : String} {as : List Attr} {kids k : Tpl} {L M : List Nat} : Path kids L → Path k M →
      Path (.el tag as kids k) (as.map (·.i) ++ L ++ M)
  | ift {i : Nat} {c : Exp} {a b k : Tpl} {L M : List Nat} : Path a L → Path k M → Path (.ifb i c a b k) (i :: L ++ M)
  | iff {i : Nat} {c : Exp} {a b k : Tpl} {L M : List Nat} : Path b L → Path k M → Path (.ifb i c a b k) (i :: L ++ M)
  | each {i : Nat} {e : Exp} {x : String} {body els k : Tpl} {Ls : List (List Nat)} {M : List Nat} : Ls ≠ [] → (∀ L ∈ Ls, Path body L) →
      Path k M → Path (.each i e x body els k) (i :: Ls.flatten ++ M)
  | els {i : Nat} {e : Exp} {x : String} {body els k : Tpl} {L M : List Nat} : Path els L → Path k M →
      Path (.each i e x body els k) (i :: L ++ M)

/-- The template has no if block and no each block. -/
def Tpl.flat : Tpl → Bool
  | .nil => true
  | .text _ k => k.flat
  | .expr _ _ k => k.flat
  | .el _ _ kids k => kids.flat && k.flat
  | .ifb _ _ _ _ _ => false
  | .each _ _ _ _ _ _ => false

end SvelteSSR.Pkg04State12
