/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: deriveds and effects during server rendering
  (sec-derived-runtime-server, sec-effects-runtime-server, sec-effect-root-runtime-server,
  sec-effect-tracking-runtime-server).

  This file has the language and its server runtime. A program is an expression with a table of the
  code of its functions. The language has state variables, deriveds (variables and fields of objects,
  declared anywhere: at the top level of a module, in a component, in a function, in a derived),
  functions as values, assignments, exceptions, components and text output, and the rune calls
  `$effect`, `$effect.pre`, `$effect.root` and `$effect.tracking` as expressions at any position.

  * `eval`: the runtime. It keeps a store of cells and writes a trace of what happens (`Ev`).
  * `value`, `den`: the value of a derived and of an expression in a store, without a runtime: a
    derived that has no assigned and no kept value has the value of its function in the same store.
    It exists only for code that writes and declares nothing.
  * `strip`: the program without the rune calls of effects.

  JavaScript enters as the parameters `Js` (operators, ToBoolean, conversion of text).
-/
import SvelteCore

namespace SvelteSSR.Pkg05DerivedEffects09

mutual
/-- A JavaScript value: a primitive, the function that does nothing (`noop`), a function of the
  program (`clo`, its number in the code table and its scope), an object (`obj`, its fields), or an
  exception object made by the host (`host`: a ReferenceError, a TypeError, a RangeError). -/
inductive Val where
  | undef | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | noop
  | clo (i : Nat) (env : List (String × Bind))
  | obj (env : List (String × Bind))
  | host
/-- What a name is bound to: a cell of the store (a variable or a field), or a value (a `const`, a
  parameter). -/
inductive Bind where
  | cell (n : Nat)
  | val (v : Val)
end

abbrev Env := List (String × Bind)

instance : Inhabited Val := ⟨.undef⟩

/-- The completion of an evaluation: a value, an exception, or `oom` when the step bound of the
  evaluator was reached (nothing catches it; no statement of a requirement is about it). -/
inductive Out where
  | val (v : Val)
  | exc (v : Val)
  | oom

/-- Literals. -/
inductive Lit where
  | undef | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)

def Lit.val : Lit → Val
  | .undef => .undef | .null => .null | .bool b => .bool b | .int n => .int n | .str s => .str s

/-- Expressions and statements (a statement is an expression whose value is not used). -/
inductive Exp where
  | lit (l : Lit)
  /-- `() => {}` -/
  | noopFn
  /-- a function expression; its code is entry `i` of the code table, its parameter is `p` -/
  | fn (i : Nat)
  /-- a read of a variable, or of a field in the class that declares it -/
  | var (x : String)
  /-- `x = e` -/
  | set (x : String) (e : Exp)
  /-- the object whose fields are the variables in scope: `this` at the end of a constructor -/
  | self
  /-- `e.f` -/
  | fld (e : Exp) (f : String)
  /-- `e.f = v` -/
  | setFld (e : Exp) (f : String) (v : Exp)
  /-- a binary operator -/
  | bin (op : Nat) (a b : Exp)
  /-- `if` and `?:` -/
  | cond (c a b : Exp)
  /-- `f(a)` -/
  | call (f a : Exp)
  /-- the rendering of a component `f` with the props `a`: `<C ... />`, or `render(C)` -/
  | comp (f a : Exp)
  | seq (a b : Exp)
  /-- `const x = e; b` -/
  | letc (x : String) (e b : Exp)
  /-- `let x = $state(e); b` or `let x = e; b` (state.server.value) -/
  | letv (x : String) (e b : Exp)
  /-- `let x = $derived.by(e); b`; `$derived(e)` has the function `() => e` -/
  | letd (x : String) (e b : Exp)
  | throw (e : Exp)
  /-- `try { a } catch (x) { b }` -/
  | tryc (a : Exp) (x : String) (b : Exp)
  /-- `console.log(e)` -/
  | log (e : Exp)
  /-- `{e}` in a template -/
  | text (e : Exp)
  /-- `$effect.tracking()` -/
  | tracking
  /-- `$effect(e)`, `$effect.pre(e)` -/
  | effect (pre : Bool) (e : Exp)
  /-- `$effect.root(e)` -/
  | root (e : Exp)

/-- The parts of JavaScript that the runtime uses: binary operators (an exception is possible),
  ToBoolean, and the text of a value in a template. -/
structure Js where
  bin : Nat → Val → Val → Except Val Val
  truthy : Val → Bool
  str : Val → String

/-- A program: the code of its functions, JavaScript, and the choice that sec-annex-e-05-derived-effects
  leaves open (derived.server.error): whether a derived created during a render keeps an exception
  instead of calling its function again. -/
structure Prog where
  js : Js
  code : List Exp
  keepExc : Bool

/-- A cell of the store: a plain variable (state variables are plain variables on the server), or a
  derived with its function, whether it was created during a render, whether its function is
  running, the value assigned to it, and the result kept by an evaluation. -/
inductive Cell where
  | plain (v : Val)
  | der (f : Val) (inR busy : Bool) (asg : Option Val) (kept : Option Out)

/-- What happens during a run. `req` and `rd` are the start and the result of a read of a derived,
  `beg` and `fin` the start and the completion of a call of its function. -/
inductive Ev where
  | new (d : Nat) (inR : Bool)
  | wr (c : Nat) (v : Val)
  | gt (c : Nat) (v : Val)
  | asg (d : Nat) (v : Val)
  | req (d : Nat)
  | beg (d : Nat)
  | fin (d : Nat) (o : Out)
  | rd (d : Nat) (o : Out)
  | log (v : Val)
  | text (s : String)
  /-- a read or a write (`w`) of a cell that does not exist; no program reaches it -/
  | miss (c : Nat) (w : Bool)

/-- The store, and the trace with the newest event first. -/
structure St where
  heap : Nat → Option Cell
  next : Nat
  tr : List Ev

def St.init : St := ⟨fun _ => none, 0, []⟩

def upd (h : Nat → Option Cell) (c : Nat) (k : Cell) : Nat → Option Cell :=
  fun c' => if c' = c then some k else h c'

def St.emit (s : St) (e : Ev) : St := { s with tr := e :: s.tr }
def St.put (s : St) (c : Nat) (k : Cell) : St := { s with heap := upd s.heap c k }
/-- A new cell. -/
def St.alloc (s : St) (k : Cell) (e : Ev) : St := ⟨upd s.heap s.next k, s.next + 1, e :: s.tr⟩

def lookup (env : Env) (x : String) : Option Bind := List.lookup x env

/-- Goes on with the value of a normal completion. -/
def andThen (x : Out × St) (k : Val → St → Out × St) : Out × St :=
  match x with
  | (.val v, s) => k v s
  | (o, s) => (o, s)

/-- An evaluator: whether a component is being rendered, the scope, the expression, the state. -/
abbrev Ev' := Bool → Env → Exp → St → Out × St

/-- Call: a value that is not a function throws a TypeError. -/
def callV (P : Prog) (ev : Ev') (r : Bool) (f a : Val) (s : St) : Out × St :=
  match f with
  | .clo i env =>
    match P.code[i]? with
    | some e => ev r (("p", .val a) :: env) e s
    | none => (.exc .host, s)
  | .noop => (.val .undef, s)
  | _ => (.exc .host, s)

/-- Whether an evaluation of a derived created during a render leaves a result for later reads:
  always after a normal completion (derived.server.memo); after an exception, by the choice of the
  implementation (derived.server.error). -/
def keeps (P : Prog) : Out → Bool
  | .val _ => true
  | .exc _ => P.keepExc
  | .oom => false

/-- The cell of a derived after a call of its function: only a derived created during a render keeps
  the result. -/
def finish (P : Prog) (o : Out) : Cell → Cell
  | .der f i _ a k => .der f i false a (if i && keeps P o then some o else k)
  | c => c

/-- A read of a cell (sec-derived-runtime-server). A plain variable has its current value. A derived
  has the value assigned to it (derived.server.override); otherwise the kept result
  (derived.server.memo); otherwise its function is called (derived.server,
  derived.server.outside-render), and its exception is thrown (derived.server.error). A read of a
  derived whose function is running throws (derived.self-reference). -/
def readC (P : Prog) (ev : Ev') (r : Bool) (c : Nat) (s : St) : Out × St :=
  match s.heap c with
  | none => (.exc .host, s.emit (.miss c false))
  | some (.plain v) => (.val v, s.emit (.gt c v))
  | some (.der f i b a k) =>
    let s1 := s.emit (.req c)
    match a with
    | some w => (.val w, s1.emit (.rd c (.val w)))
    | none =>
      match k with
      | some o => (o, s1.emit (.rd c o))
      | none =>
        if b then (.exc .host, s1.emit (.rd c (.exc .host)))
        else
          let x := callV P ev r f .undef ((s1.put c (.der f i true none none)).emit (.beg c))
          let s3 := match x.2.heap c with
            | some k3 => x.2.put c (finish P x.1 k3)
            | none => x.2
          (x.1, (s3.emit (.fin c x.1)).emit (.rd c x.1))

def readB (P : Prog) (ev : Ev') (r : Bool) (b : Option Bind) (s : St) : Out × St :=
  match b with
  | some (.cell c) => readC P ev r c s
  | some (.val v) => (.val v, s)
  | none => (.exc .host, s)

/-- An assignment: to a plain variable, or to a derived, which then has the assigned value
  (derived.server.override). -/
def writeB (b : Option Bind) (v : Val) (s : St) : Out × St :=
  match b with
  | some (.cell c) =>
    match s.heap c with
    | some (.plain _) => (.val v, (s.put c (.plain v)).emit (.wr c v))
    | some (.der f i b _ k) => (.val v, (s.put c (.der f i b (some v) k)).emit (.asg c v))
    | none => (.val v, s.emit (.miss c true))
  | _ => (.exc .host, s)

def fieldOf (o : Val) (f : String) : Option Bind :=
  match o with
  | .obj env => lookup env f
  | _ => none

/-- One level of evaluation. During server rendering, `$effect(e)` and `$effect.pre(e)` do nothing,
  `$effect.root(e)` gives the function that does nothing, `$effect.tracking()` is false
  (effect.server, effect.root.server), and `e` is not looked at (effect.server.arguments). -/
def step (P : Prog) (ev : Ev') (r : Bool) (env : Env) (e : Exp) (s : St) : Out × St :=
  match e with
  | .lit l => (.val l.val, s)
  | .noopFn => (.val .noop, s)
  | .fn i => (.val (.clo i env), s)
  | .var x => readB P ev r (lookup env x) s
  | .set x e => andThen (ev r env e s) fun v s => writeB (lookup env x) v s
  | .self => (.val (.obj env), s)
  | .fld e f => andThen (ev r env e s) fun o s => readB P ev r (fieldOf o f) s
  | .setFld e f v =>
    andThen (ev r env e s) fun o s => andThen (ev r env v s) fun w s => writeB (fieldOf o f) w s
  | .bin op a b =>
    andThen (ev r env a s) fun x s => andThen (ev r env b s) fun y s =>
      match P.js.bin op x y with
      | .ok v => (.val v, s)
      | .error x => (.exc x, s)
  | .cond c a b => andThen (ev r env c s) fun v s => ev r env (if P.js.truthy v then a else b) s
  | .call f a => andThen (ev r env f s) fun g s => andThen (ev r env a s) fun w s => callV P ev r g w s
  | .comp f a => andThen (ev r env f s) fun g s => andThen (ev r env a s) fun w s => callV P ev true g w s
  | .seq a b => andThen (ev r env a s) fun _ s => ev r env b s
  | .letc x e b => andThen (ev r env e s) fun v s => ev r ((x, .val v) :: env) b s
  | .letv x e b =>
    andThen (ev r env e s) fun v s => ev r ((x, .cell s.next) :: env) b (s.alloc (.plain v) (.wr s.next v))
  | .letd x e b =>
    andThen (ev r env e s) fun f s =>
      ev r ((x, .cell s.next) :: env) b (s.alloc (.der f r false none none) (.new s.next r))
  | .throw e => andThen (ev r env e s) fun v s => (.exc v, s)
  | .tryc a x b =>
    match ev r env a s with
    | (.exc v, s) => ev r ((x, .val v) :: env) b s
    | y => y
  | .log e => andThen (ev r env e s) fun v s => (.val .undef, s.emit (.log v))
  | .text e => andThen (ev r env e s) fun v s => (.val .undef, s.emit (.text (P.js.str v)))
  | .tracking => (.val (.bool false), s)
  | .effect _ _ => (.val .undef, s)
  | .root _ => (.val .noop, s)

/-- The evaluator with a bound on the depth of the evaluation. -/
def eval (P : Prog) : Nat → Ev'
  | 0 => fun _ _ _ s => (.oom, s)
  | n + 1 => step P (eval P n)

/-- The run of a program: `main` is the code outside any component; components are rendered by `comp`. -/
def run (P : Prog) (n : Nat) (main : Exp) : Out × St := eval P n false [] main St.init

/-! ### Values without a runtime -/

def oThen (x : Option Out) (k : Val → Option Out) : Option Out :=
  match x with
  | some (.val v) => k v
  | o => o

/-- A valuation: the value of an expression in a scope, if it has one. -/
abbrev Dn := Env → Exp → Option Out

def dCall (P : Prog) (dn : Dn) (f a : Val) : Option Out :=
  match f with
  | .clo i env =>
    match P.code[i]? with
    | some e => dn (("p", .val a) :: env) e
    | none => some (.exc .host)
  | .noop => some (.val .undef)
  | _ => some (.exc .host)

def dRead (rd : Nat → Option Out) (b : Option Bind) : Option Out :=
  match b with
  | some (.cell c) => rd c
  | some (.val v) => some (.val v)
  | none => some (.exc .host)

/-- One level of the value of an expression; `rd c` is the value of cell `c`. Code that writes a
  variable or a field or declares a variable has no value here. -/
def dStep (P : Prog) (rd : Nat → Option Out) (dn : Dn) (env : Env) (e : Exp) : Option Out :=
  match e with
  | .lit l => some (.val l.val)
  | .noopFn => some (.val .noop)
  | .fn i => some (.val (.clo i env))
  | .var x => dRead rd (lookup env x)
  | .self => some (.val (.obj env))
  | .fld e f => oThen (dn env e) fun o => dRead rd (fieldOf o f)
  | .bin op a b =>
    oThen (dn env a) fun x => oThen (dn env b) fun y =>
      match P.js.bin op x y with
      | .ok v => some (.val v)
      | .error x => some (.exc x)
  | .cond c a b => oThen (dn env c) fun v => dn env (if P.js.truthy v then a else b)
  | .call f a => oThen (dn env f) fun g => oThen (dn env a) fun w => dCall P dn g w
  | .comp f a => oThen (dn env f) fun g => oThen (dn env a) fun w => dCall P dn g w
  | .seq a b => oThen (dn env a) fun _ => dn env b
  | .letc x e b => oThen (dn env e) fun v => dn ((x, .val v) :: env) b
  | .throw e => oThen (dn env e) fun v => some (.exc v)
  | .tryc a x b =>
    match dn env a with
    | some (.exc v) => dn ((x, .val v) :: env) b
    | y => y
  | .log e => oThen (dn env e) fun _ => some (.val .undef)
  | .text e => oThen (dn env e) fun _ => some (.val .undef)
  | .tracking => some (.val (.bool false))
  | .effect _ _ => some (.val .undef)
  | .root _ => some (.val .noop)
  | .set .. | .setFld .. | .letv .. | .letd .. => none

mutual
/-- The value of cell `c` in the store `h`: a plain variable has its value; a derived has the value
  assigned to it, or the kept result, or the completion of its function in the same store `h`. `stk`
  are the deriveds that this value is part of: a derived that needs its own value has none. -/
def value (P : Prog) : Nat → List Nat → (Nat → Option Cell) → Nat → Option Out
  | 0, _, _, _ => none
  | n + 1, stk, h, c =>
    if c ∈ stk then none else
    match h c with
    | none => none
    | some (.plain v) => some (.val v)
    | some (.der f _ b a k) =>
      match a, k with
      | some w, _ => some (.val w)
      | none, some o => some o
      | none, none => if b then none else dCall P (den P n (c :: stk) h) f .undef
/-- The value of an expression in the store `h`. -/
def den (P : Prog) : Nat → List Nat → (Nat → Option Cell) → Env → Exp → Option Out
  | 0, _, _, _, _ => none
  | n + 1, stk, h, env, e => dStep P (value P n stk h) (den P n stk h) env e
end

/-! ### Programs without rune calls of effects -/

/-- Replaces `$effect(e)` and `$effect.pre(e)` by `undefined`, `$effect.root(e)` by `() => {}` and
  `$effect.tracking()` by `false`, at every position, also inside the arguments of calls. -/
def strip : Exp → Exp
  | .effect _ _ => .lit .undef
  | .root _ => .noopFn
  | .tracking => .lit (.bool false)
  | .lit l => .lit l
  | .noopFn => .noopFn
  | .fn i => .fn i
  | .var x => .var x
  | .self => .self
  | .set x e => .set x (strip e)
  | .fld e f => .fld (strip e) f
  | .setFld e f v => .setFld (strip e) f (strip v)
  | .bin op a b => .bin op (strip a) (strip b)
  | .cond c a b => .cond (strip c) (strip a) (strip b)
  | .call f a => .call (strip f) (strip a)
  | .comp f a => .comp (strip f) (strip a)
  | .seq a b => .seq (strip a) (strip b)
  | .letc x e b => .letc x (strip e) (strip b)
  | .letv x e b => .letv x (strip e) (strip b)
  | .letd x e b => .letd x (strip e) (strip b)
  | .throw e => .throw (strip e)
  | .tryc a x b => .tryc (strip a) x (strip b)
  | .log e => .log (strip e)
  | .text e => .text (strip e)

def Prog.strip (P : Prog) : Prog := { P with code := P.code.map Pkg05DerivedEffects09.strip }

/-- Whether an expression has a rune call of an effect, or `$effect.tracking()`. -/
def hasRune : Exp → Bool
  | .effect _ _ | .root _ | .tracking => true
  | .lit _ | .noopFn | .fn _ | .var _ | .self => false
  | .set _ e | .fld e _ | .throw e | .log e | .text e => hasRune e
  | .setFld a _ b | .bin _ a b | .call a b | .comp a b | .seq a b | .letc _ a b | .letv _ a b
  | .letd _ a b | .tryc a _ b => hasRune a || hasRune b
  | .cond a b c => hasRune a || hasRune b || hasRune c

/-- Replaces the argument of every rune call of an effect by `f` of it, at every position. -/
def mapArgs (f : Exp → Exp) : Exp → Exp
  | .effect p e => .effect p (f e)
  | .root e => .root (f e)
  | .tracking => .tracking
  | .lit l => .lit l
  | .noopFn => .noopFn
  | .fn i => .fn i
  | .var x => .var x
  | .self => .self
  | .set x e => .set x (mapArgs f e)
  | .fld e g => .fld (mapArgs f e) g
  | .setFld e g v => .setFld (mapArgs f e) g (mapArgs f v)
  | .bin op a b => .bin op (mapArgs f a) (mapArgs f b)
  | .cond c a b => .cond (mapArgs f c) (mapArgs f a) (mapArgs f b)
  | .call g a => .call (mapArgs f g) (mapArgs f a)
  | .comp g a => .comp (mapArgs f g) (mapArgs f a)
  | .seq a b => .seq (mapArgs f a) (mapArgs f b)
  | .letc x e b => .letc x (mapArgs f e) (mapArgs f b)
  | .letv x e b => .letv x (mapArgs f e) (mapArgs f b)
  | .letd x e b => .letd x (mapArgs f e) (mapArgs f b)
  | .throw e => .throw (mapArgs f e)
  | .tryc a x b => .tryc (mapArgs f a) x (mapArgs f b)
  | .log e => .log (mapArgs f e)
  | .text e => .text (mapArgs f e)

def Prog.mapArgs (P : Prog) (f : Exp → Exp) : Prog :=
  { P with code := P.code.map (Pkg05DerivedEffects09.mapArgs f) }

end SvelteSSR.Pkg05DerivedEffects09
