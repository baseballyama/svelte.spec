/-
  Annex D.7 (SvelteSSR), work package 00-front-26: the template language with `{#await}`, expressions that throw and error
  boundaries (conformance.runtime.client, conformance.profile.hydration).

  `Yx` has the constructs of `Sx` (packages 00-front-19 and 00-front-23) and two more:

  * `{#await e}` with its pending, then and catch fragments (sec-await-block). A promise is a value (`Val.prom n`);
  * `<svelte:boundary>` with `onerror`, `failed` and `pending` (sec-svelte-boundary).

  Every expression can throw: `throw e` is the expression `throwE e`. `AppY.lower` translates a component to one of `AppX`:

  * An expression becomes two: its value (`vl`), and what it throws (`er`), with `undefined` if it throws nothing. Evaluation
    order is that of JavaScript: `a + b` throws what `a` throws, or else what `b` throws, and `b` is not read if `a` throws.
    A derived that can throw becomes two deriveds, and a prop or parameter two props.
  * Next to a node with an expression that can throw stands a *guard*, an effect that logs what the expression throws with the
    label `guardL`. A guard of a block (`guardB`) comes just before the block. The texts and the attributes of a
    fragment have one guard at the end of the fragment (`guardT`), because they are updated after the blocks and components of
    the fragment were created. The attributes of a `<svelte:element>` have their guard before its content: they are an effect of
    their own there.
  * `{#await e}` has three `$state` variables: the value, the state (0: nothing is shown, 1: pending, 2: then, 3: catch) and the
    reason; an effect that logs each new value of `e` with the label `awaitL`; and a mark (`awaitM`), an effect whose function
    never runs and that says where the variables are. Its content is an `{#if}` on the state.
  * An effect with control flow, nested effects, writes in a `$effect.pre` function or a teardown function with statements (`prog`) is an
    instance without nodes: cells for what it read and which nested effects it has, an effect that reads what the last run read (`readL`), a block for
    each nested effect, and a mark (`prgM`) with its statements, which the machine runs.
  * A derived that can throw gives its exceptions a note with its number (`tagE`), and a mark (`ownM`) says where it is.
  * A boundary has three as well: the mode (0: the content, 1: nothing, 2: the failed snippet, 3: the pending snippet), the
    error, and one that a `reset()` in a handler names; and a mark (`bndM`) with the function of `onerror`.

  The machine of `Pkg00Front26.lean` reads these labels and writes the variables. The labels are not in the trace.

  Simplifications: see spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg00Front22Hydrate

namespace SvelteSSR.Pkg00Front26

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The language -/

/-- `throw e` as an expression (a function of the program that throws). -/
abbrev throwE (e : Exp) : Exp := .un .throw e

/-- A template node. The constructs of `Sx`, and:
    * `await e pend tn ct has`: `{#await e}pend{:then v}tn{:catch w}ct{/await}`; `tn` and `ct` have one more variable. A clause that
      is absent is empty; `has` says whether there is a catch clause;
    * `boundary kids onerror hasF failed hasP pending`: the functions of `onerror` and `failed` have the error and the reset function as two more
      variables; a call of the reset function is an assignment to it;
    * `prog pre code td kids`: `$effect` or `$effect.pre` (`pre`), without a node. `code` are the statements of its function, `td` those of the function that
      it returns, with the jumps of handlers (`encL` of package 00-front-25); an assignment to the variable number `i` after those of the
      scope creates the nested effect `kids[i]`. `rest` is what the component creates after a `$effect.pre`: the statements behind it and the
      template. It is created when the function has had its first run (effect.pre.init). -/
inductive Yx where
  | text (e : Exp)
  | html (ns : Ns) (e : Exp)
  | el (tag : EName) (attrs : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (kids : List Yx)
  | dyn (ns : Ns) (this : Exp) (attrs : List AttrX) (click : List (Hnd (List Act))) (hooks : List Hook) (kids : List Yx)
  | ifb (c : Exp) (a b : List Yx)
  | each (keyed : Bool) (e : Exp) (body : List Yx)
  | key (e : Exp) (body : List Yx)
  | const (e : Exp) (rest : List Yx)
  | snippet (n : Nat) (body : List Yx) (rest : List Yx)
  | srec (n : Nat) (body : List Yx) (rest : List Yx)
  | render (i : Nat) (args : List Exp)
  | comp (props : List (Exp × Bool)) (script : List Stmt) (body : List Yx)
  | await (e : Exp) (pend tn ct : List Yx) (has : Bool)
  | boundary (kids : List Yx) (onerror : Option (List Act)) (hasF : Bool) (failed : List Yx) (hasP : Bool) (pending : List Yx)
  | prog (pre : Bool) (code td : List Act) (kids rest : List Yx)
deriving Repr, Inhabited

/-- A component as it is given to `mount`, `render` and `hydrate`. -/
structure AppY where
  props : List Val
  script : List Stmt
  body : List Yx
  fuel : Nat := 0
deriving Repr, Inhabited

/-! ## Labels -/

/-- The label of what a guard logs. -/
def guardL : Nat := 4294967280
/-- The effect that guards a block. -/
def guardB : Nat := 4294967281
/-- The effect that guards the texts and attributes of a fragment. -/
def guardT : Nat := 4294967282
/-- The effect that evaluates the expression of an `{#await}`, and the label of what it logs. -/
def awaitL : Nat := 4294967283
/-- The mark of an `{#await}`. -/
def awaitM : Nat := 4294967284
/-- The mark of a boundary. -/
def bndM : Nat := 4294967285
/-- The label of the warning `svelte_boundary_reset_noop`. -/
def noopL : Nat := 4294967286
/-- The label that notes that a new boundary took an exception. -/
def tookL : Nat := 4294967287
/-- The effect that guards a `{#key}` block, whose expression the server does not evaluate (key.server.no-evaluation). -/
def guardK : Nat := 4294967288
/-- The mark of an effect with statements (`Yx.prog`). -/
def prgM : Nat := 4294967289
/-- The effect that reads what the last run of a `Yx.prog` read, and the label of what it logs. -/
def readL : Nat := 4294967290
/-- The mark of a derived that can throw. -/
def ownM : Nat := 4294967291
/-- The effect that evaluates the condition of a handler next to a spread attribute, and the label of what it logs. -/
def latchL : Nat := 4294967292
/-- An element with `autofocus` was created: its value. -/
def focusL : Nat := 4294967297

/-- The name of a `<title>` in `<svelte:head>` (`titleTag` of package 00-front-25). -/
def lateTag : String := " title"

/-! ## Expressions -/

/-- Where a variable of the source text is in the scope of the translation: its value, and what it throws, if it can. -/
structure VarT where
  ix : Nat
  er : Option Nat := none
deriving Repr, Inhabited

/-- How the variables of a place are translated. -/
abbrev Rho := List VarT

/-- The value of an expression that throws nothing. -/
def vl (r : Rho) : Exp → Exp
  | .lit v => .lit v
  | .var i => match r[i]? with
    | some x => .var x.ix
    | none => .lit .undef
  | .add a b => .add (vl r a) (vl r b)
  | .cat a b => .cat (vl r a) (vl r b)
  | .eq a b => .eq (vl r a) (vl r b)
  | .cond c a b => .cond (vl r c) (vl r a) (vl r b)
  | .un .throw _ => .lit .undef
  | .un f e => .un f (vl r e)

/-- What is thrown first by two expressions that are evaluated one after the other. -/
def andThen : Option Exp → Option Exp → Option Exp
  | none, y => y
  | x, none => x
  | some x, some y => some (.cond x x y)

/-- What is thrown by the one of two expressions that the value of `c` selects. -/
def either (c : Exp) : Option Exp → Option Exp → Option Exp
  | none, none => none
  | x, y => some (.cond c (x.getD (.lit .undef)) (y.getD (.lit .undef)))

/-- What an expression throws, coded by `Un.throw`; `undefined` if it throws nothing. `none`: it never throws. -/
def er (r : Rho) : Exp → Option Exp
  | .lit _ => none
  | .var i => (r[i]?.bind (·.er)).map .var
  | .add a b | .cat a b | .eq a b => andThen (er r a) (er r b)
  | .cond c a b => andThen (er r c) (either (vl r c) (er r a) (er r b))
  | .un .throw e => andThen (er r e) (some (.un .throw (vl r e)))
  | .un _ e => er r e

/-- What the derived number `m` throws, for its readers: the exception `x` of its function with the number `m`, so that HandleError (sec-handleerror) finds
    the owner of the derived. An exception that passes several deriveds has a note of each (`Val.notes`). -/
def tagE (m : Nat) (x : Exp) : Exp :=
  .cond x (.un .throw (.cat (.lit (.str (String.ofList [Char.ofNat 0] ++ toString m ++ ";"))) x)) (.lit .undef)

/-- A number at the start of a text that ends with a semicolon, and the rest. -/
def digits : List Char → Nat → Option (Nat × List Char)
  | [], _ => none
  | c :: cs, n => if c = ';' then some (n, cs) else if c.isDigit then digits cs (10 * n + (c.toNat - 48)) else none

/-- The numbers of the deriveds that an exception has passed, the innermost first, and the exception of the program. -/
def Val.notes : Nat → Val → List Nat × Val
  | 0, v => ([], v)
  | k + 1, v => match v with
    | .str s => match s.toList with
      | c :: cs => if c.toNat = 0 then match digits cs 0 with
          | some (m, ds) => let r := notes k (Val.ofCode ((String.ofList ds).toNat?.getD 0)); (r.1 ++ [m], r.2)
          | none => ([], v)
        else ([], v)
      | [] => ([], v)
    | _ => ([], v)

/-- The exception that the program sees. -/
def plain (v : Val) : Val := (Val.notes 8 v).2

/-! ## Parts of a program -/

/-- A statement of a function: first what its expression throws. -/
def lowAct (r : Rho) : Act → List Act
  | .log l e => ((er r e).toList.map (Act.log guardL)) ++ [.log l (vl r e)]
  | .set x e => ((er r e).toList.map (Act.log guardL)) ++ [.set ((r[x]?.map (·.ix)).getD awaitM) (vl r e)]

/-- A function. -/
def lowFn (r : Rho) (fn : List Act) : List Act := fn.flatMap (lowAct r)

mutual
/-- An item of a class attribute. -/
def ciMap (f : Exp → Exp) : CItem → CItem
  | .val e => .val (f e)
  | .key k e => .key k (f e)
  | .arr xs => .arr (cisMap f xs)

/-- `ciMap` of a list. -/
def cisMap (f : Exp → Exp) : List CItem → List CItem
  | [] => []
  | x :: xs => ciMap f x :: cisMap f xs
end

mutual
/-- The expressions of an item of a class attribute. -/
def ciExps : CItem → List Exp
  | .val e | .key _ e => [e]
  | .arr xs => cisExps xs

/-- `ciExps` of a list. -/
def cisExps : List CItem → List Exp
  | [] => []
  | x :: xs => ciExps x ++ cisExps xs
end

/-- The object of a spread attribute. -/
def objMap (f : Exp → Exp) : Obj → Obj
  | .lit ps => .lit (ps.map fun p => (p.1, f p.2))
  | .cond c a b => .cond (f c) (objMap f a) (objMap f b)

/-- The expressions of the object of a spread attribute. -/
def objExps : Obj → List Exp
  | .lit ps => ps.map (·.2)
  | .cond c a b => c :: (objExps a ++ objExps b)

/-- A part of a start tag. -/
def atMap (f : Exp → Exp) : AttrX → AttrX
  | .attr n e => .attr n (f e)
  | .cls xs => .cls (cisMap f xs)
  | .spread o => .spread (objMap f o)
  | .classDir n e => .classDir n (f e)
  | .styleDir n i e => .styleDir n i (f e)

/-- The expressions of a part of a start tag. -/
def atExps : AttrX → List Exp
  | .attr _ e | .classDir _ e | .styleDir _ _ e => [e]
  | .cls xs => cisExps xs
  | .spread o => objExps o

/-- What the attributes throw. -/
def atErs (r : Rho) (as : List AttrX) : List Exp := (as.flatMap atExps).filterMap (er r)

/-- The handlers of an element. -/
def lowHnds (r : Rho) (hs : List (Hnd (List Act))) : List (Hnd (List Act)) := hs.map fun h => { h with fn := lowFn r h.fn }

/-- The attachments and actions of an element. -/
def lowHooks (r : Rho) (hs : List Hook) : List Hook := hs.map fun h => { h with fn := lowFn r h.fn }

/-- A script from the place where the scope has `m` variables, with the scope after it. -/
def lowSc : Rho → Nat → List Stmt → List Stmt × Rho × Nat
  | r, m, [] => ([], r, m)
  | r, m, s :: ss =>
    let g := fun (e : Exp) => (er r e).toList.map (Stmt.log guardL)
    let q : List Stmt × Rho × Nat := match s with
      | .state e => (g e ++ [.state (vl r e)], r ++ [⟨m, none⟩], m + 1)
      | .derived e => match er r e with
        | none => ([.derived (vl r e)], r ++ [⟨m, none⟩], m + 1)
        | some x => ([.derived (vl r e), .derived (tagE m x), .eff .destroy ownM [.log m (.lit .undef)] false], r ++ [⟨m, some (m + 1)⟩], m + 2)
      | .log l e => (g e ++ [.log l (vl r e)], r, m)
      | .eff k l fn td => ([.eff k l (lowFn r fn) td], r, m)
    let p := lowSc q.2.1 q.2.2 ss
    (q.1 ++ p.1, p.2)

/-- The node of a block with its guard. -/
def withB (es : List Exp) (n : Sx) (l : Nat := guardB) : Sx :=
  if es.isEmpty then n else .comp [] [.eff .pre l (es.map (Act.log guardL)) false] [n]

/-- The guard of the texts and the attributes of a fragment, as its last node. -/
def withT (es : List Exp) : List Sx :=
  if es.isEmpty then [] else [.comp [] [.eff .pre guardT (es.map (Act.log guardL)) false] []]

/-- How the translation is used: the variable that is true while the program is rendered on the server or hydrated, and whether
    some expression can throw. With `srv` each text and each element has its own guard, just before it: the server evaluates the
    expressions in the order of the document (sec-render), and the client those of texts and attributes after the blocks of the
    fragment. -/
structure Cx where
  h : Nat
  thr : Bool
  srv : Bool := false
deriving Repr, Inhabited

/-- The number of variables of a prop or a parameter. -/
def Cx.w (c : Cx) : Nat := if c.thr then 2 else 1

/-- The expressions of a prop or an argument. -/
def Cx.arg (c : Cx) (r : Rho) (e : Exp) (b : Bool) : List (Exp × Bool) :=
  if c.thr then [(vl r e, b), ((er r e).getD (.lit .undef), false)] else [(vl r e, b)]

/-- The variables of `n` props or parameters from the variable `m` on. -/
def Cx.params (c : Cx) (m n : Nat) : Rho :=
  (List.range n).map fun j => if c.thr then ⟨m + 2 * j, some (m + 2 * j + 1)⟩ else ⟨m + j, none⟩

/-- `x === n`. -/
def isN (x n : Nat) : Exp := .eq (.var x) (.lit (.num n))

/-- The script of an `{#await}` in a scope with `m` variables. -/
def awaitScript (h m : Nat) (x : Exp) (has : Bool) : List Stmt :=
  [.state (.cond (.un .isProm x) (.lit .undef) x),
   .state (.cond (.un .isProm x) (.cond (.var h) (.lit (.num 1)) (.lit (.num 0))) (.lit (.num 2))),
   .state (.lit .undef),
   .eff .pre awaitL [.log awaitL x] false,
   .eff .destroy awaitM [.set m (.lit .undef), .set (m + 1) (.lit .undef), .set (m + 2) (.lit .undef), .log has.toNat x] false]

/-- The content of an `{#await}`: the fragment that its state selects. -/
def awaitBody (m : Nat) (p a b : List Sx) : List Sx := [.ifb (isN (m + 1) 1) p [.ifb (isN (m + 1) 2) a [.ifb (isN (m + 1) 3) b []]]]

/-- The script of a boundary in a scope with `m` variables. -/
def bndScript (h m : Nat) (onerror : Option (List Act)) (hasF hasP : Bool) : List Stmt :=
  [.state (if hasP then .cond (.var h) (.lit (.num 3)) (.lit (.num 0)) else .lit (.num 0)), .state (.lit .undef), .state (.lit .undef),
   .eff .destroy bndM ([.set m (.lit .undef), .set (m + 1) (.lit .undef), .set (m + 2) (.lit .undef),
     .log (onerror.isSome.toNat + 2 * hasF.toNat) (.lit .undef)] ++ onerror.getD []) false]

/-- The content of a boundary: the fragment that its mode selects. -/
def bndBody (m : Nat) (k f p : List Sx) : List Sx := [.ifb (isN m 0) k [.ifb (isN m 2) f [.ifb (isN m 3) p []]]]

/-- The script of a `prog` with `nk` nested effects in a scope with `m` variables: the cells (one that nothing writes, one that says whether there is a
    teardown function, one for each nested effect, one for each statement, one that says whether `rest` is there: `undefined` until the first run is over, then 1; 3 for the
    content that hydration found, `h` says that the program is hydrated). Only if there is something behind the effect (`staged`) does the program ask whether it is hydrated, and it asks
    for the value `true`: a flag that is truthy in another way hydrates `{#await}` and boundaries, and leaves this content to the first run (package 00-front-37). -/
def prgScript (h nk : Nat) (code : List Act) (staged : Bool) : List Stmt :=
  List.replicate (2 + nk + code.length) (.state (.lit .undef)) ++ [.state (if staged then .cond (.eq (.var h) (.lit (.bool true))) (.lit (.num 3)) (.lit .undef) else .lit .undef)]

/-- The mark of a `prog` with the statements, an instance of its own: its teardown function runs after the nested effects are destroyed and before what the component has created later. -/
def prgMark (m nk : Nat) (code td : List Act) (staged : Bool) : Sx :=
  .comp [] [.eff .destroy prgM (.set m (.lit .undef) :: .log nk (.lit .undef) :: .log code.length (.lit (if staged then .bool true else .undef)) :: (code ++ td)) false] []

/-- What the effect of a `prog` reads: the expressions of the statements that its last run evaluated, whose cells are from the variable `c` on. The value of an
    assignment is read in `untrack`. -/
def prgReads (c : Nat) : List Act → List Act
  | [] => []
  | .log _ e :: as => .log readL (.cond (.var c) e (.lit .undef)) :: prgReads (c + 1) as
  | .set _ _ :: as => prgReads (c + 1) as

/-- The nested effects of a `prog`, each in a block that its cell selects, from the variable `c` on. -/
def prgKids (c : Nat) : List Sx → List Sx
  | [] => []
  | k :: ks => .ifb (isN c 1) [k] [] :: prgKids (c + 1) ks

/-- What a component creates after the `$effect.pre`, in a block that is there if the cell `c` is not `undefined`. -/
def prgRest (c : Nat) (rest : List Sx) : List Sx := if rest.isEmpty then [] else [.ifb (.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom Pkg00Front22.restP)))) rest []]

/-- The content of a `prog`. -/
def prgBody (m : Nat) (pre : Bool) (code td : List Act) (kids rest : List Sx) : List Sx :=
  .comp [] [.eff (if pre then .pre else .user) readL (prgReads (m + 2 + kids.length) code) false] [] ::
    (prgKids (m + 2) kids ++ prgMark m kids.length code td (!rest.isEmpty) :: prgRest (m + 2 + kids.length + code.length) rest)

/-- The value that marks the variable of a `{#key}` whose expression makes a new array. -/
def freshP : Nat := 4294967290

/-- The expression makes a new array each time that it is evaluated. -/
def fresh : Exp → Bool
  | .lit (.list _) => true
  | .cond _ a b => fresh a || fresh b
  | _ => false

mutual
/-- A node in a scope with `m` variables, and what its texts and attributes can throw. -/
def low (c : Cx) (r : Rho) (m : Nat) : Yx → Sx × List Exp
  | .text e => if c.srv then (withB (er r e).toList (.text (vl r e)), []) else (.text (vl r e), (er r e).toList)
  | .html ns e => (withB (er r e).toList (.html ns (vl r e)), [])
  | .el tag as click hooks kids =>
    let k := lowL c r m kids
    -- the text of a `<title>` is set in an effect, which has a guard of its own (svelte-head.title.client)
    let k := if tag.name = lateTag && !c.srv then (k.1, []) else k
    let n : Sx := .el tag (as.map (atMap (vl r))) (lowHnds r click) (lowHooks r hooks) k.1
    if c.srv then (withB (atErs r as) n, k.2) else (n, atErs r as ++ k.2)
  | .dyn ns e as click hooks kids =>
    let r' := r ++ [⟨m, none⟩]
    let k := lowL c r' (m + 1) kids
    (withB (er r e).toList (.dyn ns (vl r e) (as.map (atMap (vl r'))) (lowHnds r' click) (lowHooks r' hooks)
      (withT (atErs r' as) ++ k.1 ++ withT k.2)), [])
  | .ifb e a b =>
    let x := lowL c r m a
    let y := lowL c r m b
    (withB (er r e).toList (.ifb (vl r e) (x.1 ++ withT x.2) (y.1 ++ withT y.2)), [])
  | .each keyed e body =>
    let x := lowL c (r ++ [⟨m, none⟩]) (m + 1) body
    (withB (er r e).toList (.each keyed (vl r e) (x.1 ++ withT x.2)), [])
  | .key e body =>
    -- an array literal is another array in each eager run of the block (sec-runeagerblocks), which changes the variable `m`
    let k := if fresh e then 1 else 0
    let x := lowL c (r ++ [⟨m + k, none⟩]) (m + k + 1) body
    let n := withB (er r e).toList (.key (if fresh e then .cond (.eq (.var m) (.lit (.prom freshP))) (vl r e) (vl r e) else vl r e) (x.1 ++ withT x.2)) guardK
    (if fresh e then .comp [] [.state (.lit .undef)] [n] else n, [])
  | .const e rest => match er r e with
    | none =>
      let x := lowL c (r ++ [⟨m, none⟩]) (m + 1) rest
      (.const (vl r e) (x.1 ++ withT x.2), [])
    | some y =>
      let x := lowL c (r ++ [⟨m, some (m + 1)⟩]) (m + 2) rest
      -- the server evaluates it at once, the client when it is read (sec-const-tag-runtime)
      let n : Sx := .const (vl r e) [.const y (x.1 ++ withT x.2)]
      (if c.srv then withB [y] n else n, [])
  | .snippet n body rest =>
    let x := lowL c (r ++ c.params m n) (m + c.w * n) body
    let y := lowL c r m rest
    (.snippet (c.w * n) (x.1 ++ withT x.2) (y.1 ++ withT y.2), [])
  | .srec n body rest =>
    let x := lowL c (r ++ c.params m n) (m + c.w * n) body
    let y := lowL c r m rest
    (.srec (c.w * n) (x.1 ++ withT x.2) (y.1 ++ withT y.2), [])
  | .render i args => (.render i (args.flatMap fun e => (c.arg r e false).map (·.1)), [])
  | .comp props script body =>
    let q := lowSc (r ++ c.params m props.length) (m + c.w * props.length) script
    let x := lowL c q.2.1 q.2.2 body
    (.comp (props.flatMap fun p => c.arg r p.1 p.2) q.1 (x.1 ++ withT x.2), [])
  | .await e pend tn ct has =>
    let p := lowL c r (m + 3) pend
    let a := lowL c (r ++ [⟨m, none⟩]) (m + 3) tn
    let b := lowL c (r ++ [⟨m + 2, none⟩]) (m + 3) ct
    (withB (er r e).toList (.comp [] (awaitScript c.h m (vl r e) has)
      (awaitBody m (p.1 ++ withT p.2) (a.1 ++ withT a.2) (b.1 ++ withT b.2))), [])
  | .boundary kids onerror hasF failed hasP pending =>
    let k := lowL c r (m + 3) kids
    let f := lowL c (r ++ [⟨m + 1, none⟩, ⟨m + 2, none⟩]) (m + 3) failed
    let p := lowL c r (m + 3) pending
    (.comp [] (bndScript c.h m (onerror.map (lowFn (r ++ [⟨m + 1, none⟩, ⟨m + 2, none⟩]))) hasF hasP)
      (bndBody m (k.1 ++ withT k.2) (f.1 ++ withT f.2) (p.1 ++ withT p.2)), [])
  | .prog pre code td kids rest =>
    let r' := r ++ (List.range kids.length).map fun i => ⟨m + 2 + i, none⟩
    let code := lowFn r' code
    let k := lowL c r (m + 3 + kids.length + code.length) kids
    let x := lowL c r (m + 3 + kids.length + code.length) rest
    (.comp [] (prgScript c.h kids.length code !(x.1 ++ withT x.2).isEmpty) (prgBody m pre code (lowFn r' td) k.1 (x.1 ++ withT x.2)), [])

/-- `low` of the nodes of a fragment. -/
def lowL (c : Cx) (r : Rho) (m : Nat) : List Yx → List Sx × List Exp
  | [] => ([], [])
  | t :: ts =>
    let x := low c r m t
    let y := lowL c r m ts
    (x.1 :: y.1, x.2 ++ y.2)
end

/-- The component as one of `AppX`: for `hydrate` and `render` (`hy`), or for `mount`; with `srv` its exceptions are in the order in
    which the server meets them. The two programs differ only in the first
    value of a variable (`AppY.hyVar`), which says whether the program is hydrated: a component that is created later in a
    hydrated one is created as after `mount`. -/
def AppY.lower (hy thr : Bool) (p : AppY) (srv : Bool := false) : AppX :=
  let r : Rho := (List.range p.props.length).map fun i => ⟨i, none⟩
  let q := lowSc r (p.props.length + 1) p.script
  let x := lowL ⟨p.props.length, thr, srv⟩ q.2.1 q.2.2 p.body
  ⟨p.props, .state (.lit (.bool hy)) :: q.1, x.1 ++ withT x.2, p.fuel⟩

/-- The variable that is true during hydration. -/
def AppY.hyVar (p : AppY) : Src := ⟨[], p.props.length⟩

end SvelteSSR.Pkg00Front26
