/-
  Annex D.7 (SvelteSSR), work package 00-front-27: one template language for whole components (conformance.runtime.client,
  conformance.profile.hydration).

  `Yz` has the constructs of the languages of packages 00-front-19 and 00-front-23 (`Sx`), 00-front-25 (`Pkg00Front25.Yx`: parts of a start
  tag, bindings, handlers with an event object, titles, snippets that change) and 00-front-26 (`Pkg00Front26.Yx`: `{#await}`, expressions that
  throw, boundaries). Any of them can be in any other one.

  `Yz.toE` writes the parts of package 00-front-25 with the constructs of package 00-front-26, as `Pkg00Front25.Yx.lower` does with those of
  `Sx`; the variables keep their numbers. Then `Pkg00Front26.low` separates values and exceptions, and `page` of package 00-front-23 gives
  the elements their namespaces and the special elements their places. So a handler is the list of statements of `encL`, each with a guard
  before it if its expression can throw (`lowAct`), and `execZ` runs it.
-/
import SvelteSSR.Pkg00Front25Hydrate
import SvelteSSR.Pkg00Front26

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Part HA encL attrsY ordered propName titleTag titleLabel)
open SvelteSSR.Pkg00Front26 (latchL)

set_option autoImplicit false

/-! ## The language -/

/-- A statement of the function of a `$effect` or a `$effect.pre`, or of the function that it returns: `console.log(l, e)`, `x = untrack(() => e)`, `throw`, `if`,
    `console.log(l, $effect.tracking())`, and a nested `$effect` or `$effect.pre` (`pre`) with its function and its teardown function (none if it is empty). An assignment
    to the variable of a reset function calls it. -/
inductive Fx where
  | log (l : Nat) (e : Exp)
  | set (x : Nat) (e : Exp)
  | fail (l : Nat)
  | ite (c : Exp) (a b : List Fx)
  | tracking (l : Nat)
  | eff (pre : Bool) (fn td : List Fx)
deriving Repr, Inhabited

/-- A statement of an instance script: one of package 00-front-11, whose effects are lists of logs and assignments, or a `$effect` or `$effect.pre` with any statements. -/
inductive StmtZ where
  | old (s : Stmt)
  | prog (pre : Bool) (fn td : List Fx)
deriving Repr, Inhabited

instance : Coe Stmt StmtZ := ⟨.old⟩

/-- `let x = $state(e)`, with the name of package 00-front-11. -/
@[match_pattern] abbrev StmtZ.state (e : Exp) : StmtZ := .old (.state e)
/-- `let x = $derived(e)`. -/
@[match_pattern] abbrev StmtZ.derived (e : Exp) : StmtZ := .old (.derived e)
/-- `console.log(l, e)`. -/
@[match_pattern] abbrev StmtZ.log (l : Nat) (e : Exp) : StmtZ := .old (.log l e)
/-- An effect whose function is a list of logs and assignments. -/
@[match_pattern] abbrev StmtZ.eff (k : Kind) (l : Nat) (fn : List Act) (td : Bool) : StmtZ := .old (.eff k l fn td)

/-- A template node of the language of packages 00-front-19 to 00-front-26. The constructs with the names of `Pkg00Front25.Yx` are those, and
    * `await e pend tn ct has`: `{#await e}pend{:then v}tn{:catch w}ct{/await}`, where `tn` and `ct` have one more variable;
    * `boundary kids onerror hasF failed hasP pending`: `<svelte:boundary>`, where the function of `onerror` has the error as one more
      variable, and `failed` the error and the reset function, which a handler calls by an assignment to it;
    * `latch c rest`: `rest` has one more variable, which holds the condition `c` as it was when the attributes were updated: the condition of the handler of an element
      that has a spread attribute too (`onclick={c ? f : g} {...o}`). -/
inductive Yz where
  | text (e : Exp)
  | html (e : Exp)
  | el (tag : String) (parts : List Part) (kids : List Yz)
  | dyn (this : Exp) (parts : List Part) (kids : List Yz)
  | ifb (c : Exp) (a b : List Yz)
  | each (keyed : Bool) (e : Exp) (body : List Yz)
  | key (e : Exp) (body : List Yz)
  | const (e : Exp) (rest : List Yz)
  | snippet (n : Nat) (body : List Yz) (rest : List Yz)
  | srec (n : Nat) (body : List Yz) (rest : List Yz)
  | render (i : Nat) (args : List Exp)
  | comp (props : List (Exp × Bool)) (script : List StmtZ) (body : List Yz)
  | title (e : Exp)
  | pick (c : Exp) (i j : Nat) (args : List Exp)
  | two (n : Nat) (a b : List Yz) (rest : List Yz)
  | renderTwo (i : Nat) (first : Bool) (n : Nat) (args : List Exp)
  | await (e : Exp) (pend tn ct : List Yz) (has : Bool)
  | boundary (kids : List Yz) (onerror : Option (List Act)) (hasF : Bool) (failed : List Yz) (hasP : Bool) (pending : List Yz)
  | latch (c : Exp) (rest : List Yz)
deriving Repr, Inhabited

/-- A component as it is given to `mount`, `render` and `hydrate`. -/
structure AppZ where
  props : List Val
  script : List StmtZ
  body : List Yz
  fuel : Nat := 0
deriving Repr, Inhabited

/-! ## The translation -/

/-- The only child is an `{@html}` tag. -/
def onlyHtmlZ : List Yz → Bool
  | [.html _] => true
  | _ => false

mutual
/-- What a part of a start tag puts into the content of the element (`Part.inner` of package 00-front-25), for the other language. -/
def innerE : Sx → List Pkg00Front26.Yx
  | .comp ps sc body => [.comp ps sc (innerL body)]
  | .ifb c a b => [.ifb c (innerL a) (innerL b)]
  | .key e body => [.key e (innerL body)]
  | _ => []

/-- `innerE` of each node. -/
def innerL : List Sx → List Pkg00Front26.Yx
  | [] => []
  | n :: ns => innerE n ++ innerL ns
end

/-- The property of the object of a spread attribute. -/
def objGet (n : String) : Obj → Exp
  | .lit ps => ((ps.reverse.find? (·.1 = n)).map (·.2)).getD (.lit .undef)
  | .cond c a b => .cond c (objGet n a) (objGet n b)

/-- The object of a spread attribute can have the property. -/
def objHas (n : String) : Obj → Bool
  | .lit ps => ps.any (·.1 = n)
  | .cond _ a b => objHas n a || objHas n b

/-- An element with `autofocus` asks for the focus when it is created (attr.runtime.autofocus): the node after it. -/
def focusE (ps : List Part) : List Pkg00Front26.Yx := (ps.flatMap Part.attrs).filterMap fun
  | .attr n e => if n = "autofocus" then some (.comp [] [.eff .pre Pkg00Front26.focusL [.log Pkg00Front26.focusL e] false] []) else none
  | .spread o => if objHas "autofocus" o then some (.comp [] [.eff .pre Pkg00Front26.focusL [.log Pkg00Front26.focusL (objGet "autofocus" o)] false] []) else none
  | _ => none

/-- The nodes that the parts put after the content. -/
def innersE (ps : List Part) : List Pkg00Front26.Yx := innerL (ps.flatMap Part.inner)

/-! ### Effects with statements -/

mutual
/-- The number of nested effects that a statement creates itself. -/
def Fx.cnt : Fx → Nat
  | .ite _ a b => cntL a + cntL b
  | .eff .. => 1
  | _ => 0

/-- `Fx.cnt` of a function. -/
def cntL : List Fx → Nat
  | [] => 0
  | x :: xs => x.cnt + cntL xs
end

mutual
/-- A statement for the machine, as `HA.enc` of package 00-front-25: `on` says that it is in the function of the effect and not in its teardown function, `n` is the
    number of variables of the scope, `k` the number of the next nested effect, which an assignment to the variable `n + k` creates. In a teardown function that is an error (effect.in-teardown). -/
def Fx.enc (on : Bool) (n k : Nat) : Fx → List Act
  | .log l e => [.log (8 * l) e]
  | .set x e => [.set x e]
  | .fail l => [.log (8 * l + 4) (.lit .undef)]
  | .tracking l => [.log (8 * l) (.lit (.bool on))]
  | .eff .. => if on then [.set (n + k) (.lit .undef)] else [.log 7 (.un .throw (.lit (.str "effect_in_teardown")))]
  | .ite c a b => .log (8 * ((fxL on n k a).length + 1) + 5) c :: (fxL on n k a ++ .log (8 * (fxL on n (k + cntL a) b).length + 6) (.lit .undef) :: fxL on n (k + cntL a) b)

/-- `Fx.enc` of a function. -/
def fxL (on : Bool) (n k : Nat) : List Fx → List Act
  | [] => []
  | x :: xs => x.enc on n k ++ fxL on n (k + x.cnt) xs
end

mutual
/-- The nested effects that a statement creates itself, in their order. -/
def Fx.kids (n : Nat) : Fx → List Pkg00Front26.Yx
  | .ite _ a b => kidsL n a ++ kidsL n b
  | .eff pre fn td => [.prog pre (fxL true n 0 fn) (fxL false n 0 td) (kidsL n fn) []]
  | _ => []

/-- `Fx.kids` of a function. -/
def kidsL (n : Nat) : List Fx → List Pkg00Front26.Yx
  | [] => []
  | x :: xs => x.kids n ++ kidsL n xs
end

/-- An effect with statements in a scope with `n` variables, and what the component creates after its first run. -/
def progE (n : Nat) (pre : Bool) (fn td : List Fx) (rest : List Pkg00Front26.Yx := []) : Pkg00Front26.Yx := .prog pre (fxL true n 0 fn) (fxL false n 0 td) (kidsL n fn) rest

/-- The variables that a script declares. -/
def declsZ : List StmtZ → Nat
  | [] => 0
  | .old s :: ss => decls [s] + declsZ ss
  | .prog .. :: ss => declsZ ss

/-- The script has an effect with statements. -/
def hasProg (ss : List StmtZ) : Bool := ss.any fun | .prog .. => true | _ => false

/-- The statements that are those of package 00-front-11. -/
def olds (ss : List StmtZ) : List Stmt := ss.filterMap fun | .old s => some s | _ => none

/-- The effects of a script that run after the template was created (step 3 of sec-createusereffect), as nodes behind the template. -/
def lateE (n : Nat) (ss : List StmtZ) : List Pkg00Front26.Yx := ss.flatMap fun
  | .prog false fn td => [progE n false fn td]
  | .old (.eff .user l fn td) => [.comp [] [.eff .user l fn td] []]
  | .old (.eff .mount l fn td) => [.comp [] [.eff .mount l fn td] []]
  | .old (.eff .destroy l fn td) => [.comp [] [.eff .destroy l fn td] []]
  | _ => []

/-- The other statements of a script in a scope with `n` variables, with the content `b`. What comes after a `$effect.pre` with statements is an instance of its own that is created
    after the first run of the effect (effect.pre.init): its place in the effect tree is behind the effect and its nested effects. -/
def frontE : Nat → List StmtZ → List Pkg00Front26.Yx → List Stmt × List Pkg00Front26.Yx
  | _, [], b => ([], b)
  | n, .prog true fn td :: ss, b => let r := frontE n ss b; ([], [progE n true fn td [.comp [] r.1 r.2]])
  | n, .prog false _ _ :: ss, b => frontE n ss b
  | n, .old (.eff .pre l fn td) :: ss, b => let r := frontE n ss b; (.eff .pre l fn td :: r.1, r.2)
  | n, .old (.eff _ _ _ _) :: ss, b => frontE n ss b
  | n, .old s :: ss, b => let r := frontE (n + decls [s]) ss b; (s :: r.1, r.2)

/-- A script in a scope with `n` variables and the content `b` of its instance. The content is an instance of its own, so that its special elements come first (svelte-head.hoisted). -/
def scriptE (n : Nat) (ss : List StmtZ) (b : List Pkg00Front26.Yx) : List Stmt × List Pkg00Front26.Yx :=
  if hasProg ss then frontE n ss (.comp [] [] b :: lateE (n + declsZ ss) ss) else (olds ss, b)

mutual
/-- A template node in a scope with `m` variables. -/
def Yz.toE (m : Nat) : Yz → List Pkg00Front26.Yx
  | .text e => [.text e]
  | .html e => [.html .html e]
  | .el tag ps kids =>
    [.el tag (attrsY tag (onlyHtmlZ kids) ps) ((ordered ps).flatMap (Part.hnds tag)) (ps.flatMap Part.hooks) (toEL m kids ++ innersE ps)] ++ focusE ps
  | .dyn e ps kids =>
    [.dyn .html e (attrsY "" false ps) ((ordered ps).flatMap (Part.hnds "")) (ps.flatMap Part.hooks) (toEL (m + 1) kids ++ innersE ps)] ++ focusE ps
  | .ifb c a b => [.ifb c (toEL m a) (toEL m b)]
  | .each keyed e body => [.each keyed e (toEL (m + 1) body)]
  | .key e body => [.key e (toEL (m + 1) body)]
  | .const e rest => [.const e (toEL (m + 1) rest)]
  | .snippet n body rest => [.snippet n (toEL (m + n) body) (toEL m rest)]
  | .srec n body rest => [.srec n (toEL (m + n) body) (toEL m rest)]
  | .render i args => [.render i args]
  | .comp props script body =>
    let r := scriptE (m + props.length) script (toEL (m + props.length + declsZ script) body)
    [.comp props r.1 r.2]
  | .latch c rest => [.comp [] [.state c, .eff .pre latchL [.set m (.lit .undef), .log latchL c] false] (toEL (m + 1) rest)]
  | .title e => [.el titleTag [] [] [] [.text e], .comp [] [.eff .user titleLabel [.log titleLabel e] false] []]
  | .pick c i j args => [.ifb c [.render i args] [.render j args]]
  | .two n a b rest => [.srec (n + 1) [.ifb (.var (m + n)) (toEL (m + n + 1) a) (toEL (m + n + 1) b)] (toEL m rest)]
  | .renderTwo i first n args => [.render i ((List.range n).map (fun j => args[j]?.getD (.lit .undef)) ++ [.lit (.bool first)])]
  | .await e pend tn ct has => [.await e (toEL m pend) (toEL (m + 1) tn) (toEL (m + 1) ct) has]
  | .boundary kids onerror hasF failed hasP pending =>
    [.boundary (toEL m kids) onerror hasF (toEL (m + 2) failed) hasP (toEL m pending)]

/-- `toE` of a fragment. -/
def toEL (m : Nat) : List Yz → List Pkg00Front26.Yx
  | [] => []
  | t :: ts => t.toE m ++ toEL m ts
end

/-- The component in the language of package 00-front-26. -/
def AppZ.toE (p : AppZ) : Pkg00Front26.AppY :=
  let r := scriptE p.props.length p.script (toEL (p.props.length + declsZ p.script) p.body)
  ⟨p.props, r.1, r.2, p.fuel⟩

/-- The program for the machine: for `hydrate` and `render` (`hy`), or for `mount`; `thr` says whether some expression can throw, and with
    `srv` the guards are in the order in which the server evaluates (`Pkg00Front26.AppY.lower`). -/
def AppZ.prog (hy thr : Bool) (p : AppZ) (srv : Bool := false) : AppX := page (p.toE.lower hy thr srv)

/-! ## The older languages are parts of this one -/

mutual
/-- A node of package 00-front-25. -/
def of25 : Pkg00Front25.Yx → Yz
  | .text e => .text e
  | .html e => .html e
  | .el tag ps kids => .el tag ps (of25L kids)
  | .dyn e ps kids => .dyn e ps (of25L kids)
  | .ifb c a b => .ifb c (of25L a) (of25L b)
  | .each keyed e body => .each keyed e (of25L body)
  | .key e body => .key e (of25L body)
  | .const e rest => .const e (of25L rest)
  | .snippet n body rest => .snippet n (of25L body) (of25L rest)
  | .srec n body rest => .srec n (of25L body) (of25L rest)
  | .render i args => .render i args
  | .boundary kids => .boundary (of25L kids) none false [] false []
  | .comp props script body => .comp props (script.map .old) (of25L body)
  | .title e => .title e
  | .pick c i j args => .pick c i j args
  | .two n a b rest => .two n (of25L a) (of25L b) (of25L rest)
  | .renderTwo i first n args => .renderTwo i first n args

/-- `of25` of each node. -/
def of25L : List Pkg00Front25.Yx → List Yz
  | [] => []
  | t :: ts => of25 t :: of25L ts
end

/-- A handler of package 00-front-26: a list of logs and assignments. -/
def ha26 : Act → HA
  | .log l e => .log l e
  | .set x e => .set x e

/-- The parts of a start tag of package 00-front-26. -/
def parts26 (as : List AttrX) (hs : List (Hnd (List Act))) (ks : List Hook) : List Part :=
  as.map .attr ++ hs.map (fun h => .on h.type h.cap (h.fn.map ha26)) ++ ks.map .hook

mutual
/-- A node of package 00-front-26, without its namespaces, which `page` gives. -/
def of26 : Pkg00Front26.Yx → Yz
  | .text e => .text e
  | .html _ e => .html e
  | .el tag as click hooks kids => .el tag.name (parts26 as click hooks) (of26L kids)
  | .dyn _ e as click hooks kids => .dyn e (parts26 as click hooks) (of26L kids)
  | .ifb c a b => .ifb c (of26L a) (of26L b)
  | .each keyed e body => .each keyed e (of26L body)
  | .key e body => .key e (of26L body)
  | .const e rest => .const e (of26L rest)
  | .snippet n body rest => .snippet n (of26L body) (of26L rest)
  | .srec n body rest => .srec n (of26L body) (of26L rest)
  | .render i args => .render i args
  | .comp props script body => .comp props (script.map .old) (of26L body)
  | .await e pend tn ct has => .await e (of26L pend) (of26L tn) (of26L ct) has
  | .boundary kids onerror hasF failed hasP pending => .boundary (of26L kids) onerror hasF (of26L failed) hasP (of26L pending)
  -- a `prog` is what `scriptE` makes of a statement of a script; it is no node of a template
  | .prog .. => .text (.lit .undef)

/-- `of26` of each node. -/
def of26L : List Pkg00Front26.Yx → List Yz
  | [] => []
  | t :: ts => of26 t :: of26L ts
end

end SvelteSSR.Pkg00Front27
