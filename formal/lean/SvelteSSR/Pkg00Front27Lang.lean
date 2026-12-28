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
import SvelteSSR.Pkg00Front26Keep
import SvelteSSR.Pkg00Front26Mean

namespace SvelteSSR.Pkg00Front27

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front25 (Part HA encL attrsY ordered propName titleTag titleLabel)

set_option autoImplicit false

/-! ## The language -/

/-- A template node of the language of packages 00-front-19 to 00-front-26. The constructs with the names of `Pkg00Front25.Yx` are those, and
    * `await e pend tn ct has`: `{#await e}pend{:then v}tn{:catch w}ct{/await}`, where `tn` and `ct` have one more variable;
    * `boundary kids onerror hasF failed hasP pending`: `<svelte:boundary>`, where the function of `onerror` has the error as one more
      variable, and `failed` the error and the reset function, which a handler calls by an assignment to it. -/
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
  | comp (props : List (Exp × Bool)) (script : List Stmt) (body : List Yz)
  | title (e : Exp)
  | pick (c : Exp) (i j : Nat) (args : List Exp)
  | two (n : Nat) (a b : List Yz) (rest : List Yz)
  | renderTwo (i : Nat) (first : Bool) (n : Nat) (args : List Exp)
  | await (e : Exp) (pend tn ct : List Yz) (has : Bool)
  | boundary (kids : List Yz) (onerror : Option (List Act)) (hasF : Bool) (failed : List Yz) (hasP : Bool) (pending : List Yz)
deriving Repr, Inhabited

/-- A component as it is given to `mount`, `render` and `hydrate`. -/
structure AppZ where
  props : List Val
  script : List Stmt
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

/-- The nodes that the parts put after the content. -/
def innersE (ps : List Part) : List Pkg00Front26.Yx := innerL (ps.flatMap Part.inner)

mutual
/-- A template node in a scope with `m` variables. -/
def Yz.toE (m : Nat) : Yz → List Pkg00Front26.Yx
  | .text e => [.text e]
  | .html e => [.html .html e]
  | .el tag ps kids =>
    [.el tag (attrsY tag (onlyHtmlZ kids) ps) ((ordered ps).flatMap (Part.hnds tag)) (ps.flatMap Part.hooks) (toEL m kids ++ innersE ps)]
  | .dyn e ps kids =>
    [.dyn .html e (attrsY "" false ps) ((ordered ps).flatMap (Part.hnds "")) (ps.flatMap Part.hooks) (toEL (m + 1) kids ++ innersE ps)]
  | .ifb c a b => [.ifb c (toEL m a) (toEL m b)]
  | .each keyed e body => [.each keyed e (toEL (m + 1) body)]
  | .key e body => [.key e (toEL (m + 1) body)]
  | .const e rest => [.const e (toEL (m + 1) rest)]
  | .snippet n body rest => [.snippet n (toEL (m + n) body) (toEL m rest)]
  | .srec n body rest => [.srec n (toEL (m + n) body) (toEL m rest)]
  | .render i args => [.render i args]
  | .comp props script body => [.comp props script (toEL (m + props.length + decls script) body)]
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
def AppZ.toE (p : AppZ) : Pkg00Front26.AppY := ⟨p.props, p.script, toEL (p.props.length + decls p.script) p.body, p.fuel⟩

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
  | .comp props script body => .comp props script (of25L body)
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
  | .comp props script body => .comp props script (of26L body)
  | .await e pend tn ct has => .await e (of26L pend) (of26L tn) (of26L ct) has
  | .boundary kids onerror hasF failed hasP pending => .boundary (of26L kids) onerror hasF (of26L failed) hasP (of26L pending)

/-- `of26` of each node. -/
def of26L : List Pkg00Front26.Yx → List Yz
  | [] => []
  | t :: ts => of26 t :: of26L ts
end

end SvelteSSR.Pkg00Front27
