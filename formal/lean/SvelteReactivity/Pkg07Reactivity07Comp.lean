/-
  Annex D.1, package 07-reactivity-07: components as programs of the machine
  (`Pkg07Reactivity07Machine.lean`).

  `compile` gives the operations of the function of a component instance, in the order in which the client
  runtime performs them (sec-components, sec-effects): the script with its `$effect.pre`, the creation of the
  elements of the template, the child components and blocks in document order, the template effect that updates
  the texts, and the `$effect`s of the script, which are created when the component has been initialized.

  Clause references: sec-reactivity-effect-kinds, sec-createeffect, sec-effects.
-/
import SvelteReactivity.Pkg07Reactivity07Machine

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

/-- Code that a user writes in the function of an effect: it reads, writes, logs, reads the document and creates
  effects (`pre` true for `$effect.pre`), but creates no element and updates none. -/
inductive UFn (V X : Type) where
  | ret (td : Td V X)
  | read (s : Sig) (k : Except X V → UFn V X)
  | readU (s : Sig) (k : Except X V → UFn V X)
  | write (i : Nat) (v : V) (next : UFn V X)
  | say (l : List (Option V)) (next : UFn V X)
  | look (n : Nat) (k : Option V → UFn V X)
  | effect (pre : Bool) (nm : Nat) (body : UFn V X) (next : UFn V X)

/-- The kind of an effect that a user creates. -/
def ukind (pre : Bool) : Kd := if pre then .pre else .user

/-- User code as a function of an effect of the machine. -/
def UFn.toFn {V X : Type} : UFn V X → Fn V X
  | .ret td => .ret td
  | .read s k => .read s (fun r => (k r).toFn)
  | .readU s k => .readU s (fun r => (k r).toFn)
  | .write i v next => .write i v next.toFn
  | .say l next => .say l next.toFn
  | .look n k => .look n (fun r => (k r).toFn)
  | .effect p nm body next => .spawn (ukind p) nm body.toFn next.toFn

/-- The expression of a block: it reads signals and gives the keys of the branches to select
  (sec-control-flow). -/
inductive BFn (V X : Type) where
  | keys (ks : List Nat)
  | read (s : Sig) (k : Except X V → BFn V X)

/-- The function of a block effect with the given branches. -/
def BFn.toFn {V X : Type} (content : Nat → Fn V X) : BFn V X → Fn V X
  | .keys ks => .pick ks content
  | .read s k => .read s (fun r => (k r).toFn content)

mutual
/-- A component: the `$effect.pre`s of its script, the elements of its template, each with the expression of its
  text, the child components and blocks of its template, the name of its template effect, and the `$effect`s of
  its script. -/
inductive Comp (V X : Type) where
  | mk (pres : List (Nat × UFn V X)) (els : List (Nat × Sig)) (items : Items V X) (tn : Nat)
      (users : List (Nat × UFn V X))
/-- The child components and blocks of a template. The content of a branch is a component. -/
inductive Items (V X : Type) where
  | nil
  | child (c : Comp V X) (rest : Items V X)
  | block (nm : Nat) (test : BFn V X) (content : Nat → Comp V X) (rest : Items V X)
end

/-- An operation of the function of a component instance: an element of its template is created, or an effect. -/
inductive TOp (V X : Type) where
  | elem (n : Nat) (v : V)
  | eff (kd : Kd) (nm : Nat) (body : Fn V X)

/-- The function that performs the operations. -/
def toFn {V X : Type} : List (TOp V X) → Fn V X
  | [] => .ret .done
  | .elem n v :: l => .elem n v (toFn l)
  | .eff kd nm body :: l => .spawn kd nm body (toFn l)

variable {V X : Type} [Inhabited V]

/-- The template effect of a component: it reads the expressions, logs them and updates the texts. -/
def tplFn : List (Nat × Sig) → Fn V X
  | [] => .ret .done
  | (n, s) :: l => .read s (fun r => match r with
    | .ok v => .say [some v] (.text n v (tplFn l))
    | .error _ => tplFn l)

/-- The effects that a script creates. -/
def scriptOps (pre : Bool) (l : List (Nat × UFn V X)) : List (TOp V X) :=
  l.map (fun p => .eff (ukind pre) p.1 p.2.toFn)

mutual
/-- The operations of the function of a component. A template without expressions has no template effect. -/
def compile : Comp V X → List (TOp V X)
  | .mk pres els items tn users =>
    scriptOps true pres ++ (els.map (fun p => TOp.elem p.1 default) ++ (compileItems items ++
      ((if els.isEmpty then [] else [.eff .render tn (tplFn els)]) ++ scriptOps false users)))
/-- The operations for the child components and blocks of a template. -/
def compileItems : Items V X → List (TOp V X)
  | .nil => []
  | .child c rest => compile c ++ compileItems rest
  | .block nm test content rest => .eff .block nm (test.toFn (fun k => toFn (compile (content k)))) :: compileItems rest
end

end SvelteReactivity.Pkg07Reactivity07
