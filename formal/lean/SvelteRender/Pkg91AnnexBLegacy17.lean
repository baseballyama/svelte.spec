/-
  Annex D.6 (SvelteRender), package 91-annex-b-legacy-17: `let:` directives in a parent component in runes mode
  (legacy.let.runes-mode).

  The model of the package 91-annex-b-legacy-12 says what the document shows: its flush evaluates every
  expression again, and the mode of a component plays no part. This file has the flush of an implementation, in
  which the mode matters: the client code that the compiler generates for `let:x={y}` is a derived of the slot
  prop, `$.derived` (StrictEquals) in a component in runes mode and `$.derived_safe_equal` (SafeEquals) in legacy
  mode, and an effect of the content runs again only if a signal that it read has changed.

  * `Eqs`: the equality of values that the signals use (sec-strictequals, sec-safeequals), and the changes inside
    of state proxies;
  * `mark`: a component in runes mode has the mark `$$runes` in its scope, as the component context of the
    generated code has the mode; `runesScope` reads it, so every derived has the equality of the component in
    whose template it is written;
  * `bndCh`, `envCh`, `rdCh`: whether a signal, a name or an expression has changed since the last flush: a
    derived whose dependencies did not change is not evaluated, and one that was evaluated has changed if its
    equality says so (sec-isdirty, sec-updatederived);
  * `cL`, `cN`, `cPs`: the flush, which evaluates a node again only if it is dirty (`nodeCh`), or if the
    implementation does it anyway (`again`: the reference has one effect for several expressions);
  * `Runs`: the states that such an implementation reaches.

  `Pkg91AnnexBLegacy17Sound.lean` proves that this flush gives what the flush of the package 12 gives, and
  `Pkg91AnnexBLegacy17Reqs.lean` has the requirement. See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg91AnnexBLegacy12Reqs

namespace SvelteRender.Pkg91AnnexBLegacy17

set_option autoImplicit false

open Pkg10TemplateTags06 (Rd Bnd Env Res eval envLook bndVal)
open Pkg91AnnexBLegacy12

/-! ## Equality -/

/-- What the signals need of the values: IsStrictlyEqual, whether a value is an Object, whether it is `NaN`, and
    `inner a b`: whether `a` and `b` are the same state proxy with other properties. The properties of a state
    proxy are sources of their own (sec-state-proxies), so who read them notices a change that StrictEquals of the
    proxy does not. A value here is the object with its present content: `strict a b` compares only the identity. -/
structure Eqs (V : Type) where
  strict : V → V → Bool
  isObj : V → Bool
  nan : V → Bool
  inner : V → V → Bool

/-- Equal primitive values are the same value. For objects this does not hold: an object that was mutated in place
    is equal to itself. -/
structure Eqs.Lawful {V : Type} (E : Eqs V) : Prop where
  prim : ∀ a b, E.strict a b = true → E.isObj a = false → a = b
  nan : ∀ a b, E.nan a = true → E.nan b = true → a = b

/-- SafeEquals (sec-safeequals). -/
def Eqs.safe {V : Type} (E : Eqs V) (a b : V) : Bool := if E.nan a then E.nan b else E.strict a b && !E.isObj a

/-- The equality of the derived that a `let:` directive gives, in a component in runes mode or in legacy mode
    (sec-createderived). -/
def Eqs.equals {V : Type} (E : Eqs V) (runes : Bool) (a b : V) : Bool :=
  if runes then E.strict a b else E.safe a b

/-! ## The mode of a scope -/

/-- The name that marks the scopes of a component in runes mode. No declaration can have it: names that start with
    `$$` are reserved. -/
def runesMark : String := "$$runes"

/-- A component as the compiler generates it: with the mark of its mode. The mark is a snippet block without
    content, which renders nothing. -/
def mark {V : Type} (C : Comp V) : Comp V :=
  if C.runes then { C with tmpl := C.tmpl ++ [.snippet runesMark [] []] } else C

/-- Whether a scope belongs to a component in runes mode. -/
def runesScope {V : Type} (env : Env V) : Bool := (env.map (·.1)).contains runesMark

/-! ## What has changed -/

section changes
variable {V : Type} (O : Ops V) (E : Eqs V)

/-- Whether an evaluated derived has changed: its equality tells its results apart, or it holds a state proxy with
    other properties. An exception is always a change. -/
def differs (runes : Bool) : Except V V → Except V V → Bool
  | .ok a, .ok b => !E.equals runes a b || E.inner a b
  | _, _ => true

/-- Whether an expression read something that has changed: `ρ` is what the names gave in its last evaluation, and
    `ch` which names have changed. Only the names that the last evaluation read count
    (sec-reactivity-reactions). -/
def rdCh {α : Type} (ρ : String → Res V V) (ch : String → Bool) : Rd V α → Bool
  | .ret _ | .err _ => false
  | .read x k => ch x || match (ρ x).2 with
    | .ok v => rdCh ρ ch (k v)
    | .error _ => false

/-! `σ0` are the values of the state cells at the last flush, `σ1` the present ones, and `W` the state cells that
were written since then with a value that is a change. -/

variable (σ0 σ1 : List V) (W : List Nat)

mutual
/-- Whether a binding has changed for who read it at the last flush. A getter (`getter`, or a thunk that is no
    derived), such as a slot prop, has changed if something that it read has; a derived only if its results differ
    too, by the equality of the mode of the component in which it is written. -/
def bndCh (getter : Bool) : Bnd V → Bool
  | .cell n => W.contains n || σ0.length ≤ n
  | .snip _ => false
  | .thunk memo e env => rdCh (envLook O.toOps σ0 env) (envCh env) e &&
      (getter || !memo || differs E (runesScope env) (eval O.toOps σ0 env e).2 (eval O.toOps σ1 env e).2)
/-- Whether a name has changed. The name `""` is the slot prop that a `let:` directive destructures. -/
def envCh : List (String × Bnd V) → String → Bool
  | [], _ => false
  | (y, b) :: env, x => if y = x then bndCh (y == "") b else envCh env x
end

/-- Whether an expression in the scope `env` has to be evaluated again. -/
def exCh {α : Type} (env : Env V) (e : Rd V α) : Bool :=
  rdCh (envLook O.toOps σ0 env) (envCh O E σ0 σ1 W env) e

/-- Whether an attribute has to be evaluated again. -/
def attrCh (env : Env V) : Attr V → Bool
  | .named _ v => exCh O E σ0 σ1 W env (avRd O v)
  | .spread _ => true

/-- Whether an effect of the node itself, without the fragments below it, has to run again. -/
def nodeCh (sc : Sc V) : Nd V → Bool
  | .expr e | .ifb e _ _ | .each e _ _ => exCh O E σ0 σ1 W (vals sc.env) e
  | .el _ attrs lets _ _ => attrs.any (attrCh O E σ0 σ1 W (vals (sc.enter O lets).env))
  | .render x _ _ => match List.lookup x sc.env with
    | some (.snip _ _ _ _) | some .invalid => false
    | _ => exCh O E σ0 σ1 W (vals sc.env) (.read x .ret : Rd V V)
  | _ => false

end changes

/-! ## The flush of the implementation -/

section
variable {V : Type} (O : Ops V) (P : List (Comp V)) (E : Eqs V)

/-- The fragments below a node whose own effects do not run: those that it has, which are `len`. Nothing is
    evaluated. -/
def partsOf (own : Own) (sc : Sc V) (hd : Hd V) (len : Nat) : Nd V → List (Sc V × List (Nd V))
  | .el _ _ lets _ kids | .frag _ lets kids => [(sc.enter O lets, kids)]
  | .ifb _ c a => [(sc.enter O [], if hd.key = some 1 then c else a)]
  | .each coll ctx body => (List.range len).map fun i => (itemSc O sc coll ctx i, body)
  | .comp c attrs lets kids => match P[c]? with
    | some C => [(childSc O C own sc attrs lets kids, C.tmpl)]
    | none => []
  | .slot attrs lets kids => match sc.up.fill (slotName attrs) with
    | some (.content l ns env up) => [(contentSc O l env up attrs (vals (sc.enter O lets).env), ns)]
    | some (.snip ps b env up) => [(snipSc O ps env up [slotObj O attrs] (vals (sc.enter O lets).env), b)]
    | none => [(sc.enter O lets, kids)]
  | .render x _ args => match List.lookup x sc.env with
    | some (.snip ps b env up) => [(snipSc O ps env up args (vals sc.env), b)]
    | _ => []
  | .text _ | .expr _ | .snippet _ _ _ => []

section flush
variable (σ0 : List V) (W : List Nat) (again : Nat → Bool)

mutual
/-- A flush of the instances of a fragment. -/
def cL : Nat → Sc V → List (Nd V) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _, _ => .error (.model "recursion bound exhausted")
  | n + 1, sc, nd :: ns, x :: xs, st => do
    let (x, st) ← cN n sc nd x st
    let (xs, st) ← cL n sc ns xs st
    pure (x :: xs, st)
  | _ + 1, _, [], [], st => .ok ([], st)
  | _ + 1, _, _, _, _ => .error (.model "instance mismatch")
/-- A flush of an instance. If nothing that its own effects read has changed, they do not run: the instance keeps
    its text, its attributes or its branch as they are. -/
def cN : Nat → Sc V → Nd V → In V → St V → R V (In V × St V)
  | n + 1, sc, nd, .node id hd own ps, st =>
    if nodeCh O E σ0 st.cells W sc nd || again id then do
      let (hd', parts) ← resolve O P st.cells own sc nd
      let (ps', st') ← if hd'.key = hd.key then cPs n parts ps st else mPs O P n parts st
      pure (.node id hd' own ps', st')
    else do
      let (ps', st') ← cPs n (partsOf O P own sc hd ps.length nd) ps st
      pure (.node id hd own ps', st')
  | _, _, _, _, _ => .error (.model "instance mismatch")
/-- A flush of the instances of fragments. -/
def cPs : Nat → List (Sc V × List (Nd V)) → List (In V) → St V → R V (List (In V) × St V)
  | 0, _, _, _ => .error (.model "recursion bound exhausted")
  | _ + 1, [], _, st => .ok ([], st)
  | n + 1, p :: ps, [], st => mPs O P n (p :: ps) st
  | n + 1, (sc, ns) :: ps, .fr ks :: xs, st => do
    let (ks, st) ← cL n sc ns ks st
    let (xs, st) ← cPs n ps xs st
    pure (.fr ks :: xs, st)
  | _ + 1, _, _, _ => .error (.model "instance mismatch")
end

end flush

/-- The state cells that the assignments `ws` change (sec-set). A write of an object is taken as a change, also in
    a component in runes mode, where one of the same object is none. -/
def written (σ0 σ1 : List V) (ws : List (Nat × V)) : List Nat := (ws.map (·.1)).filter fun c =>
  match σ0[c]?, σ1[c]? with
  | some a, some b => !E.safe a b
  | _, _ => true

/-- Assign values to state cells, and flush. -/
def step (n : Nat) (again : Nat → Bool) (sc : Sc V) (ns : List (Nd V)) (xs : List (In V)) (st : St V)
    (ws : List (Nat × V)) : R V (List (In V) × St V) :=
  cL O P E st.cells (written E st.cells (st.write ws).cells ws) again n sc ns xs (st.write ws)

section intact
variable (σ0 σ1 : List V)

mutual
/-- No derived of a component in runes mode that the binding is, or reads, holds an object that was mutated in place
    between `σ0` and `σ1`: if it had a value and has one that is equal to it by StrictEquals, and it is not a state
    proxy whose properties changed, it is the same value. Getters (`getter`) and the deriveds of components in
    legacy mode are not restricted. -/
def bndOk (getter : Bool) : Bnd V → Prop
  | .cell _ | .snip _ => True
  | .thunk memo e env => envOk env ∧ (getter = false → memo = true → runesScope env = true → ∀ a b : V,
      (eval O.toOps σ0 env e).2 = .ok a → (eval O.toOps σ1 env e).2 = .ok b →
      E.strict a b = true → E.inner a b = false → a = b)
/-- `bndOk` for the bindings of a scope. -/
def envOk : List (String × Bnd V) → Prop
  | [] => True
  | (y, b) :: env => bndOk (y == "") b ∧ envOk env
end

end intact

/-- `Intact`: no derived of a component in runes mode that is in a scope of the document `xs` holds an object that
    was mutated in place between `σ0` and `σ1` (`envOk`). In runes mode only the properties of state proxies are
    reactive, so the content of a component in runes mode does not follow such a mutation, which a component in
    legacy mode can make (`Pkg91AnnexBLegacy17Examples.lean`). -/
def Intact (attrs : List (Attr V)) (xs : List (In V)) (σ0 σ1 : List V) : Prop :=
  ∀ (path : List (Nat × Nat)) (sc : Sc V) (ns : List (Nd V)) (ys : List (In V)),
    At O P σ0 anywhere path Sc.top (root attrs) xs sc ns ys → envOk O E σ0 σ1 (vals sc.env)

/-- The states that the implementation reaches: the mount, and then assignments to state cells, each group followed
    by a flush, in which it may run effects that are not dirty (`again`). -/
inductive Runs (attrs : List (Attr V)) : List (In V) → St V → Prop
  | mount {n : Nat} {xs : List (In V)} {st : St V} :
      mL O P n Sc.top (root attrs) ⟨[], 0⟩ = .ok (xs, st) → Runs attrs xs st
  | flush {n : Nat} {xs xs' : List (In V)} {st st' : St V} (ws : List (Nat × V)) (again : Nat → Bool) :
      Runs attrs xs st → Intact O P E attrs xs st.cells (st.write ws).cells →
      step O P E n again Sc.top (root attrs) xs st ws = .ok (xs', st') → Runs attrs xs' st'

end

end SvelteRender.Pkg91AnnexBLegacy17
