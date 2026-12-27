/-
  Annex D.5 (SvelteStatic), work package 00-front-16: **a program that writes the proofs that a
  definition does not depend on positions** (notation.tests.whitespace-insignificant).

  `param c` proves, for the definition `c`, the theorem `R.c`: when the arguments of `c` are related
  (`rel`: equal, except that every `Span` is moved by one `Mv`), the results of `c` are related. This
  is the binary logical relation of the type of `c`; the proof follows the term `c`, and first proves
  the theorems of the constants that `c` uses. The statements and the proofs are checked by the
  kernel; the program is not trusted. A definition that reads a position in another way than by the
  functions of Pkg00Front16Core.lean has no such theorem, and `param` fails on it.
-/
import Lean
import SvelteStatic.Pkg00Front16Rel
import SvelteStatic.Pkg00Front16Attr

open Lean Meta Elab

namespace SvelteStatic.Pkg00Front16.Tool

/-- The name of the theorem of a constant. -/
def rN (c : Name) : Name := `SvelteStatic.Pkg00Front16.R ++ c
/-- The name of the function that moves the positions of a type. -/
def aN (c : Name) : Name := `SvelteStatic.Pkg00Front16.A ++ c
/-- The name of the relation of a structure with functions. -/
def sN (c : Name) : Name := `SvelteStatic.Pkg00Front16.S ++ c

def spanName : Name := `SvelteCore.Span

structure Env where
  sigma : Expr
  /-- type variables: the variable, its left version, the relation -/
  tys : List (FVarId × Expr × Expr) := []
  /-- variables: the variable, its left version, the proof -/
  vars : List (FVarId × Expr × Expr) := []
  /-- functions under recursion: name, induction hypothesis, position of the measure argument -/
  recs : List (Name × Expr × Nat) := []
  eqs : Array Expr := #[]
  /-- the constants on the way to this one, for messages -/
  path : List Name := []

structure St where
  span : NameMap Bool := {}

/-- `instantiateForall` with a message. -/
def instF (k : Nat) (t : Expr) (xs : Array Expr) : MetaM Expr := do
  try instantiateForall t xs catch _ => throwError "instF {k}: {t} for {xs}"

abbrev M := ReaderT Env (StateRefT St MetaM)

/-- The operations on states and results that `tr` replaces by their definitions. -/
def unfolded : List Name := [``StateT.bind, ``StateT.pure, ``StateT.map, ``StateT.lift, ``StateT.get, ``StateT.set,
  ``StateT.modifyGet, ``modify, ``modifyGet, ``get, ``getThe, ``set, ``throw, ``throwThe, ``Except.pure, ``Except.map,
  ``StateT.run, ``liftM, ``Function.comp, ``id]

/-- For well-founded recursion: the position of the argument whose size decreases. -/
initialize wfArg : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-! ## Types -/

partial def spanfulC (n : Name) (stk : List Name := []) : M Bool := do
  if n == spanName then return true
  if stk.contains n then return false
  if let some b := (← get).span.find? n then return b
  let env ← getEnv
  let r ← match env.find? n with
    | some (.inductInfo i) => i.ctors.anyM fun c => do
        let some ci := env.find? c | return false
        ci.type.getUsedConstants.anyM fun d => spanfulC d (n :: stk)
    | some (.defnInfo d) =>
      if ← forallTelescope d.type fun _ b => return b.isSort then
        d.value.getUsedConstants.anyM fun d => spanfulC d (n :: stk)
      else return false
    | _ => return false
  if stk.isEmpty || r then modify fun s => { s with span := s.span.insert n r }
  return r

/-- Whether a type contains positions (or a type variable). -/
def spanfulT (T : Expr) : M Bool := do
  if ← T.getUsedConstants.anyM (spanfulC ·) then return true
  let tys := (← read).tys
  return (T.find? fun e => e.isFVar && tys.any (·.1 == e.fvarId!)).isSome

/-- The left version of a term. -/
def sub (e : Expr) : M Expr := do
  if !e.hasFVar then return e
  let r ← read
  return e.replace fun
    | .fvar id => match r.vars.find? (·.1 == id) with
      | some x => some x.2.1
      | none => match r.tys.find? (·.1 == id) with
        | some x => some x.2.1
        | none => none
    | _ => none

def lam2 (A' A : Expr) (k : Expr → Expr → M Expr) : M Expr :=
  withLocalDeclD `x' A' fun x' => withLocalDeclD `x A fun x => do
    mkLambdaFVars #[x', x] (← k x' x)

def hasConst (n : Name) : M Bool := return (← getEnv).contains n

def getPath : M MessageData := return m!"\n  in {(← read).path}"

mutual
/-- `x` with its positions moved, for a type without functions. -/
partial def act (T : Expr) (x : Expr) : M Expr := do
  let T ← whnf T
  if !(← spanfulT T) then return x
  let s := (← read).sigma
  match T.getAppFnArgs with
  | (``List, #[A]) => mkAppM ``List.map #[← withLocalDeclD `x A fun y => do mkLambdaFVars #[y] (← act A y), x]
  | (``Option, #[A]) => mkAppM ``Option.map #[← withLocalDeclD `x A fun y => do mkLambdaFVars #[y] (← act A y), x]
  | (``Prod, #[A, B]) => mkAppM ``Prod.mk #[← act A (← mkAppM ``Prod.fst #[x]), ← act B (← mkAppM ``Prod.snd #[x])]
  | (n, _) =>
    ensureType n
    if ← hasConst (aN n) then return mkApp2 (mkConst (aN n)) s x
    throwError "act: no action on {T}{← getPath}"

/-- The relation of `T' `, `T` between `t'` and `t`. -/
partial def rel (T' T t' t : Expr) : M Expr := do
  let T ← whnf T
  if ← isProp T then return mkConst ``True
  if T.isProp then return ← mkAppM ``Iff #[t', t]
  if T.isAppOf ``Decidable then return mkConst ``True
  if T.isFVar then
    if let some (_, _, R) := (← read).tys.find? (·.1 == T.fvarId!) then return mkApp2 R t' t
  if let .forallE n A B bi := T then
    -- a function into Decidable
    if (← forallTelescope T fun _ b => return b.isAppOf ``Decidable) then return mkConst ``True
    if ← spanfulT T then
      let T' ← whnf T'
      let .forallE _ A' B' _ := T' | throwError "rel: {T'} is not a function type"
      if ← isProp A then
        return ← withLocalDecl (n.appendAfter "'") bi A' fun a' => withLocalDecl n bi A fun a => do
          mkForallFVars #[a', a] (← rel (B'.instantiate1 a') (B.instantiate1 a) (.app t' a') (.app t a))
      if (← whnf A).isSort && !(← whnf A).isProp then throwError "rel: polymorphic function type"
      return ← withLocalDecl (n.appendAfter "'") bi A' fun a' => withLocalDecl n bi A fun a => do
        withLocalDeclD (n.appendBefore "h") (← rel A' A a' a) fun h => do
          mkForallFVars #[a', a, h] (← rel (B'.instantiate1 a') (B.instantiate1 a)
            (Expr.headBeta (.app t' a')) (Expr.headBeta (.app t a)))
  if !(← spanfulT T) then return ← mkEq t' t
  let T' ← whnf T'
  let R := fun (A' A : Expr) => lam2 A' A (rel A' A)
  match T.getAppFnArgs, T'.getAppArgs with
  | (``List, #[A]), #[A'] => mkAppM ``L2 #[← R A' A, t', t]
  | (``Option, #[A]), #[A'] => mkAppM ``O2 #[← R A' A, t', t]
  | (``Prod, #[A, B]), #[A', B'] => mkAppM ``P2 #[← R A' A, ← R B' B, t', t]
  | (``Except, #[_, A]), #[_, A'] => mkAppM ``E2 #[← R A' A, t', t]
  | (``BEq, #[A]), #[A'] => mkAppM ``B2 #[← R A' A, t', t]
  | (n, _), _ =>
    ensureType n
    let s := (← read).sigma
    if ← hasConst (sN n) then return mkApp3 (mkConst (sN n)) s t' t
    if ← hasConst (aN n) then return ← mkEq t' (mkApp2 (mkConst (aN n)) s t)
    throwError "rel: no relation for {T}{← getPath}"

/-- Defines the action (or the relation, for a structure with functions) of a type that is not
    recursive. -/
partial def ensureType (n : Name) : M Unit := do
  if (← hasConst (aN n)) || (← hasConst (sN n)) then return
  let some (.inductInfo i) := (← getEnv).find? n | throwError "ensureType: {n} is no inductive type{← getPath}"
  if i.isRec || i.numParams != 0 || i.numIndices != 0 then
    throwError "ensureType: {n} is recursive or has parameters{← getPath}"
  let T := mkConst n
  let env ← getEnv
  -- a structure with a function or with such a structure
  let mut isS := false
  if isStructure env n then
    let ctor ← getConstInfo i.ctors.head!
    isS ← forallTelescope ctor.type fun xs _ => xs.anyM fun x => do
      let F ← whnf (← inferType x)
      if !(← spanfulT F) then return false
      if F.isForall then return true
      for d in F.getUsedConstants do
        if ← spanfulC d then
          if (← getEnv).find? d matches some (.inductInfo _) then
            if d != spanName then
              ensureType d
              if ← hasConst (sN d) then return true
      return false
  withLocalDeclD `σ (mkConst ``Mv) fun s => withReader (fun e => { sigma := s, path := n :: e.path }) do
    if isS then
      let v ← lam2 T T fun x' x => do
        let mut r := mkConst ``True
        for f in (getStructureFields env n).reverse do
          let p' ← mkProjection x' f
          let p ← mkProjection x f
          r := mkAnd (← rel (← inferType p') (← inferType p) p' p) r
        return r
      let v ← mkLambdaFVars #[s] v
      addDecl <| .defnDecl { name := sN n, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
    else
      let v ← withLocalDeclD `x T fun x => do
        if isStructure env n then
          let mut args := #[]
          for f in getStructureFields env n do
            let p ← mkProjection x f
            args := args.push (← act (← inferType p) p)
          mkLambdaFVars #[s, x] (mkAppN (mkConst i.ctors.head!) args)
        else
          let mut alts := #[]
          for c in i.ctors do
            let ci ← getConstInfo c
            alts := alts.push (← forallTelescope ci.type fun ys _ => do
              mkLambdaFVars ys (mkAppN (mkConst c) (← ys.mapM fun y => do act (← inferType y) y)))
          let e := mkAppN (mkConst (mkCasesOnName n) [1]) (#[.lam `x T T .default, x] ++ alts)
          mkLambdaFVars #[s, x] e
      addAndCompile <| .defnDecl { name := aN n, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }
      setReducibilityStatus (aN n) .reducible
end

/-! ## Between a relation and equality -/

mutual
/-- From the related values of a type without positions, their equality. -/
partial def toEq (P pf : Expr) : M Expr := do
  let P := (← instantiateMVars P).headBeta
  match P.getAppFnArgs with
  | (``Eq, _) => return pf
  | (`SvelteStatic.Pkg00Front16.Src, _) => return pf
  | (``Iff, _) => mkAppM ``propext #[pf]
  | (``L2, #[A', A, R, _, _]) => mkAppM ``L2.toEq #[← toEqFn A' A R, pf]
  | (``O2, #[A', A, R, _, _]) => mkAppM ``O2.toEq #[← toEqFn A' A R, pf]
  | (``E2, #[_, A', A, R, _, _]) => mkAppM ``E2.toEq #[← toEqFn A' A R, pf]
  | (``P2, #[A', A, B', B, R, Q, _, _]) => mkAppM ``P2.toEq #[← toEqFn A' A R, ← toEqFn B' B Q, pf]
  | _ =>
    if let .forallE n A _ _ := P then
      return ← withLocalDeclD n A fun a => do
        let P1 ← instF 0 P #[a, a]
        let .forallE _ D _ _ := P1 | throwError "toEq: {P}"
        let r := mkApp2 pf a a
        let r := .app r (← fromEq D (← mkEqRefl a))
        mkFunExt (← mkLambdaFVars #[a] (← toEq (← inferType r) r))
    let P2 ← whnfR P
    if P2 != P then return ← toEq P2 pf
    throwError "toEq: {P}{← getPath}"

/-- `toEq` for the items of a list, an option or a pair. -/
partial def toEqFn (A' A R : Expr) : M Expr :=
  withLocalDeclD `x' A' fun x' => withLocalDeclD `x A fun x => do
    let D := (mkApp2 R x' x).headBeta
    withLocalDeclD `h D fun hx => do mkLambdaFVars #[x', x, hx] (← toEq D hx)

/-- From the equality of two values of a type without positions, the relation `P` between them. -/
partial def fromEq (P pf : Expr) : M Expr := do
  let P := (← instantiateMVars P).headBeta
  match P.getAppFnArgs with
  | (``True, _) => return mkConst ``True.intro
  | (``Eq, _) => return pf
  | (``Iff, _) => mkAppM ``Iff.of_eq #[pf]
  | (``L2, #[_, A, R, _, _]) => mkAppOptM ``L2.ofEq #[none, R, ← r A R, none, none, pf]
  | (``O2, #[_, A, R, _, _]) => mkAppOptM ``O2.ofEq #[none, R, ← r A R, none, none, pf]
  | (``E2, #[_, _, A, R, _, _]) => mkAppOptM ``E2.ofEq #[none, none, R, ← r A R, none, none, pf]
  | (``P2, #[_, A, _, B, R, Q, _, _]) =>
    mkAppOptM ``P2.ofEq #[none, none, R, Q, ← r A R, ← r B Q, none, none, pf]
  | (``B2, #[A', A, R, _, _]) => mkAppOptM ``B2.ofEq #[none, R, ← toEqFn A' A R, none, none, pf]
  | _ =>
    if let .forallE n' A' _ _ := P then
      return ← withLocalDeclD n' A' fun a' => do
        let .forallE n A _ _ ← instF 1 P #[a'] | throwError "fromEq: {P}"
        withLocalDeclD n A fun a => do
          let .forallE m D _ _ ← instF 2 P #[a', a] | throwError "fromEq: {P}"
          withLocalDeclD m D fun hx => do
            let C ← instF 3 P #[a', a, hx]
            let e ← toEq D hx
            mkLambdaFVars #[a', a, hx] (← fromEq C (← mkCongr pf e))
    let P2 ← whnfR P
    if P2 != P then return ← fromEq P2 pf
    throwError "fromEq: {P}{← getPath}"
where r (A R : Expr) : M Expr :=
  withLocalDeclD `x A fun x => do
    mkLambdaFVars #[x] (← fromEq (mkApp2 R x x).headBeta (← mkEqRefl x))
end

/-- A proof of the relation `E` from a proof of the relation of the type of the value. -/
partial def conv (E pf : Expr) : M Expr := do
  let E := (← instantiateMVars E).headBeta
  let P := (← instantiateMVars (← inferType pf)).headBeta
  if P == E then return pf
  match P.getAppFnArgs, E.getAppFnArgs with
  | (``Eq, #[_, _, _]), (``Eq, _) => return pf
  | (``Eq, #[_, _, _]), (``True, _) => return mkConst ``True.intro
  | (``Eq, #[_, _, _]), _ => try fromEq E pf catch ex => throwError "conv: {P}\nto {E}: {ex.toMessageData}"
  | (``L2, #[A', A, R, _, _]), (``L2, #[_, _, S, _, _]) =>
    if ← isDefEq R S then return pf
    mkAppOptM ``L2.mono #[none, none, R, S, ← m A' A R S, none, none, pf]
  | (``O2, #[A', A, R, _, _]), (``O2, #[_, _, S, _, _]) =>
    if ← isDefEq R S then return pf
    mkAppOptM ``O2.mono #[none, none, R, S, ← m A' A R S, none, none, pf]
  | (``P2, #[A', A, B', B, R, Q, _, _]), (``P2, #[_, _, _, _, S, T, _, _]) =>
    if (← isDefEq R S) && (← isDefEq Q T) then return pf
    mkAppOptM ``P2.mono #[none, none, none, none, R, Q, S, T, ← m A' A R S, ← m B' B Q T, none, none, pf]
  | _, _ =>
    if ← isDefEq P E then return pf
    if !(← isProp P) then throwError "conv: not a proof: {← ppExpr pf}\nfor {E}{← getPath}"
    if P.isForall && E.isForall then
      return ← forallBoundedTelescope E (some 3) fun ys E1 => do
        if ys.size == 3 then
          let P1 ← instF 4 P #[ys[0]!, ys[1]!]
          if let .forallE _ D _ _ := P1 then
            let h ← conv D ys[2]!
            return ← mkLambdaFVars ys (← conv E1 (mkApp3 pf ys[0]! ys[1]! h))
        throwError "conv: {P}\nto {E}{← getPath}"
    throwError "conv: {P}\nto {E}{← getPath}"
where m (A' A R S : Expr) : M Expr :=
  withLocalDeclD `x' A' fun x' => withLocalDeclD `x A fun x => do
    withLocalDeclD `h (mkApp2 R x' x).headBeta fun hx => do
      mkLambdaFVars #[x', x, hx] (← conv (mkApp2 S x' x).headBeta hx)

/-! ## The relation of a value with moved positions -/

/-- `rel T (act T x) x`. -/
partial def actRel (T x : Expr) : M Expr := do
  let T ← whnf T
  if !(← spanfulT T) then return ← mkEqRefl x
  let R := fun (A : Expr) => lam2 A A (rel A A)
  let k := fun (A : Expr) => withLocalDeclD `x A fun y => do mkLambdaFVars #[y] (← actRel A y)
  let f := fun (A : Expr) => withLocalDeclD `x A fun y => do mkLambdaFVars #[y] (← act A y)
  match T.getAppFnArgs with
  | (``List, #[A]) => mkAppOptM ``L2.ofMap #[none, ← R A, ← f A, ← k A, x]
  | (``Option, #[A]) => mkAppOptM ``O2.ofMap #[none, ← R A, ← f A, ← k A, x]
  | (``Prod, #[A, B]) => mkAppM ``And.intro #[← actRel A (← mkAppM ``Prod.fst #[x]), ← actRel B (← mkAppM ``Prod.snd #[x])]
  | _ => mkEqRefl (← act T x)

/-- `x' = act T x` from `rel T x' x`. -/
partial def relAct (T x' x pf : Expr) : M Expr := do
  let T ← whnf T
  if !(← spanfulT T) then return pf
  let k := fun (A : Expr) => withLocalDeclD `x' A fun y' => withLocalDeclD `x A fun y => do
    withLocalDeclD `h (← rel A A y' y) fun h => do mkLambdaFVars #[y', y, h] (← relAct A y' y h)
  let R := fun (A : Expr) => lam2 A A (rel A A)
  let f := fun (A : Expr) => withLocalDeclD `x A fun y => do mkLambdaFVars #[y] (← act A y)
  match T.getAppFnArgs with
  | (``List, #[A]) => mkAppOptM ``L2.toMap #[none, ← R A, ← f A, ← k A, none, none, pf]
  | (``Option, #[A]) => mkAppOptM ``O2.toMap #[none, ← R A, ← f A, ← k A, none, none, pf]
  | (``Prod, #[A, B]) =>
    let a ← relAct A (← mkAppM ``Prod.fst #[x']) (← mkAppM ``Prod.fst #[x]) (← mkAppM ``And.left #[pf])
    let b ← relAct B (← mkAppM ``Prod.snd #[x']) (← mkAppM ``Prod.snd #[x]) (← mkAppM ``And.right #[pf])
    mkAppOptM ``Prod.ext #[none, none, x', ← act T x, a, b]
  | _ => return pf

/-! ## Statements -/

/-- Variables with their left versions and proofs: `x', x, h` for each `x` (`x', x` for a proof, and
    `α', α, R` for a type). -/
partial def withTriples {α : Type} (xs : Array Expr) (k : Array Expr → M α) (acc : Array Expr := #[]) : M α := do
  if h : 0 < xs.size then
    let x := xs[0]
    let rest := xs.extract 1 xs.size
    let A ← inferType x
    let A' ← sub A
    let n := (← x.fvarId!.getUserName).eraseMacroScopes
    let Aw ← whnf A
    withLocalDeclD (n.appendAfter "'") A' fun x' => do
      if Aw.isSort && !Aw.isProp then
        withLocalDeclD (n.appendBefore "R") (← mkArrow x' (← mkArrow x (mkSort 0))) fun R =>
          withReader (fun e => { e with tys := (x.fvarId!, x', R) :: e.tys }) do
            withTriples rest k (acc ++ #[x', x, R])
      else if ← isProp A then
        withReader (fun e => { e with vars := (x.fvarId!, x', mkConst ``True.intro) :: e.vars }) do
          withTriples rest k (acc ++ #[x', x])
      else
        withLocalDeclD (n.appendBefore "h") (← rel A' A x' x) fun h =>
          withReader (fun e => { e with vars := (x.fvarId!, x', h) :: e.vars }) do
            withTriples rest k (acc ++ #[x', x, h])
  else k acc

/-- Runs `k` with a variable for the change of positions. -/
def withSigma {α : Type} (k : Expr → M α) : M α :=
  withLocalDeclD `σ (mkConst ``Mv) fun s => withReader (fun e => { sigma := s, path := e.path }) (k s)

/-- The statement of the theorem of a constant. -/
def stmtOf (c : Name) : M Expr := do
  let ci ← getConstInfo c
  withSigma fun s => forallTelescope ci.type fun xs B => withTriples xs fun ts => do
    let e := mkAppN (mkConst c (ci.levelParams.map mkLevelParam)) xs
    mkForallFVars (#[s] ++ ts) (← rel (← sub B) B (← sub e) e)

def addThm (n : Name) (ls : List Name) (type value : Expr) : M Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if value.hasExprMVar || value.hasLevelMVar then throwError "addThm {n}: metavariables{← getPath}\n{value}"
  try addDecl <| .thmDecl { name := n, levelParams := ls, type, value }
  catch ex => throwError "addThm {n}{← getPath}: {ex.toMessageData}"

/-! ## Proofs about matches -/

def runTac (g : MVarId) (stx : MetaM Syntax) : MetaM (List MVarId) := do
  let s ← stx
  let (gs, _) ← (Term.withSynthesize <| Tactic.run g (Tactic.evalTactic s) : TermElabM _).run {}
  return gs

/-- One step of `close_field`. -/
macro "close_field1" : tactic => 
  `(tactic| first | assumption | rfl | refine L2.ofMap ?_ _ | refine O2.ofMap ?_ _ | refine And.intro ?_ ?_ | exact L2.nil | exact O2.none | refine L2.cons ?_ ?_ | refine O2.some ?_ | intro _ | simp only [act_simp])
/-- Closes the relation between a field and the same field with moved positions. -/
macro "close_field" : tactic => `(tactic| ((try subst_vars) <;> (try simp only [act_simp]) <;> repeat' close_field1))

/-- Closes `rel T (act' x) x` for a field, where the left side is what the action of a constructor
    gives. -/
def closeField (g : MVarId) : M Unit := g.withContext do
  let P := (← instantiateMVars (← g.getType)).headBeta
  try
    match P.getAppFnArgs with
    | (``True, _) => g.assign (mkConst ``True.intro); return
    | (``Eq, #[_, _, _]) => g.refl; return
    | _ => pure ()
  catch _ => pure ()
  if ← (try g.assumption; pure true catch _ => pure false) then return
  -- parts of related pairs
  let rec parts (h : Expr) (fuel : Nat) : M Bool := do
    let ty := (← instantiateMVars (← inferType h)).headBeta
    if ← isDefEq ty P then g.assign h; return true
    match fuel with
    | 0 => return false
    | f + 1 =>
      if ty.isAppOf ``P2 then
        return (← parts (← mkAppM ``P2.fst #[h]) f) || (← parts (← mkAppM ``P2.snd #[h]) f)
      return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← parts d.toExpr 6 then return
  let gs ← runTac g `(tactic| close_field)
  unless gs.isEmpty do throwError "closeField: {P}"

/-- The free variable, or the instance `Decidable`, on which the evaluation of a match waits, and the
    evaluated match. -/
partial def stuckOn (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← whnfCore e
  match e with
  | .proj S i s => return (← stuckOn s).map fun (x, s) => (x, .proj S i s)
  | .fvar _ => return some (e, e)
  | _ =>
    let f := e.getAppFn
    let .const n _ := f | return none
    let env ← getEnv
    let args := e.getAppArgs
    let major := fun (k : Nat) => do
      let some a := args[k]? | return none
      return (← stuckOn a).map fun (x, a) => (x, mkAppN f (args.set! k a))
    if let some (.recInfo r) := env.find? n then return ← major r.getMajorIdx
    if isCasesOnRecursor env n then
      let i ← getConstInfoInduct n.getPrefix
      return ← major (i.numParams + 1 + i.numIndices)
    if n == ``ite || n == ``dite then
      let i ← whnfCore args[2]!
      if i.isAppOf ``Decidable.isTrue || i.isAppOf ``Decidable.isFalse then
        let some e2 ← delta? (mkAppN f (args.set! 2 i)) | return none
        return ← stuckOn e2.headBeta
      return some (args[2]!, e)
    if let some e2 ← unfoldDefinition? e then return ← stuckOn e2
    if let some e2 ← delta? e then return ← stuckOn e2.headBeta
    return none

/-- Whether a closed proposition is decided. -/
def decideClosed (P : Expr) : MetaM (Option (Bool × Expr)) := do
  if P.hasFVar then return none
  for b in [true, false] do
    let Q := if b then P else mkNot P
    try return some (b, ← mkDecideProof Q) catch _ => pure ()
  return none

mutual
/-- Proves the goal `RM (match on left versions) (match)` by cases; `hs` are the proofs for the
    alternatives (functions of the triples of the fields and of the equations). -/
partial def matchGoal (g : MVarId) (hs : Array FVarId) (depth : Nat := 0) : M Unit := g.withContext do
  if depth > 60 then throwError "matchGoal: too deep"
  let t := (← instantiateMVars (← g.getType)).headBeta
  let e := t.appArg!
  let e' := t.appFn!.appArg!
  let r ← whnfMatcherAlt e hs
  match r with
  | some (i, fields) =>
    let some (_, fields') ← whnfMatcherAlt e' hs | throwError "matchGoal: the left side is stuck: {e'}"
    let hty ← inferType (.fvar hs[i]!)
    let mut p := Expr.fvar hs[i]!
    let mut ty := hty
    let mut goals := #[]
    for (a', a) in fields'.zip fields do
      let ty0 := ty
      ty ← try instF 5 ty #[a', a] catch _ => throwError "matchGoal: fields {fields} for {ty0} of {hty}"

      p := mkApp2 p a' a
      if !(← isProp (← inferType a)) then
        let .forallE _ D B _ := ty | throwError "matchGoal"
        let m ← mkFreshExprMVar D
        goals := goals.push m.mvarId!
        p := .app p m
        ty := B.instantiate1 m
    while ty.isForall do
      let .forallE _ D B _ := ty | break
      let m ← mkFreshExprMVar D
      if D.isConstOf ``True then m.mvarId!.assign (mkConst ``True.intro) else m.mvarId!.refl
      p := .app p m
      ty := B.instantiate1 m
    for m in goals do closeField m
    unless ← isDefEq (← inferType p) t do throwError "matchGoal: {← inferType p}\nfor {t}"
    g.assign p
  | none =>
    let some (x, er) ← stuckOn e | throwError "matchGoal: stuck {e}"
    if x.isFVar then
      casesOnVar g x.fvarId! hs depth
    else
      -- a comparison with a literal, the same on both sides; first, the left versions are replaced
      let D ← whnf (← inferType x)
      unless D.isAppOfArity ``Decidable 1 do throwError "matchGoal: stuck on {x}"
      let P := D.appArg!
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let Q := (← instantiateMVars d.type).headBeta
        if Q.isAppOfArity ``Eq 3 && Q.appArg!.isFVar && Q.appFn!.appArg!.isFVar &&
            Q.appArg! != Q.appFn!.appArg! && P.containsFVar Q.appArg!.fvarId! then
          let (sb, g2) ← substCore g d.fvarId (symm := false) (clearH := true) (tryToSkip := false)
          return ← matchGoal g2 (hs.map fun h => (sb.get h).fvarId!) (depth + 1)
      let some (x', er') ← stuckOn e' | throwError "matchGoal: stuck {e'}"
      unless x' == x do throwError "matchGoal: stuck on {x'} and {x}"
      let t := mkApp2 t.appFn!.appFn! er' er
      let m ← withLocalDeclD `z (← inferType x) fun z => do
        mkLambdaFVars #[z] ((t.replace fun s => if s == x then some z else none))
      let go := fun (g : MVarId) (v : Expr) => do
        -- `v` is the value of the instance
        let q ← mkAppOptM ``Subsingleton.elim #[← inferType x, none, v, x]
        let g2 ← mkFreshExprSyntheticOpaqueMVar (m.beta #[v])
        g.assign (← mkEqNDRec m g2 q)
        return g2.mvarId!
      match ← decideClosed P with
      | some (b, h) => matchGoal (← go g (← mkAppM (if b then ``Decidable.isTrue else ``Decidable.isFalse) #[h])) hs (depth + 1)
      | none =>
        let (s1, s2) ← g.byCases P (← mkFreshId)
        s1.mvarId.withContext do
          let g2 ← go s1.mvarId (← mkAppM ``Decidable.isTrue #[.fvar s1.fvarId])
          let some (_, l, _) := P.eq? | throwError "matchGoal: {P}"
          if l.isFVar then
            let (sb, g2) ← substCore g2 s1.fvarId (symm := false) (clearH := true) (tryToSkip := false)
            matchGoal g2 (hs.map fun h => (sb.get h).fvarId!) (depth + 1)
          else matchGoal g2 hs (depth + 1)
        s2.mvarId.withContext do
          matchGoal (← go s2.mvarId (← mkAppM ``Decidable.isFalse #[.fvar s2.fvarId])) hs (depth + 1)

partial def casesOnVar (g : MVarId) (x : FVarId) (hs : Array FVarId) (depth : Nat) : M Unit := g.withContext do
  -- the proof that relates x
  let mut found : Option LocalDecl := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let P := (← instantiateMVars d.type).headBeta
    if ← isProp P then
      if P.isAppOfArity ``Eq 3 || P.isAppOf ``L2 || P.isAppOf ``O2 || P.isAppOf ``E2 || P.isAppOf ``P2 then
        let r := P.appArg!
        let l := P.appFn!.appArg!
        if P.isAppOf ``Eq then
          if (r == .fvar x || r.isApp && r.appArg! == .fvar x && !r.appFn!.appArg!.isFVar == false) && l.isFVar then found := some d
        else if r == .fvar x || l == .fvar x then found := some d
      else if P.getAppNumArgs == 3 && P.appArg! == .fvar x then
        if let .const n _ := P.getAppFn then
          if (`SvelteStatic.Pkg00Front16.S).isPrefixOf n then found := some d
  let fin := fun (g : MVarId) (s : FVarSubst) => do
    let hs := hs.map fun h => (s.get h).fvarId!
    matchGoal g hs (depth + 1)
  match found with
  | none =>
    let ss ← g.cases x
    for s in ss do fin s.mvarId s.subst
  | some d =>
    let P := (← instantiateMVars d.type).headBeta
    if P.isAppOf ``Eq then
      -- replace the left version, then cases on x
      let l := P.appFn!.appArg!
      let r ← substCore g d.fvarId (symm := false) (clearH := true) (tryToSkip := false)
      let _ := l
      let (s, g) := r
      let x := (s.get x).fvarId!
      let ss ← g.cases x
      for s2 in ss do
        let hs := hs.map fun h => (s2.subst.get (s.get h).fvarId!).fvarId!
        matchGoal s2.mvarId hs (depth + 1)
    else if P.isAppOf ``P2 then
      -- both sides are pairs
      let l := P.appFn!.appArg!
      if l.isFVar then
        let ss ← g.cases l.fvarId!
        for s in ss do fin s.mvarId s.subst
      else if P.appArg!.isFVar then
        let ss ← g.cases P.appArg!.fvarId!
        for s in ss do
          let h := (s.subst.get d.fvarId).fvarId!
          let hs := hs.map fun h => (s.subst.get h).fvarId!
          s.mvarId.withContext do
            let ty := (← instantiateMVars (← inferType (.fvar h))).headBeta
            let #[_, _, _, _, R, Q, p', p] := ty.getAppArgs | throwError "casesOnVar: {ty}"
            let c1 := (mkApp2 R (← whnf (.proj ``Prod 0 p')) (← whnf (.proj ``Prod 0 p))).headBeta
            let c2 := (mkApp2 Q (← whnf (.proj ``Prod 1 p')) (← whnf (.proj ``Prod 1 p))).headBeta
            let g2 ← s.mvarId.assert `h1 c1 (.proj ``And 0 (.fvar h))
            let (_, g2) ← g2.intro1
            let g2 ← g2.assert `h2 c2 (.proj ``And 1 (.fvar h))
            let (_, g2) ← g2.intro1
            matchGoal (← g2.tryClear h) hs (depth + 1)
    else if P.isAppOf ``L2 || P.isAppOf ``O2 || P.isAppOf ``E2 then
      let ss ← g.cases d.fvarId
      for s in ss do fin s.mvarId s.subst
    else
      throwError "casesOnVar: {P}"

/-- If `e` evaluates to one of the alternatives (free variables whose proofs are `hs`), its index
    and the fields. -/
partial def whnfMatcherAlt (e : Expr) (hs : Array FVarId) : M (Option (Nat × Array Expr)) := do
  let e ← whnf e
  let .fvar a := e.getAppFn | return none
  for h : i in [0:hs.size] do
    let P ← inferType (.fvar hs[i])
    -- the alternative is the head of the last or of the last but one argument of the conclusion
    let ok ← forallTelescope P fun _ B => do
      let r := B.headBeta
      return r.appArg!.getAppFn == .fvar a || r.appFn!.appArg!.getAppFn == .fvar a
    if ok then return some (i, e.getAppArgs)
  return none
end

/-- The parts of a `match` or of `casesOn`: parameters, discriminants, alternatives. -/
structure MShape where
  params : Nat
  discrs : Nat
  alts : Nat
  uPos : Option Nat
deriving Inhabited

def shapeOf (c : Name) : MetaM (Option MShape) := do
  let env ← getEnv
  if let some i ← getMatcherInfo? c then
    return some ⟨i.numParams, i.numDiscrs, i.numAlts, i.uElimPos?⟩
  if isCasesOnRecursor env c then
    let i ← getConstInfoInduct c.getPrefix
    let ci ← getConstInfo c
    if i.numIndices != 0 then return none
    let u := if ci.levelParams.length > i.levelParams.length then some 0 else none
    return some ⟨i.numParams, 1, i.ctors.length, u⟩
  return none

/-- The theorem of a match: related discriminants and related alternatives give related results. In
    an alternative the discriminants are known to be the patterns. -/
def genMatcher (c : Name) (sh : MShape) : M Unit := do
  withLCtx {} #[] do
  let ci ← getConstInfo c
  let some up := sh.uPos | throwError "genMatcher: {c} is not large"
  let u := ci.levelParams[up]!
  -- the parameters are types of `Type`
  let ls := ci.levelParams.map fun n => if n == u then mkLevelParam n else Level.zero
  let ciType := ci.type.instantiateLevelParams ci.levelParams ls
  withSigma fun s => forallBoundedTelescope ciType sh.params fun ps T1 => withTriples ps fun pts => do
    let lv := mkSort (.param u)
    withLocalDeclD `M' lv fun Ml => withLocalDeclD `M lv fun Mr => do
    withLocalDeclD `RM (← mkArrow Ml (← mkArrow Mr (mkSort 0))) fun RM => do
    let .forallE _ motT _ _ := T1 | throwError "genMatcher: motive"
    let motC := fun (m : Expr) (mt : Expr) => forallTelescope mt fun ys _ => mkLambdaFVars ys m
    let motR ← motC Mr motT
    let motL ← motC Ml (← sub motT)
    -- the patterns, with a variable motive
    withLocalDeclD `motive motT fun mv => do
    let T2v ← instF 6 T1 #[mv]
    forallBoundedTelescope T2v sh.discrs fun ds T3v => withTriples ds fun dts => do
      let e := mkAppN (mkConst c ls) (ps ++ #[motR] ++ ds)
      let e' := mkAppN (mkConst c ls) ((← ps.mapM sub) ++ #[motL] ++ (← ds.mapM sub))
      let altTys ← forallBoundedTelescope T3v sh.alts fun as _ => as.mapM fun a => do inferType a
      let rec go (i : Nat) (alts' alts hs : Array Expr) : M Unit := do
        if h : i < altTys.size then
          let av := altTys[i]
          let aR := (av.replaceFVar mv motR)
          let aR ← forallTelescope aR fun ys b => mkForallFVars ys b.headBeta
          let aL := (← sub av).replaceFVar mv motL
          let aL ← forallTelescope aL fun ys b => mkForallFVars ys b.headBeta
          withLocalDeclD (.mkSimple s!"f{i}'") aL fun f' => withLocalDeclD (.mkSimple s!"f{i}") aR fun f => do
            let H ← forallTelescope av fun ys b => withTriples ys fun yts => do
              let pats := b.getAppArgs
              let concl := mkApp2 RM (mkAppN f' (← ys.mapM sub)) (mkAppN f ys)
              let eqs ← (ds.zip pats).mapM fun (d, p) => do
                if ← isProp (← inferType d) then return mkConst ``True else mkEq d p
              let concl ← eqs.foldrM (fun q r => mkArrow q r) concl
              mkForallFVars yts concl
            withLocalDeclD (.mkSimple s!"h{i}") H fun h => go (i + 1) (alts'.push f') (alts.push f) (hs.push h)
        else
          let concl := mkApp2 RM (mkAppN e' alts') (mkAppN e alts)
          let g ← mkFreshExprMVar concl
          matchGoal g.mvarId! (hs.map (·.fvarId!))
          let mut all := #[s] ++ pts ++ #[Ml, Mr, RM] ++ dts
          for i in [0:alts.size] do all := all ++ #[alts'[i]!, alts[i]!, hs[i]!]
          let ty ← mkForallFVars all concl
          let v ← mkLambdaFVars all (← instantiateMVars g)
          addThm (rN c) [u] ty v
      go 0 #[] #[] #[]

/-! ## The translation -/

def isLocalC (n : Name) : Bool :=
  let n := privateToUserName n
  (`SvelteStatic).isPrefixOf n || (`SvelteCore).isPrefixOf n || (`SvelteSyntax).isPrefixOf n ||
  (`SvelteRender).isPrefixOf n || (`SvelteSSR).isPrefixOf n

/-- The state and the errors of a monad `StateT S (Except X)`. -/
def stateT? (m : Expr) : MetaM (Option (Expr × Expr)) := do
  let m ← whnfR m
  if m.isAppOfArity ``StateT 2 then
    let x ← whnfR m.appArg!
    if x.isAppOfArity ``Except 1 then return some (m.appFn!.appArg!, x.appArg!)
  return none

def recInfo? (c : Name) : MetaM (Option (Array Name)) := do
  let env ← getEnv
  if let some i := Structural.eqnInfoExt.find? env c then return some i.declNames
  if let some i := WF.eqnInfoExt.find? env c then return some i.declNames
  return none

/-- The position of the argument that decreases. -/
def recPos (c : Name) : MetaM Nat := do
  if let some k := (← wfArg.get).find? c then return k
  if let some i := Structural.eqnInfoExt.find? (← getEnv) c then return i.recArgPos
  throwError "recPos: say which argument of {c} decreases (param_wf)"

mutual
/-- A proof of the relation of the type of `e` between `sub e` and `e`. -/
partial def tr (e : Expr) : M Expr := do
  let e := e.headBeta
  if let .mdata _ b := e then return ← tr b
  let T ← inferType e
  if ← isProp T then return mkConst ``True.intro
  let Tw ← whnf T
  if Tw.isAppOf ``Decidable then return mkConst ``True.intro
  if Tw.isForall then
    if (← forallTelescope Tw fun _ b => return b.isAppOf ``Decidable) then return mkConst ``True.intro
  if (← sub e) == e then
    if Tw.isProp then return ← mkAppM ``Iff.refl #[e]
    if !(← spanfulT T) then return ← mkEqRefl e
  match e with
  | .fvar id =>
    let some x := (← read).vars.find? (·.1 == id) | throwError "tr: variable {e}{← getPath}"
    return x.2.2
  | .lam .. => trLam e
  | .letE n t v b _ =>
    -- a local function with a type parameter is used at each place
    if ← (do let tw ← whnf t
             if tw.isForall then forallTelescope tw fun xs _ => xs.anyM fun x => do return (← whnf (← inferType x)).isSort
             else return false) then
      return ← tr (b.instantiate1 v)
    let p ← trLam (.lam n t b .default) (forceTriples := true)
    if ← isProp t then return mkApp2 p (← sub v) v
    return mkApp3 p (← sub v) v (← tr v)
  | .proj S i s =>
    let some n := (getStructureFields (← getEnv) S)[i]? | throwError "tr: projection"
    tr (← mkProjection s n)
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .fvar _ => applyTriples (← tr f) (← inferType f) args
    | .const c us => try trConst e c us args catch ex =>
        let m ← ex.toMessageData.toString
        if m.length > 4000 then throw ex else throwError "{m}\n AT {e}"
    | .proj .. =>
      let f2 ← whnfCore f
      if f2 == f then
        let .proj S i s := f | throwError "tr"
        let some n := (getStructureFields (← getEnv) S)[i]? | throwError "tr: projection"
        tr (mkAppN (← mkProjection s n) args)
      else tr (mkAppN f2 args)
    | .letE .. | .lam .. => tr ((← whnfCore f).beta args)
    | .mdata _ b => tr (mkAppN b args)
    | _ => throwError "tr: {e}{← getPath}"

/-- A function: `fun x' x h => ...`, or, for a type without positions, an equality. -/
partial def trLam (e : Expr) (forceTriples := false) : M Expr := do
  let .lam n A b bi := e | throwError "trLam"
  let T ← inferType e
  if !forceTriples && !(← spanfulT T) then
    return ← withLocalDecl n bi A fun x => do
      let rx ← mkEqRefl x
      let p ← withReader (fun r => { r with vars := (x.fvarId!, x, rx) :: r.vars }) do
        let b := b.instantiate1 x
        let p ← tr b
        if (← whnf (← inferType b)).isProp then mkAppM ``propext #[p] else return p
      mkFunExt (← mkLambdaFVars #[x] p)
  withLocalDecl n bi A fun x => withTriples #[x] fun ts => do
    mkLambdaFVars ts (← tr (b.instantiate1 x))

/-- Applies a proof about a function to arguments. -/
partial def applyTriples (p fT : Expr) (args : Array Expr) : M Expr := do
  let mut p := p
  let mut fT := fT
  for a in args do
    let Tw ← whnf fT
    let .forallE _ A B _ := Tw | throwError "applyTriples: {fT}"
    if !(← spanfulT Tw) then
      let pa ← tr a
      p ← (if a == (← sub a) then mkCongrFun p a else mkCongr p pa)
    else if ← isProp A then p := mkApp2 p (← sub a) a
    else p := mkApp3 p (← sub a) a (← tr a)
    fT := B.instantiate1 a
  -- a function without positions into Prop
  let Tw ← whnf fT
  if Tw.isProp && (← inferType p).isAppOf ``Eq then return ← mkAppM ``Iff.of_eq #[p]
  return p

/-- By congruence, for arguments without positions. -/
partial def trCongr (e : Expr) (args : Array Expr) : M Expr := do
  let f := e.getAppFn
  let mut cur := args
  let mut p : Option Expr := none   -- `f (left ... ) (right ...) = e`, built from the end
  for i in [0:args.size] do
    let a := args[i]!
    let a' ← sub a
    if a' == a then continue
    let pa ← tr a
    let pa ← toEq (← inferType pa) pa
    let A ← inferType a
    let m ← withLocalDeclD `z A fun z => mkLambdaFVars #[z] (mkAppN f (cur.set! i z))
    let q ← mkCongrArg m pa
    cur := cur.set! i a'
    p := some (← match p with
      | none => pure q
      | some p0 => mkEqTrans q p0)
  let r ← match p with
    | none => mkEqRefl e
    | some p0 => pure p0
  if (← whnf (← inferType e)).isProp then mkAppM ``Iff.of_eq #[r] else return r

/-- The proof of an application by the theorem `lem` of its head. -/
partial def applyLemma (lem : Expr) (e : Expr) (args : Array Expr) (raw := false) : M Expr := do
  let mut p := lem
  let mut ty ← inferType p
  if let .forallE _ D B _ := ty then
    if D.isConstOf ``Mv then
      p := .app p (← read).sigma
      ty := B.instantiate1 (← read).sigma
  for h : j in [0:args.size] do
    let a := args[j]
    let A ← inferType a
    let Aw ← whnf A
    let a' ← sub a
    ty ← whnfForall ty
    if !ty.isForall then
      return ← applyTriples (← instantiateMVars p) (← inferType (mkAppN e.getAppFn (args.extract 0 j))) (args.extract j args.size)
    let .forallE _ D B _ := ty | throwError "applyLemma: {ty}"
    if Aw.isSort && !Aw.isProp then
      unless ← isDefEq D (← inferType a') do throwError "applyLemma: levels"
      let R ← lam2 a' a (rel a' a)
      p := mkApp3 p a' a R
      ty ← instF 7 ty #[a', a, R]
    else if ← isProp A then
      p := mkApp2 p a' a
      ty ← instF 8 ty #[a', a]
    else
      p := mkApp2 p a' a
      ty := B.instantiate1 a'
      let .forallE _ _ B _ ← whnfForall ty | throwError "applyLemma"
      ty := B.instantiate1 a
      let .forallE _ D B _ ← whnfForall ty | throwError "applyLemma"
      let pa ← match D with
        | .forallE n Q E bi =>
          if (← isProp Q) && (!Aw.isForall || e.isAppOf ``ite) && !E.hasLooseBVars then
            withLocalDecl n bi Q fun q => do mkLambdaFVars #[q] (← conv E (← tr a))
          else conv D (← tr a)
        | _ => conv D (← tr a)
      p := .app p pa
      ty := B.instantiate1 pa
  let T ← inferType e
  p ← instantiateMVars p
  if e.isAppOfArity ``instBEqOfDecidableEq 2 then
    p := .app p (← inj args[0]!)
    ty ← inferType p
  if raw || (← whnf T).isProp then return p
  if ← spanfulT T then
    return p
  toEq ty p

partial def trConst (e : Expr) (c : Name) (us : List Level) (args : Array Expr) : M Expr := do
  -- a recursive call
  if let some (_, ih, k) := (← read).recs.find? (·.1 == c) then
    -- a result that is a function (of a state) is applied after the recursive call
    let n ← forallTelescope (← getConstInfo c).type fun xs _ => return xs.size
    if n < args.size then
      let e0 := mkAppN e.getAppFn (args.extract 0 n)
      return ← applyTriples (← tr e0) (← inferType e0) (args.extract n args.size)
    let p ← applyLemma ih e args (raw := true)
    let ty ← whnfForall (← instantiateMVars (← inferType p))
    let .forallE _ D _ _ := ty | throwError "trConst: recursion {ty}"
    let _ := k
    let g ← mkFreshExprMVar D
    decreasing g.mvarId!
    let p := Expr.app p (← instantiateMVars g)
    let T ← inferType e
    if (← whnf T).isProp || (← spanfulT T) then return p
    return ← toEq (← inferType p) p
  -- the constructors of a result
  if (c == ``Except.error || c == ``Except.ok) && args.size == 3 then
    let R ← lam2 (← sub args[1]!) args[1]! (rel (← sub args[1]!) args[1]!)
    let p ← mkAppOptM (if c == ``Except.ok then `SvelteStatic.Pkg00Front16.exceptOk else `SvelteStatic.Pkg00Front16.exceptError)
      #[← sub args[1]!, args[1]!, R, args[0]!, ← sub args[2]!, args[2]!, ← tr args[2]!]
    if ← spanfulT (← inferType e) then return p
    return ← toEq (← inferType p) p
  -- a sequence of results, and a loop without a result
  if c == ``Except.bind && args.size == 5 then
    let R := fun (A : Expr) => do lam2 (← sub A) A (rel (← sub A) A)
    let Ra ← R args[1]!
    let Rb ← R args[2]!
    let H ← mkAppOptM ``E2 #[args[0]!, ← sub args[1]!, args[1]!, Ra, ← sub args[3]!, args[3]!]
    let F ← lam2 (← sub args[1]!) args[1]! fun x' x => do
      mkAppOptM ``E2 #[args[0]!, ← sub args[2]!, args[2]!, Rb, (Expr.app (← sub args[4]!) x').headBeta, (Expr.app args[4]! x).headBeta]
    let _ := F
    let pf ← withLocalDeclD `x' (← sub args[1]!) fun x' => withLocalDeclD `x args[1]! fun x => do
      let hx := mkApp2 Ra x' x
      withLocalDeclD `h hx.headBeta fun h => do
        withReader (fun r => { r with vars := (x.fvarId!, x', h) :: r.vars }) do
          let b := (Expr.app args[4]! x).headBeta
          let pb ← tr b
          let D ← mkAppOptM ``E2 #[args[0]!, ← sub args[2]!, args[2]!, Rb, ← sub b, b]
          mkLambdaFVars #[x', x, h] (← conv D pb)
    let p ← mkAppOptM `SvelteStatic.Pkg00Front16.R.E2.bind
      #[args[0]!, ← sub args[1]!, args[1]!, Ra, ← sub args[2]!, args[2]!, Rb, ← sub args[3]!, args[3]!,
        ← conv H (← tr args[3]!), ← sub args[4]!, args[4]!, pf]
    if ← spanfulT (← inferType e) then return p
    return ← toEq (← inferType p) p
  if c == ``List.forM && args.size == 5 then
   if (← whnfR args[0]!).isAppOfArity ``Except 1 then
    let A := args[2]!
    let Ra ← lam2 (← sub A) A (rel (← sub A) A)
    return ← mkAppOptM `SvelteStatic.Pkg00Front16.R.exceptForM
      #[(← whnfR args[0]!).appArg!, ← sub A, A, Ra, ← sub args[3]!, args[3]!, ← tr args[3]!, ← sub args[4]!, args[4]!, ← tr args[4]!]
  -- a loop with a state
  if c == ``List.foldrM && args.size ≥ 7 then
    if let some (S, X) ← stateT? args[0]! then
      let R := fun (A : Expr) => do lam2 (← sub A) A (rel (← sub A) A)
      let p ← mkAppOptM `SvelteStatic.Pkg00Front16.R.stateFoldrM
        #[X, ← sub S, S, ← sub args[3]!, args[3]!, ← sub args[2]!, args[2]!, ← R S, ← R args[3]!, ← R args[2]!,
          ← sub args[4]!, args[4]!, ← tr args[4]!, ← sub args[5]!, args[5]!, ← tr args[5]!,
          ← sub args[6]!, args[6]!, ← tr args[6]!]
      return ← applyTriples p (← inferType (mkAppN e.getAppFn (args.extract 0 7))) (args.extract 7 args.size)
  if c == ``List.filterMapM && args.size ≥ 6 then
    if let some (S, X) ← stateT? args[0]! then
      let R := fun (A : Expr) => do lam2 (← sub A) A (rel (← sub A) A)
      let p ← mkAppOptM `SvelteStatic.Pkg00Front16.R.stateFilterMapM
        #[X, ← sub S, S, ← sub args[2]!, args[2]!, ← sub args[3]!, args[3]!, ← R S, ← R args[2]!, ← R args[3]!,
          ← sub args[4]!, args[4]!, ← tr args[4]!, ← sub args[5]!, args[5]!, ← tr args[5]!]
      return ← applyTriples p (← inferType (mkAppN e.getAppFn (args.extract 0 6))) (args.extract 6 args.size)
  if c == ``ForIn.forIn && args.size ≥ 8 && args[1]!.isAppOfArity ``List 1 then
    if let some (S, X) ← stateT? args[0]! then
      let R := fun (A : Expr) => do lam2 (← sub A) A (rel (← sub A) A)
      if ← spanfulT args[4]! then throwError "tr: a loop whose values have positions{← getPath}"
      let p ← mkAppOptM `SvelteStatic.Pkg00Front16.R.stateForIn
        #[X, ← sub S, S, ← sub args[2]!, args[2]!, args[4]!, ← R S, ← R args[2]!,
          ← sub args[7]!, args[7]!, ← tr args[7]!, ← sub args[6]!, args[6]!, ← tr args[6]!,
          ← sub args[5]!, args[5]!, ← tr args[5]!]
      return ← applyTriples p (← inferType (mkAppN e.getAppFn (args.extract 0 8))) (args.extract 8 args.size)
  if unfolded.contains c then
    if let some e2 ← withDefault (unfoldDefinition? e) then return ← tr e2
  -- the comparison of two positions, and the span without a position
  if (c == ``LE.le || c == ``LT.lt) && args.size == 4 then
    if let (.const f _, .const g _) := (args[2]!.getAppFn, args[3]!.getAppFn) then
      if f.getPrefix == spanName && g.getPrefix == spanName then
        let n := `SvelteStatic.Pkg00Front16.Cmp ++ c.getPrefix ++ .mkSimple f.getString! ++ .mkSimple g.getString!
        unless ← hasConst n do throwError "trConst: no theorem {n}{← getPath}"
        let x := args[2]!.appArg!
        let y := args[3]!.appArg!
        return mkAppN (mkConst n) #[(← read).sigma, ← sub x, x, ← tr x, ← sub y, y, ← tr y]
  if c == `SvelteCore.Span.mk && args.all (·.nat? == some 0) then
    return .app (mkConst `SvelteStatic.Pkg00Front16.Cmp.zero) (← read).sigma
  if let some sh ← shapeOf c then
    if sh.uPos.isSome then return ← trMatch e c us args sh
  -- eta for partial applications
  if args.size < (← forallTelescope (← getConstInfo c).type fun xs _ => return xs.size) then
    let T ← whnf (← inferType e)
    if let .forallE n A _ bi := T then
      return ← trLam (.lam n A (.app (e.liftLooseBVars 0 1) (.bvar 0)) bi)
  let n := rN c
  if ← hasConst n then return ← applyL n e args
  -- equality
  if c == ``Eq || c == ``Ne then
    return ← trEq e c args
  -- by congruence when no argument has positions
  if !(← args.anyM fun a => do
      let A ← inferType a
      if ← isProp A then return false
      if (← whnf A).isSort && !(← whnf A).isProp then return ← spanfulT a
      return (← sub a) != a && ((← spanfulT A) || (← whnf A).isAppOf ``Decidable) || (← spanfulT A)) then
    if !(← spanfulT (← inferType e)) then return ← trCongr e args
  -- a projection of a class
  if let some i ← getProjectionFnInfo? c then
    if i.fromClass then
      if let some e2 ← unfoldProjInst? e then return ← tr e2
      if let some e2 ← withDefault (unfoldDefinition? e) then
        let e2 ← whnfCore e2
        if e2.getAppFn != e.getAppFn then return ← tr e2
      throwError "tr: class projection {e}{← getPath}"
  if ← ensure c then return ← try applyL n e args catch ex => throwError "{ex.toMessageData}\n at {e}"
  if isLocalC c then throwError "tr: no theorem for {c}{← getPath}"
  -- instances of the core library
  if ← isInstance c then
    if let some e2 ← withDefault (unfoldDefinition? e) then return ← tr e2
  throwError "tr: no theorem for {c}: {e}{← getPath}"
where applyL (n : Name) (e : Expr) (args : Array Expr) : M Expr := do
  let lem ← mkConstWithFreshMVarLevels n
  applyLemma lem e args

/-- An equation between values with positions: the move is injective. -/
partial def trEq (e : Expr) (c : Name) (args : Array Expr) : M Expr := do
  let A := args[0]!
  let pa ← tr args[1]!
  let pb ← tr args[2]!
  if !(← spanfulT A) then return ← trCongr e args
  -- the comparison with the empty list
  if args[2]!.isAppOf ``List.nil then
    let r ← mkAppM `SvelteStatic.Pkg00Front16.L2.nilIff #[pa]
    if c == ``Eq then return r
    return ← mkAppM ``not_congr #[r]
  let i ← inj A
  let r := mkAppN i #[← sub args[1]!, args[1]!, pa, ← sub args[2]!, args[2]!, pb]
  if c == ``Eq then return r
  mkAppM ``not_congr #[r]

/-- `∀ x' x, rel x' x → ∀ y' y, rel y' y → (x' = y' ↔ x = y)`. -/
partial def inj (A : Expr) : M Expr := do
  let A ← whnf A
  let s := (← read).sigma
  if !(← spanfulT A) then return ← mkAppOptM (`SvelteStatic.Pkg00Front16.eqInj) #[A]
  match A.getAppFnArgs with
  | (``Prod, #[B, C]) => mkAppM (`SvelteStatic.Pkg00Front16.P2.inj) #[← inj B, ← inj C]
  | (``Option, #[B]) => mkAppM (`SvelteStatic.Pkg00Front16.O2.inj) #[← inj B]
  | (n, _) =>
    let l := `SvelteStatic.Pkg00Front16.I ++ n
    if ← hasConst l then return .app (mkConst l) s
    throwError "inj: no theorem {l}{← getPath}"

partial def decreasing (g : MVarId) : M Unit := g.withContext do
  -- the equations of the patterns, as equations of sizes
  let mut g := g
  let mut ctors : NameSet := {}
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let P ← instantiateMVars d.type
    if let some (A, _, b) := P.eq? then
      let ok ← try let _ ← mkAppOptM ``SizeOf.sizeOf #[A, none, b]; pure true catch _ => pure false
      if ok && (b.getAppFn.isConst || b.isFVar) then
        hyps := hyps.push (← mkCongrArg (← withLocalDeclD `x A fun x => do mkLambdaFVars #[x] (← mkAppM ``SizeOf.sizeOf #[x])) d.toExpr)
      for k in b.getUsedConstants do
        if (← getEnv).contains (k ++ `sizeOf_spec) then ctors := ctors.insert (k ++ `sizeOf_spec)
  let t ← g.getType
  for k in t.getUsedConstants do
    if (← getEnv).contains (k ++ `sizeOf_spec) then ctors := ctors.insert (k ++ `sizeOf_spec)
  for h in hyps do
    let ty ← inferType h
    let ty := match ty.eq? with
      | some (N, a, b) => mkApp3 (mkConst ``Eq [1]) N a.headBeta b.headBeta
      | none => ty
    let (_, g2) ← (← g.assert `hsz ty h).intro1P
    g := g2
  let lems ← ctors.toList.mapM fun n => `(Parser.Tactic.simpLemma| $(mkIdent n):term)
  let lems := lems.toArray
  let gs ← runTac g `(tactic| ((try simp only [$lems,*, sizeOf_nat] at *); (try simp only [Nat.succ_eq_add_one] at *); first | omega | (simp_all; omega)))
  unless gs.isEmpty do throwError "decreasing"

partial def trMatch (e : Expr) (c : Name) (us : List Level) (args : Array Expr) (sh : MShape) : M Expr := do
  let need := sh.params + 1 + sh.discrs + sh.alts
  if args.size < need then
    let e2 ← etaExpand e
    return ← tr e2
  if !(← hasConst (rN c)) then
    withReader (fun r => { r with path := c :: r.path }) (genMatcher c sh)
  let _ := us
  let mot := args[sh.params]!
  let discrs := args.extract (sh.params + 1) (sh.params + 1 + sh.discrs)
  let M := mot.beta discrs
  let dep ← lambdaTelescope mot fun ys b => return ys.any fun y => b.containsFVar y.fvarId!
  if dep then throwError "trMatch: dependent motive in {c}{← getPath}\n{mot}"
  let Ml ← sub M
  let lem ← mkConstWithFreshMVarLevels (rN c)
  let s := (← read).sigma
  let mut p := Expr.app lem s
  -- parameters
  let addTriples := fun (p0 : Expr) (a : Expr) => do
    let p := p0
    let A ← inferType a
    let Aw ← whnf A
    let a' ← sub a
    if Aw.isSort && !Aw.isProp then
      let ty ← whnfForall (← inferType p)
      let .forallE _ D _ _ := ty | throwError "trMatch"
      unless ← isDefEq D (← inferType a') do throwError "trMatch: levels"
      return mkApp3 p a' a (← lam2 a' a (rel a' a))
    if ← isProp A then return mkApp2 p a' a
    let p := mkApp2 p0 a' a
    let .forallE _ D _ _ ← whnfForall (← inferType p) | throwError "trMatch"
    return .app p (← conv D (← tr a))
  for a in args.extract 0 sh.params do p ← addTriples p a
  let ty ← whnfForall (← inferType p)
  let .forallE _ D _ _ := ty | throwError "trMatch"
  unless ← isDefEq D (← inferType Ml) do throwError "trMatch: level of the result"
  p := mkApp3 p Ml M (← lam2 Ml M (rel Ml M))
  p ← instantiateMVars p
  for a in discrs do p ← addTriples p a
  -- the number of fields of each alternative
  let nfs ← forallBoundedTelescope (← getConstInfo c).type (some (sh.params + 1 + sh.discrs)) fun _ T =>
    forallBoundedTelescope T (some sh.alts) fun as _ => as.mapM fun a => do
      forallTelescope (← inferType a) fun ys _ => return ys.size
  for a in args.extract (sh.params + 1 + sh.discrs) need, nf in nfs do
    let a' ← sub a
    p := mkApp2 p a' a
    let .forallE _ H _ _ ← whnfForall (← inferType p) | throwError "trMatch: alternative"
    -- H : ∀ triples, equations → RM (a' ..) (a ..)
    p := .app p (← trAlt H a nf sh.discrs)
  applyTriples p M (args.extract need args.size)

/-- An alternative with `nf` fields, for `nd` equations of the patterns. -/
partial def trAlt (H a : Expr) (nf nd : Nat) : M Expr := do
  let props ← forallBoundedTelescope (← inferType a) (some nf) fun xs _ => xs.mapM fun x => do isProp (← inferType x)
  let total := props.foldl (fun n b => n + if b then 2 else 3) nd
  forallBoundedTelescope H (some total) fun ys _ => do
    let mut i := 0
    let mut env ← read
    let mut xs := #[]
    for b in props do
      let h := if b then mkConst ``True.intro else ys[i + 2]!
      env := { env with vars := (ys[i + 1]!.fvarId!, ys[i]!, h) :: env.vars }
      xs := xs.push ys[i + 1]!
      i := i + if b then 2 else 3
    let pf ← withReader (fun _ => env) (tr (a.beta xs))
    mkLambdaFVars ys pf

/-- Proves the theorem of `c`, if `c` is a definition, constructor or projection that it can treat. -/
partial def ensure (c : Name) : M Bool := do
  if ← hasConst (rN c) then return true
  if !isLocalC c then return false
  withReader (fun r => { r with path := c :: r.path }) do
  let ci ← getConstInfo c
  try withLCtx {} #[] (ensureGo c ci)
  catch ex => throwError "{ex.toMessageData}\n  for {c}"

partial def ensureGo (c : Name) (ci : ConstantInfo) : M Bool := do
  match ci with
  | .ctorInfo i => genCtor i; return true
  | .defnInfo d =>
    if let some i ← getProjectionFnInfo? c then
      if !i.fromClass then genProj c i; return true
    if let some ns ← recInfo? c then genRec ns; return true
    genDef d; return true
  | _ => return false

partial def genDef (d : DefinitionVal) : M Unit := do
  let c := d.name
  let ls := d.levelParams.map mkLevelParam
  let (ty, v) ← withSigma fun s => forallTelescope d.type fun xs B => withTriples xs fun ts => do
    let e := mkAppN (mkConst c ls) xs
    let body := d.value.beta xs
    let p ← tr body
    let ty ← mkForallFVars (#[s] ++ ts) (← rel (← sub B) B (← sub e) e)
    return (ty, ← mkLambdaFVars (#[s] ++ ts) p)
  addThm (rN c) d.levelParams ty v

partial def genCtor (i : ConstructorVal) : M Unit := do
  ensureType i.induct
  if ← hasConst (sN i.induct) then return ← genCtorS i
  let (ty, v) ← withSigma fun s => forallTelescope i.type fun xs B => withTriples xs fun ts => do
    let e := mkAppN (mkConst i.name) xs
    let ty ← rel B B (← sub e) e
    let mut q : Option Expr := none
    let mut cur ← xs.mapM sub
    for h : k in [0:xs.size] do
      let x := xs[k]
      let some v := (← read).vars.find? (·.1 == x.fvarId!) | throwError "genCtor"
      let T ← inferType x
      let eqn ← relAct T v.2.1 x v.2.2
      let z ← act T x
      let m ← withLocalDeclD `z T fun y => mkLambdaFVars #[y] (mkAppN (mkConst i.name) (cur.set! k y))
      let r ← mkCongrArg m eqn
      cur := cur.set! k z
      q := some (← match q with
        | none => pure r
        | some q0 => mkEqTrans q0 r)
    let some (_, _, rhs) := ty.eq? | throwError "genCtor"
    let g ← mkFreshExprMVar (← mkEq (mkAppN (mkConst i.name) cur) rhs)
    unless ← (try g.mvarId!.refl; pure true catch _ => pure false) do
      let gs ← runTac g.mvarId! `(tactic| first | rfl | (simp only [act_simp]; done) | (simp only [act_simp]; rfl))
      unless gs.isEmpty do throwError "genCtor"
    let p ← match q with
      | none => instantiateMVars g
      | some q0 => mkEqTrans q0 (← instantiateMVars g)
    return (← mkForallFVars (#[s] ++ ts) ty, ← mkLambdaFVars (#[s] ++ ts) p)
  addThm (rN i.name) [] ty v

partial def genCtorS (i : ConstructorVal) : M Unit := do
  let (ty, v) ← withSigma fun s => forallTelescope i.type fun xs B => withTriples xs fun ts => do
    let e := mkAppN (mkConst i.name) xs
    let ty ← rel B B (← sub e) e
    let mut r := mkConst ``True.intro
    for x in xs.reverse do
      let some v := (← read).vars.find? (·.1 == x.fvarId!) | throwError "genCtorS"
      r ← mkAppM ``And.intro #[v.2.2, r]
    return (← mkForallFVars (#[s] ++ ts) ty, ← mkLambdaFVars (#[s] ++ ts) r)
  addThm (rN i.name) [] ty v

partial def genProj (c : Name) (i : ProjectionFunctionInfo) : M Unit := do
  let ci ← getConstInfo c
  let S := i.ctorName.getPrefix
  ensureType S
  let (ty, v) ← withSigma fun s => forallTelescope ci.type fun xs B => do
    -- a field with functions: only the structure is a variable
    let x := xs[0]!
    let xs1 := #[x]
    let B ← if xs.size > 1 then instF 9 ci.type #[x] else pure B
    withTriples xs1 fun ts => do
      let e := mkApp (mkConst c) x
      let e' ← sub e
      let ty ← rel (← sub B) B e' e
      let h := ts[2]!
      let p ← if ← hasConst (sN S) then do
          let mut p := h
          for _ in [0:i.i] do p := .proj ``And 1 p
          pure (Expr.proj ``And 0 p)
        else do
          let x' := ts[0]!
          -- replace the left version by the action
          let ax ← act (mkConst S) x
          let m ← withLocalDeclD `z (mkConst S) fun z => do mkLambdaFVars #[z] (← rel B B (.app (mkConst c) z) e)
          let g ← mkFreshExprMVar (m.beta #[ax])
          let ok ← try
              let r ← actRel B e
              if ← isDefEq (← inferType r) (← g.mvarId!.getType) then g.mvarId!.assign r; pure true else pure false
            catch _ => pure false
          if !ok then
            let ss ← g.mvarId!.cases x.fvarId!
            for s in ss do closeField s.mvarId
          let _ := x'
          mkEqNDRec m (← instantiateMVars g) (← mkEqSymm h)
      return (← mkForallFVars (#[s] ++ ts) ty, ← mkLambdaFVars (#[s] ++ ts) p)
  addThm (rN c) [] ty v

/-- Recursive definitions: by induction on the size of the argument that decreases. -/
partial def genRec (ns : Array Name) : M Unit := do
  let main := rN (ns[0]!) ++ `rec
  let pos ← ns.mapM fun c => do recPos c
  let measure := fun (x : Expr) => do
    if (← whnf (← inferType x)).isConstOf `SvelteCore.Js then
      mkAppM ``String.length #[mkApp (mkConst `SvelteCore.Js.text) x]
    else mkAppM ``SizeOf.sizeOf #[x]
  -- the statement for one function, with the bound n
  let stmt := fun (c : Name) (k : Nat) (n : Expr) => do
    let ci ← getConstInfo c
    forallTelescope ci.type fun xs B => withTriples xs fun ts => do
      let e := mkAppN (mkConst c) xs
      let sz ← measure xs[k]!
      withLocalDeclD `hn (← mkAppM ``LT.lt #[sz, n]) fun hn => do
        mkForallFVars (ts ++ #[hn]) (← rel (← sub B) B (← sub e) e)
  let nat := mkConst ``Nat
  let (ty, v) ← withSigma fun s => do
    let P := fun (n : Expr) => do
      let mut r := mkConst ``True
      for (c, k) in (ns.zip pos).reverse do r := mkAnd (← stmt c k n) r
      return r
    let motive ← withLocalDeclD `n nat fun n => do mkLambdaFVars #[n] (← P n)
    let base ← do
      let mut r := mkConst ``True.intro
      for (c, k) in (ns.zip pos).reverse do
        let st ← stmt c k (mkConst ``Nat.zero)
        let size ← forallTelescope (← getConstInfo c).type fun xs _ => withTriples xs fun ts => return ts.size
        let p ← forallBoundedTelescope st (some (size + 1)) fun ys B => do
          mkLambdaFVars ys (← mkAppOptM ``absurd #[none, B, ys.back!, ← mkAppM ``Nat.not_lt_zero #[← measure ys[3 * k + 1]!]])
        r ← mkAppM ``And.intro #[p, r]
      pure r
    let step ← withLocalDeclD `n nat fun n => do
      withLocalDeclD `ih (← P n) fun ih => do
        let mut recs := []
        let mut q := ih
        for (c, k) in ns.zip pos do
          recs := (c, Expr.proj ``And 0 q, k) :: recs
          q := .proj ``And 1 q
        let mut r := mkConst ``True.intro
        for (c, k) in (ns.zip pos).reverse do
          let ci ← getConstInfo c
          let some eqn ← getUnfoldEqnFor? c (nonRec := true) | throwError "genRec: no equation for {c}"
          let p ← forallTelescope ci.type fun xs B => withTriples xs fun ts => do
            let sz ← measure xs[k]!
            withLocalDeclD `hn (← mkAppM ``LT.lt #[sz, ← mkAppM ``Nat.succ #[n]]) fun hn => do
              let e := mkAppN (mkConst c) xs
              let e' ← sub e
              let q := mkAppN (mkConst eqn) xs
              let some (_, _, body) := (← inferType q).eq? | throwError "genRec: {← inferType q}"
              let q' := mkAppN (mkConst eqn) (← xs.mapM sub)
              let body' ← sub body
              let pf ← withReader (fun r => { r with recs := recs ++ r.recs }) (tr body)
              let B' ← sub B
              let m1 ← withLocalDeclD `z B' fun z => do mkLambdaFVars #[z] (← rel B' B z body)
              let pf ← mkEqNDRec m1 pf (← mkEqSymm q')
              let m2 ← withLocalDeclD `z B fun z => do mkLambdaFVars #[z] (← rel B' B e' z)
              let pf ← mkEqNDRec m2 pf (← mkEqSymm q)
              let _ := body'
              mkLambdaFVars (ts ++ #[hn]) pf
          r ← mkAppM ``And.intro #[p, r]
        mkLambdaFVars #[n, ih] r
    withLocalDeclD `n nat fun n => do
      let v := mkApp4 (mkConst ``Nat.rec [0]) motive base step n
      return (← mkForallFVars #[s, n] (← P n), ← mkLambdaFVars #[s, n] v)
  addThm main [] ty v
  for h : j in [0:ns.size] do
    let c := ns[j]
    let k := pos[j]!
    let ci ← getConstInfo c
    let (ty, v) ← withSigma fun s => forallTelescope ci.type fun xs B => withTriples xs fun ts => do
      let e := mkAppN (mkConst c) xs
      let sz ← measure xs[k]!
      let mut q := mkApp2 (mkConst main) s (← mkAppM ``Nat.succ #[sz])
      for _ in [0:j] do q := .proj ``And 1 q
      q := .proj ``And 0 q
      let v := mkApp (mkAppN q ts) (← mkAppM ``Nat.lt_succ_self #[sz])
      return (← mkForallFVars (#[s] ++ ts) (← rel (← sub B) B (← sub e) e), ← mkLambdaFVars (#[s] ++ ts) v)
    addThm (rN c) [] ty v
end

/-! ## Commands -/

def runM {α : Type} (k : M α) : MetaM α := do
  (k.run { sigma := default }).run' {}

/-- `param c d ...` proves the theorems `R.c`, `R.d`, ... and those of the constants they use. -/
elab "param " cs:ident+ : command => do
  for c in cs do
    let n ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    Command.runTermElabM fun _ => do
      let ok ← runM (ensure n)
      unless ok do throwError "param: cannot treat {n}"

def hasConstC (n : Name) : MetaM Bool := return (← getEnv).contains n

/-- The local definitions that a constant uses, those that it uses first. -/
partial def closure (n : Name) (st : NameSet × Array Name) : MetaM (NameSet × Array Name) := do
  if st.1.contains n then return st
  let mut st := (st.1.insert n, st.2)
  let some ci := (← getEnv).find? n | return st
  if !isLocalC n || (← hasConstC (rN n)) then return st
  let us := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | _ => #[]
  for u in us do st ← closure u st
  if ci matches .defnInfo _ then
    if n.isInternalDetail || n.getString! == "ctorElim" || n.getString! == "elim" || (`brecOn).isSuffixOf n.getPrefix || n.getString! == "go" && (n.getPrefix.getString!.startsWith "brecOn") || (← isMatcher n) || isCasesOnRecursor (← getEnv) n || isBRecOnRecursor (← getEnv) n then return st
    return (st.1, st.2.push n)
  return st

/-- `param_all c`: `param` for every definition that `c` uses, and a list of those that it cannot
    treat, for work on this program. -/
elab "param_all " cs:ident+ : command => do
  for c in cs do
    let n ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    Command.runTermElabM fun _ => do
      let (_, ds) ← closure n ({}, #[])
      let mut bad : NameSet := {}
      let mut good : Nat := 0
      let mut msgs : Array MessageData := #[]
      let mut dep : Nat := 0
      for d in ds do
        let us := (← getConstInfo d).value!.getUsedConstants
        if us.any (bad.contains ·) then
          bad := bad.insert d; dep := dep + 1
          continue
        let T ← inferType (mkConst d ((← getConstInfo d).levelParams.map fun _ => 0))
        let sp ← runM (forallTelescope T fun xs b => do
          if b.isSort then return false
          xs.anyM (fun x => do spanfulT (← inferType x)) <||> spanfulT b)
        if !sp then continue
        try
          let _ ← runM (do try ensure d catch ex => throwError "{ex.toMessageData}")
          good := good + 1
        catch ex =>
          bad := bad.insert d
          msgs := msgs.push m!"{d}: {ex.toMessageData}"
      logInfo m!"{n}: {good} proved, {msgs.size} failed, {dep} not tried"
      for m in msgs do logInfo m

/-- `param_wf c k`: the argument `k` (from 0) of the recursive function `c` decreases. -/
elab "param_wf " c:ident k:num : command => do
  let n ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  wfArg.modify (·.insert n k.getNat)

/-- `param_type T ...` defines the action of types. -/
elab "param_type " cs:ident+ : command => do
  for c in cs do
    let n ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    Command.runTermElabM fun _ => runM (ensureType n)

/-- `param_stmt% c`: the statement of `R.c`. -/
elab "param_stmt% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  runM (stmtOf n)

end SvelteStatic.Pkg00Front16.Tool
