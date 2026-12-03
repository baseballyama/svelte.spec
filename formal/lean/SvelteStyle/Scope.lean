/-
  Annex D.8 (SvelteStyle): effective selectors (sec-effective-selector): ScopeSelectorList and
  ScopeComplexSelector.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Analysis

namespace SvelteStyle

/-- The scope requirement: the class selector `.S`, or `:where(.S)` once the specificity is bumped
    (step 2.c.i of sec-scopecomplexselector). -/
def scopeMod (bumped : Bool) : Simple :=
  if bumped then .pc "where" (some [⟨0, [⟨0, none, [.scope]⟩]⟩]) else .scope

/-- The simple selector is the pseudo-class `:root` or `:host`
    (step 2.c.iii of sec-scopecomplexselector). -/
def Simple.isRootOrHost : Simple → Bool
  | .pc "root" _ | .pc "host" _ => true
  | _ => false

/-- The first simple selector of a compound selector is `:root` or `:host`
    (step 2.c.iii of sec-scopecomplexselector). -/
def firstRootHost (sels : List Simple) : Bool := (sels.head?.map Simple.isRootOrHost).getD false

/-- Adds the scope requirement `m` to a compound selector (step 2.c.iii of
    sec-scopecomplexselector): after its last simple selector that is not a pseudo-class or
    pseudo-element selector (replacing it if it is `*` without a namespace); for a compound of
    pseudo-classes and pseudo-elements, in front of them unless the first is `:root` or `:host`. -/
def addScope (m : Simple) (sels : List Simple) : List Simple :=
  match (sels.zipIdx.filter fun (s, _) => !s.isPseudo).getLast? with
  | some (s, i) =>
    match s with
    | .type "*" none => sels.take i ++ m :: sels.drop (i + 1)
    | _ => sels.take (i + 1) ++ m :: sels.drop (i + 1)
  | none => if firstRootHost sels then sels else m :: sels

/-- Whether the relative selector receives the scope requirement (step 2.c of
    sec-scopecomplexselector): it is not global (step 2.a), it is marked as scoped, it does not
    consist of a single `:is(...)` or `:where(...)`, and it contains no nesting selector. -/
def Rel.getsScope (sc : List Nat) (r : Rel) : Bool :=
  !r.isGlobal && sc.contains r.id &&
    !(match r.sels with
      | [.pc "is" (some _)] | [.pc "where" (some _)] => true
      | _ => false) &&
    !r.sels.any (fun s => match s with | .nest => true | _ => false)

/-- The specificity state after step 2 of ScopeComplexSelector over `rels`
    (sec-scopeselectorlist). -/
def bumpedAfter (sc : List Nat) (bumped : Bool) (rels : List Rel) : Bool :=
  bumped || rels.any (Rel.getsScope sc)

/-- Step 2.b of sec-scopecomplexselector: the simple selectors of a relative selector without its
    `:global(...)` wrappers (the argument of `:global(x)` replaces it; a `:global(...)` with
    several complex selectors or a complex argument is kept as `:is(...)`, which matches the same
    elements) and without its bare `:global` selectors. -/
def unwrapGlobals (sels : List Simple) : List Simple :=
  sels.flatMap fun s => match s with
    | .pc "global" none => []
    | .pc "global" (some [⟨_, [⟨_, none, inner⟩]⟩]) => inner
    | .pc "global" (some a) => [.pc "is" (some a)]
    | s => [s]

/-- Step 2.a of sec-scopecomplexselector for a relative selector `r` that satisfies
    IsGlobalRelativeSelector, with the relative selectors produced so far `acc` (in reverse
    order): the new `acc`. -/
def scopeGlobalRel (hasParent : Bool) (r : Rel) (acc : List Rel) : List Rel :=
  match r.sels with
  | .pc "global" (some [⟨_, inner⟩]) :: others =>
    match inner.reverse with
    | [] => acc
    | last :: initRev =>
      let rels := (initRev.reverse ++ [{ last with sels := last.sels ++ others }])
      let rels := match rels with
        | first :: rest => { first with comb := r.comb } :: rest
        | [] => []
      rels.reverse ++ acc
  | .pc "global" (some a) :: others => { r with sels := .pc "is" (some a) :: others } :: acc
  | .pc "global" none :: others =>
    if r.comb == some .desc then
      match acc with
      | prev :: accRest => { prev with sels := prev.sels ++ others } :: accRest
      | [] => if others.isEmpty then acc else { r with sels := others } :: acc
    else if r.comb.isNone && hasParent then { r with sels := .nest :: others } :: acc
    else if others.isEmpty then acc
    else { r with sels := others } :: acc
  | _ => r :: acc

mutual

/-- Step 3 of sec-scopecomplexselector for one simple selector: the arguments of `:is`, `:where`,
    `:has` and `:not` are sc with ScopeSelectorList and the state `bumped`. -/
def scopeSimple (sc : List Nat) (hasParent bumped : Bool) : Simple → Simple
  | .pc n (some a) =>
    if n == "is" || n == "where" || n == "has" || n == "not" then
      .pc n (some (scopeList sc hasParent bumped a))
    else .pc n (some a)
  | s => s

/-- ScopeSelectorList(list, state) (sec-scopeselectorlist). -/
def scopeList (sc : List Nat) (hasParent bumped : Bool) : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs =>
    ⟨i, (scopeRels sc hasParent bumped (bumpedAfter sc bumped rels) rels []).reverse⟩ ::
      scopeList sc hasParent bumped cs

/-- Step 2 of ScopeComplexSelector (sec-scopecomplexselector) over the relative selectors `rs`,
    with the specificity state `bumped`, the state `argState` for step 3, and the relative
    selectors produced so far `acc` (in reverse order). -/
def scopeRels (sc : List Nat) (hasParent bumped argState : Bool) :
    List Rel → List Rel → List Rel
  | [], acc => acc
  | ⟨i, comb, sels⟩ :: rs, acc =>
    if selsGlobal sels then
      scopeRels sc hasParent bumped argState rs (scopeGlobalRel hasParent ⟨i, comb, sels⟩ acc)
    else
      let sels' := scopeSimples sc hasParent argState sels
      let sels' := unwrapGlobals sels'
      if Rel.getsScope sc ⟨i, comb, sels⟩ then
        scopeRels sc hasParent true argState rs (⟨i, comb, addScope (scopeMod bumped) sels'⟩ :: acc)
      else scopeRels sc hasParent bumped argState rs (⟨i, comb, sels'⟩ :: acc)

/-- `scopeSimple` on each simple selector (step 3 of sec-scopecomplexselector). -/
def scopeSimples (sc : List Nat) (hasParent bumped : Bool) : List Simple → List Simple
  | [] => []
  | s :: ss => scopeSimple sc hasParent bumped s :: scopeSimples sc hasParent bumped ss

end

/-- The effective complex selector of a complex selector of a rule (sec-scopecomplexselector):
    `sc` are the relative selectors marked as scoped, `hasParent` whether the rule has a parent
    rule, `bumped` the initial state (sec-scopeselectorlist). -/
def scopeCx (sc : List Nat) (hasParent bumped : Bool) (c : Cx) : Cx :=
  (scopeList sc hasParent bumped [c]).head?.getD c

end SvelteStyle
