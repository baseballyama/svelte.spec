/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: what the effective selectors of a style sheet
  match (sec-effective-selector, sec-scoped-styles-global, sec-scoped-styles-nesting).

  `effSel` is ScopeSelectorList for a complex selector of a rule, with `:global(...)` replaced by its
  argument as the clause says, also when the argument has combinators (`p:global(.a .b)` is `p.a .b`)
  or is a list (`:global(.a, .b)` is two selectors), and with nesting resolved. (`scopeCxFix` of
  `SvelteStyle/FullFix.lean` writes both as `:is(...)`, which matches other elements in a nested rule,
  in `:has(...)` and inside a compound selector.) `elems` says which elements the selector denotes,
  by recursion on the selector as written, and `eff_matches` proves that these are the elements that
  the effective selector matches, for every selector, marks, parent rule and document.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Ignore

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08

/-! ## `:global` in a compound selector -/

/-- What a simple selector is for the removal of `:global` (sec-scopecomplexselector): a bare `:global`;
    a `:global(...)` whose argument is one complex selector, with the relative selectors of it; or any
    other simple selector. -/
inductive View where
  | bare
  | arg (first : Rel) (rest : List Rel)
  | other

/-- The `View` of a simple selector (sec-scopecomplexselector). -/
def viewOf : Simple → View
  | .pc n a =>
    if n == "global" then
      match a with
      | none => .bare
      | some [⟨_, f :: r⟩] => .arg f r
      | some _ => .other
    else .other
  | _ => .other

/-- A `:global(...)` with several arguments beside other simple selectors, which is an early error
    (css.global.selector), is kept as `:is(...)`. -/
def flat : Simple → Simple
  | .pc n (some a) => if n == "global" then .pc "is" (some a) else .pc n (some a)
  | s => s

/-- Appends simple selectors to the last compound selector; the relative selectors are in reverse order. -/
def addTo (ss : List Simple) : List Rel → List Rel
  | [] => []
  | r :: acc => { r with sels := r.sels ++ ss } :: acc

/-- Appends one simple selector to the last compound selector of `acc` (in reverse order), a
    `:global(...)` as the selectors of its argument, unchanged, and a bare `:global` as nothing
    (step 2.b of sec-scopecomplexselector, css.global.fn, css.global.fn-compound). -/
def putS (acc : List Rel) (s : Simple) : List Rel :=
  match viewOf s with
  | .bare => acc
  | .arg f r => r.reverse ++ (if f.comb.isNone then addTo f.sels acc else f :: acc)
  | .other => addTo [flat s] acc

/-- Appends a relative selector to `acc` (in reverse order) (step 2.a and 2.b of
    sec-scopecomplexselector): a bare `:global` at its start is removed, with the descendant combinator
    before it, so that the rest of its compound selector goes to the compound selector before it
    (css.global.block-inline), or is replaced by `&` at the start of a nested rule
    (css.global.block-nested). Simplification: a bare `:global` alone after `>`, `+` or `~`, which is legal only in pseudo-class
    arguments after a `:global(...)` (`p:is(:global(.a) > :global .b)`), is removed with its combinator, where the clause keeps it. -/
def putRel (hp : Bool) (acc : List Rel) (r : Rel) : List Rel :=
  match r.sels with
  | [] => ⟨r.id, r.comb, []⟩ :: acc
  | s :: ss =>
    match viewOf s with
    | .bare =>
      if r.comb == some .desc && !acc.isEmpty then ss.foldl putS acc
      else if r.comb.isNone && hp then ss.foldl putS (⟨r.id, none, [.nest]⟩ :: acc)
      else if ss.isEmpty then acc
      else ss.foldl putS (⟨r.id, r.comb, []⟩ :: acc)
    | .arg f rest => ss.foldl putS (rest.reverse ++ ⟨r.id, f.comb.or r.comb, f.sels⟩ :: acc)
    | .other => (s :: ss).foldl putS (⟨r.id, r.comb, []⟩ :: acc)

/-- The complex selector consists only of a `:global(...)`: its relative selector and the arguments
    (css.global.fn-list). -/
def loneArgs : List Rel → Option (Rel × List Cx)
  | [⟨i, comb, [.pc n (some args)]⟩] =>
    if n == "global" then some (⟨i, comb, [.pc n (some args)]⟩, args) else none
  | _ => none

/-- One argument of a lone `:global(...)`, as a relative selector (css.global.fn-list). -/
def oneArg (r : Rel) (a : Cx) : Rel := ⟨r.id, r.comb, [.pc "global" (some [a])]⟩

/-! ## The scope requirement -/

/-- `:root` or `:host` (css.global.root). -/
def isOutside : Simple → Bool
  | .pc n _ => n == "root" || n == "host"
  | _ => false

/-- The compound selector gets no scope requirement (step 2.c.iii of sec-scopecomplexselector): it contains `:root` or
    `:host`, or it is global-like (sec-isgloballikerelativeselector), which without them means that it has only
    pseudo-classes and pseudo-elements and begins with a view-transition pseudo-element. What is after a global block is
    not marked. -/
def noScope (sels : List Simple) : Bool :=
  sels.any isOutside || (sels.all Simple.isPseudo && match sels with
    | .pe n _ :: _ => viewTransitionNames.contains n
    | _ => false)

theorem noScope_outside {sels : List Simple} (h : noScope sels = false) : sels.any isOutside = false := by
  unfold noScope at h; rw [Bool.or_eq_false_iff] at h; exact h.1

/-- A compound selector with a simple selector that is no pseudo-class or pseudo-element gets it, unless it contains
    `:root` or `:host`: `b::view-transition-old(root)` is scoped. -/
theorem noScope_named {sels : List Simple} (h : sels.any isOutside = false) {s : Simple} (hs : s ∈ sels)
    (hp : s.isPseudo = false) : noScope sels = false := by
  have : sels.all Simple.isPseudo = false := by
    rw [List.all_eq_false]; exact ⟨s, hs, by simp [hp]⟩
  unfold noScope; rw [h, this]; rfl

/-- The relative selector receives the scope requirement (step 2.c of sec-scopecomplexselector): it is
    marked as scoped, is not global, is not a single `:is(...)` or `:where(...)`, contains no `&`, and
    contains no `:root` or `:host` and is not global-like (css.global.root). -/
def receives (sc : List Nat) (r : Rel) : Bool := r.getsScope sc && !noScope r.sels

/-- The pseudo-classes whose arguments are scoped (step 3 of sec-scopecomplexselector). -/
def isLogical (n : String) : Bool := n == "is" || n == "where" || n == "has" || n == "not"

mutual

/-- Step 3 of ScopeComplexSelector for one simple selector (sec-scopecomplexselector). `D` are the
    unused arguments, which are left out (step 2 of sec-effective-style-sheet), `hp` whether the rule has
    a parent rule, and `st` the state. -/
def scS (sc D : List Nat) (hp st : Bool) : Simple → Simple
  | .pc n (some a) => if isLogical n then .pc n (some (scL sc D hp st a)) else .pc n (some a)
  | s => s

/-- ScopeSelectorList for the arguments of a pseudo-class (sec-scopeselectorlist). A lone `:global(...)`
    gives one complex selector for each of its arguments (css.global.fn-list). -/
def scL (sc D : List Nat) (hp st : Bool) : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs =>
    (if D.contains i then []
     else match loneArgs rels with
      | some (r, args) => args.map fun a => ⟨i, (putRel hp [] (oneArg r a)).reverse⟩
      | none => [⟨i, (scR sc D hp st (bumpedAfter sc st rels) rels []).reverse⟩]) ++ scL sc D hp st cs

/-- Step 2 of ScopeComplexSelector (sec-scopecomplexselector) over the relative selectors, with the state
    `b` for the next `.S`, the state `st` for arguments, and the result `acc` so far, in reverse order. -/
def scR (sc D : List Nat) (hp b st : Bool) : List Rel → List Rel → List Rel
  | [], acc => acc
  | ⟨i, comb, sels⟩ :: rs, acc =>
    scR sc D hp (b || Rel.getsScope sc ⟨i, comb, sels⟩) st rs
      (putRel hp acc ⟨i, comb, if receives sc ⟨i, comb, sels⟩ then addScope (scopeMod b) (scSs sc D hp st sels)
        else scSs sc D hp st sels⟩)

/-- `scS` for a compound selector (sec-scopecomplexselector). -/
def scSs (sc D : List Nat) (hp st : Bool) : List Simple → List Simple
  | [] => []
  | s :: ss => scS sc D hp st s :: scSs sc D hp st ss

end

/-- ScopeComplexSelector (sec-scopecomplexselector) for a complex selector of a rule: one complex
    selector, or one for each argument of a lone `:global(...)`. -/
def scC (sc D : List Nat) (hp b : Bool) (c : Cx) : List Cx :=
  match loneArgs c.rels with
  | some (r, args) => args.map fun a => ⟨c.id, (putRel hp [] (oneArg r a)).reverse⟩
  | none => [⟨c.id, (scR sc D hp b (bumpedAfter sc b c.rels) c.rels []).reverse⟩]

/-- The effective selectors of a complex selector of a rule (sec-effective-style-sheet,
    sec-effective-selector), with nesting resolved: `Q` is the effective selector list of the parent rule,
    `D` the unused arguments, `sc` the relative selectors marked as scoped and `b` the state. -/
def effSel (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (c : Cx) : List Cx :=
  (scC sc D Q.isSome b c).map (desugar Q)

/-! ## The elements that a selector denotes -/

section
variable {α : Type} (o : Opq α) (Q : Option (List Cx))

/-- `&` stands for `:is(Q)` (CSS Nesting; `s` itself in a rule without a parent rule). -/
def rep : Simple → Simple :=
  match Q with
  | none => id
  | some P => Simple.replNest P

/-- The element at `p` matches the simple selector as it is written, with `&` as the parent rule:
    plain CSS, without any scope (sec-normative-references-css). -/
def V (s : Simple) (p : Pos α) : Bool := mS o p (rep Q s)

/-- The element matches every simple selector, as written. -/
def Vs (l : List Simple) (p : Pos α) : Bool := l.all fun s => V o Q s p

/-- The element matches the effective selector list of the parent rule: what `&` means. -/
def amp (p : Pos α) : Bool := V o Q .nest p

/-- The elements that match a compound selector (`T`) and are related by the combinator to an element of
    `s`, the elements that the relative selectors before it match, or of `start` if there are none (the
    element of `:has(...)`, the parent rule); with neither, any element. -/
def grow (start s : Option (Pos α → Bool)) (comb : Option Comb) (T : Pos α → Bool) : Option (Pos α → Bool) :=
  some fun p => T p && match s.or start with
    | none => true
    | some f => (combCands comb p).any f

/-- The same elements, with one more condition. -/
def andS (s : Option (Pos α → Bool)) (T : Pos α → Bool) : Option (Pos α → Bool) := s.map fun f p => f p && T p

/-- The elements that match relative selectors as they are written, after `s`: plain CSS, without any
    scope (css.global.fn). -/
def plain (start s : Option (Pos α → Bool)) (l : List Rel) : Option (Pos α → Bool) :=
  l.foldl (fun s r => grow start s r.comb (Vs o Q r.sels)) s

/-- A simple selector in a compound selector: how `:global` counts, and the elements it matches. -/
abbrev Tag (α : Type) := View × (Pos α → Bool)

/-- One simple selector of the compound selector whose elements are `s`: a bare `:global` says nothing; a
    `:global(...)` stands for the relative selectors of its argument, as written, the first of which
    continues the compound selector; any other is one more condition. -/
def plug (start s : Option (Pos α → Bool)) (t : Tag α) : Option (Pos α → Bool) :=
  match t.1 with
  | .bare => s
  | .arg f r => plain o Q start (if f.comb.isNone then andS s (Vs o Q f.sels) else grow start s f.comb (Vs o Q f.sels)) r
  | .other => andS s t.2

/-- The elements after one more relative selector. `X :global.y`: the elements of `X` that match `.y`
    (css.global.block-inline); `:global.y` at the start of a nested rule: the elements of the parent rule
    that match `.y` (css.global.block-nested). -/
def enter (hp : Bool) (start s : Option (Pos α → Bool)) (comb : Option Comb) (ts : List (Tag α)) : Option (Pos α → Bool) :=
  match ts with
  | [] => grow start s comb fun _ => true
  | t :: ts =>
    match t.1 with
    | .bare =>
      if comb == some .desc && s.isSome then ts.foldl (plug o Q start) s
      else if comb.isNone && hp then ts.foldl (plug o Q start) (grow start s none (amp o Q))
      else if ts.isEmpty then s
      else ts.foldl (plug o Q start) (grow start s comb fun _ => true)
    | .arg f rest => ts.foldl (plug o Q start) (plain o Q start (grow start s (f.comb.or comb) (Vs o Q f.sels)) rest)
    | .other => (t :: ts).foldl (plug o Q start) (grow start s comb fun _ => true)

/-- Where the scope requirement stands in a compound selector (step 2.c.iii of sec-scopecomplexselector):
    after its last simple selector that is not a pseudo-class or pseudo-element, or in front. It matters
    only beside a `:global(...)` with combinators. -/
def scopeAt (sels : List Simple) : Nat :=
  match (sels.zipIdx.filter fun (s, _) => !s.isPseudo).getLast? with
  | some (_, i) => i + 1
  | none => 0

/-- The conditions of a compound selector, with the scope requirement if it is received. -/
def withScope (g : Bool) (sels : List Simple) (ts : List (Tag α)) : List (Tag α) :=
  if g then ts.take (scopeAt sels) ++ (.other, fun p => p.info.bears) :: ts.drop (scopeAt sels) else ts

/-- The elements of the selector that the relative selectors denote; all if there are none. -/
def fin (s : Option (Pos α → Bool)) (p : Pos α) : Bool :=
  match s with
  | none => true
  | some f => f p

/-- The elements of one argument of a lone `:global(...)`: those of the argument as it is written. -/
def argElems (hp : Bool) (start : Option (Pos α → Bool)) (r : Rel) (a : Cx) (p : Pos α) : Bool :=
  fin (enter o Q hp start none r.comb [(viewOf (.pc "global" (some [a])), V o Q (.pc "global" (some [a])))]) p

variable (sc D : List Nat) (hp : Bool)

mutual

/-- The elements that a simple selector of a style sheet denotes, when the relative selectors in `sc` are
    marked as scoped and the arguments in `D` are unused: `:is`, `:where`, `:not` and `:has` by the elements
    of their arguments, any other as it is written (sec-scopecomplexselector step 3). -/
def dS : Simple → Pos α → Bool
  | .pc n (some a), p =>
    if n == "is" || n == "where" then dL a p
    else if n == "not" then !dL a p
    else if n == "has" then dH a p
    else V o Q (.pc n (some a)) p
  | s, p => V o Q s p

/-- Some complex selector of the arguments denotes the element (`:is`, `:where`, `:not`). -/
def dL : List Cx → Pos α → Bool
  | [], _ => false
  | ⟨i, rels⟩ :: cs, p =>
    (!D.contains i && match loneArgs rels with
      | some (r, args) => args.any fun a => argElems o Q hp none r a p
      | none => fin (dR none rels none) p) || dL cs p

/-- Some complex selector of the arguments, relative to the element, denotes an element (`:has`). -/
def dH : List Cx → Pos α → Bool
  | [], _ => false
  | ⟨i, rels⟩ :: cs, p =>
    (!D.contains i && p.all.any fun q => match loneArgs rels with
      | some (r, args) => args.any fun a => argElems o Q hp (some fun x => x.path == p.path) r a q
      | none => fin (dR (some fun x => x.path == p.path) rels none) q) || dH cs p

/-- The elements after some more relative selectors, each with the scope requirement if it `receives` it. -/
def dR (start : Option (Pos α → Bool)) : List Rel → Option (Pos α → Bool) → Option (Pos α → Bool)
  | [], s => s
  | ⟨i, comb, sels⟩ :: rs, s =>
    dR start rs (enter o Q hp start s comb (withScope (receives sc ⟨i, comb, sels⟩) sels (dSs sels)))

/-- The simple selectors of a compound selector with their elements. -/
def dSs : List Simple → List (Tag α)
  | [] => []
  | s :: ss => (viewOf s, dS s) :: dSs ss

end

end

mutual

/-- The simple selector contains `&`, outside of the unused arguments `D` (css.nesting.implicit). -/
def nestS (D : List Nat) (hp : Bool) : Simple → Bool
  | .pc n (some a) => if isLogical n then nestL D hp a else cxsHasNest a
  | s => s.hasNest

/-- `nestS` for arguments. -/
def nestL (D : List Nat) (hp : Bool) : List Cx → Bool
  | [] => false
  | ⟨i, rels⟩ :: cs => (!D.contains i && nestR D hp rels) || nestL D hp cs

/-- `nestS` for relative selectors. A bare `:global` at the start of a nested rule counts as `&`
    (css.global.block-nested). -/
def nestR (D : List Nat) (hp : Bool) : List Rel → Bool
  | [] => false
  | ⟨i, comb, sels⟩ :: rs => (hp && comb.isNone && Rel.startsBlock ⟨i, comb, sels⟩) || nestSs D hp sels || nestR D hp rs

/-- `nestS` for a compound selector. -/
def nestSs (D : List Nat) (hp : Bool) : List Simple → Bool
  | [] => false
  | s :: ss => nestS D hp s || nestSs D hp ss

end

/-- Where a complex selector of a rule starts: at the elements of the parent rule, if it has no `&`
    (css.nesting.implicit). -/
def startOf {α : Type} (o : Opq α) (Q : Option (List Cx)) (nest : Bool) : Option (Pos α → Bool) :=
  if Q.isSome && !nest then some (amp o Q) else none

/-- **The elements that a complex selector `c` of a rule denotes** (sec-scoped-styles): `Q` is the effective
    selector list of the parent rule, `sc` the relative selectors marked as scoped, `D` the unused
    arguments. The state for the specificity plays no part. -/
def elems {α : Type} (o : Opq α) (Q : Option (List Cx)) (D sc : List Nat) (c : Cx) (p : Pos α) : Bool :=
  match loneArgs c.rels with
  | some (r, args) => args.any fun a => argElems o Q Q.isSome (startOf o Q (relsHasNest a.rels)) r a p
  | none => fin (dR o Q sc D Q.isSome (startOf o Q (nestR D Q.isSome c.rels)) c.rels none) p

end SvelteStyle.Pkg17Styling07
