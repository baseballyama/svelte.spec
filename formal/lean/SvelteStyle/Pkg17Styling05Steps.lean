/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: the steps of RelativeSelectorMightApply
  (sec-relativeselectormightapply), one equation for each kind of simple selector. The functions of
  `SvelteStyle/FullAnalysis.lean` that the commands run are taken apart here into `hasArg`, `argRes`,
  `nestArg`, `notMarks` and `basicOk`; the theorems of the package are about them.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Marks

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteStyle.Pkg17Styling08

/-- The marks of several calls (sec-prunestylesheet: every call is evaluated for its effects). -/
def collect (rs : List (Bool × Marks)) : Marks :=
  rs.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) Marks.empty

/-- What step 1 of RelativeSelectorMightApply does with a pseudo-class of which some argument has to
    match: the results `rs` for the arguments, then the rest of the compound selector `next`
    (sec-relativeselectormightapply). -/
def someOf (rs : List (Bool × Marks)) (next : Bool × Marks) : Bool × Marks :=
  if rs.any (·.1) then (next.1, collect rs ++ next.2) else (false, collect rs)

/-- Whether the element that has `:has(...)` is itself a candidate for the arguments: the selector is in a
    global context (step 1.a.i of sec-relativeselectormightapply), as `simplesApplyP` computes it. -/
def includeSelf (env : Env) (fuel : Nat) (rc : RCtx) : Bool :=
  (rc.zipIdx.any fun (q, i) => q.any fun c => c.rels.any fun p => isGlobalFM env fuel p (rc.drop i)) ||
    ((rc.getLast?.map fun q => q.any fun c => c.rels.any fun r => r.sels.any fun s =>
      match s with
      | .pc "root" _ => true
      | .pc "global" (some _) => true
      | _ => false).getD false)

/-- An argument of `:has(...)` applied to the element itself (step 1.a.iii.2 of
    sec-relativeselectormightapply). -/
def selfRels : List Rel → List Rel
  | [] => []
  | first :: rest => { first with comb := none } :: rest

/-- An argument of `:has(...)` applied to what is below or after the element: `*` before it, and the
    descendant combinator if it has none (step 1.a.iii.3 of sec-relativeselectormightapply). -/
def belowRels : List Rel → List Rel
  | [] => []
  | first :: rest => univRel :: { first with comb := first.comb.orElse fun _ => some .desc } :: rest

/-- Step 1.a.iii of RelativeSelectorMightApply for one argument of `:has(...)`
    (sec-relativeselectormightapply). -/
def hasArg (P : AParams) (env : Env) (fuel : Nat) (rc : RCtx) (e : TRef) (c : Cx) : Bool × Marks :=
  match truncate env c with
  | [] => (true, { used := [c.id] })
  | first :: rest =>
    let x := if includeSelf env fuel rc then
        applySelectorP P env fuel (selfRels (first :: rest)) rc e .fwd 0 (selfRels (first :: rest)).length
      else (false, {})
    let y := applySelectorP P env fuel (belowRels (first :: rest)) rc e .fwd 0 (belowRels (first :: rest)).length
    (x.1 || y.1, x.2 ++ y.2 ++ (if x.1 || y.1 then { used := [c.id] } else {}))

/-- Step 1.i.ii of RelativeSelectorMightApply for one complex selector of the parent rule, whose rule
    context is `rc` (sec-relativeselectormightapply). -/
def nestArg (P : AParams) (env : Env) (fuel : Nat) (rc : RCtx) (e : TRef) (dir : Dir) (c : Cx) : Bool × Marks :=
  let x := applySelectorP P env fuel (matchingSelectors env rc c) rc e dir 0 (matchingSelectors env rc c).length
  let g := c.rels.all fun q => isGlobalFM env fuel q rc
  (x.1 || g, x.2 ++ (if x.1 || g then { used := [c.id] } else {}))

/-- The marks of `:not(a)` (step 1.c.iv of sec-relativeselectormightapply). -/
def notMarks (env : Env) (e : TRef) (a : List Cx) : Marks :=
  a.foldl (fun acc c =>
    acc ++ (if c.rels.length > 1 then
      { rels := (truncate env c).map (·.id),
        els := (e :: elementAncestors e.ctx).map TRef.id } else {})) { used := usedDeep a }

/-- The simple selectors that the analysis does not compare with the attributes or the name of the
    element (sec-relativeselectormightapply). -/
def special : Simple → Bool
  | .nest => true
  | .pc n (some _) => n == "has" || n == "global" || n == "not" || n == "is" || n == "where"
  | .pc n none => n == "global"
  | _ => false

/-- Step 1 of RelativeSelectorMightApply for the other simple selectors: a type, class, id or attribute
    selector is compared with the element; `:root` and `:host` match no element of the component; the rest
    prevents nothing (sec-relativeselectormightapply). -/
def basicOk (P : AParams) (e : TRef) : Simple → Bool
  | .pc n _ => !(n == "host" || n == "root")
  | .attr name m v flags =>
    ((e.tagIs "details" || e.tagIs "dialog") && ciEq name "open") ||
      ammP P.pav name v m (htmlAttrCi name flags) e.node.attrs
  | .cls n => ammP P.pav "class" (some n) (some .incl) false e.node.attrs
  | .id n => ammP P.pav "id" (some n) (some .eq) false e.node.attrs
  | .type n _ => n == "*" || e.isDyn || e.tagIs n
  | _ => true

section
variable (P : AParams) (env : Env) (n : Nat) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) (ss : List Simple)

theorem simples_nil : simplesApplyP P env n r rc e dir [] = (true, {}) := by
  cases n <;> simp [simplesApplyP]

theorem empty_append (k : Marks) : ({} : Marks) ++ k = k := by
  obtain ⟨a, b, c⟩ := k; rfl

theorem simples_basic (s : Simple) (hs : special s = false) :
    simplesApplyP P env (n + 1) r rc e dir (s :: ss) =
      if basicOk P e s then simplesApplyP P env n r rc e dir ss else (false, {}) := by
  have eta : ∀ x : Bool × Marks, (x.1, x.2) = x := fun _ => rfl
  rw [simplesApplyP.eq_def]
  cases s with
  | nest => simp [special] at hs
  | pc x a =>
    cases a with
    | none =>
      have h1 : (x == "global") = false := by simpa [special] using hs
      simp only [h1, Bool.false_eq_true, ↓reduceIte, empty_append, eta, ite_self]
      by_cases h : (x == "host" || x == "root") = true
      · have hb : basicOk P e (.pc x none) = false := by simp only [basicOk, h, Bool.not_true]
        simp only [h, hb, ↓reduceIte, Bool.false_eq_true]
      · have hb : basicOk P e (.pc x none) = true := by simp only [basicOk, h, Bool.not_false]
        simp only [h, hb, ↓reduceIte, Bool.false_eq_true]
    | some a =>
      simp only [special, Bool.or_eq_false_iff] at hs
      obtain ⟨⟨⟨⟨h2, h1⟩, h3⟩, h4⟩, h5⟩ := hs
      simp only
      split
      · rename_i heq; simp only [Simple.pc.injEq] at heq; exact absurd heq.1 (by simpa using h2)
      all_goals first
        | (rename_i heq; simp at heq; done)
        | skip
      rename_i heq
      simp only [Simple.pc.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [h1, h3, h4, h5, Bool.or_self, Bool.false_eq_true, ↓reduceIte, empty_append, eta]
      by_cases h : (x == "host" || x == "root") = true
      · have hb : basicOk P e (.pc x (some a)) = false := by simp only [basicOk, h, Bool.not_true]
        simp only [h, hb, ↓reduceIte, Bool.false_eq_true]
      · have hb : basicOk P e (.pc x (some a)) = true := by simp only [basicOk, h, Bool.not_false]
        simp only [h, hb, ↓reduceIte, Bool.false_eq_true]
  | attr name m v flags =>
    simp only [empty_append, eta]
    by_cases h : ((e.tagIs "details" || e.tagIs "dialog") && ciEq name "open") = true
    · have hb : basicOk P e (.attr name m v flags) = true := by simp only [basicOk, h, Bool.true_or]
      simp only [h, hb, ↓reduceIte]
    · by_cases h' : ammP P.pav name v m (htmlAttrCi name flags) e.node.attrs = true
      · have hb : basicOk P e (.attr name m v flags) = true := by simp only [basicOk, h', Bool.or_true]
        simp only [h, h', hb, ↓reduceIte, Bool.false_eq_true]
      · have hb : basicOk P e (.attr name m v flags) = false := by simp only [basicOk, h, h', Bool.or_self]
        simp only [h, h', hb, ↓reduceIte, Bool.false_eq_true]
  | cls | id | type => simp only [basicOk, empty_append, eta]; rfl
  | _ => simp only [basicOk, empty_append, eta, ↓reduceIte]

theorem simples_has (a : List Cx) :
    simplesApplyP P env (n + 1) r rc e dir (.pc "has" (some a) :: ss) =
      someOf (a.map (hasArg P env n rc e)) (simplesApplyP P env n r rc e dir ss) := by
  rw [simplesApplyP.eq_def]
  have h : hasArg P env n rc e = fun c => hasArg P env n rc e c := rfl
  rw [h]
  unfold hasArg selfRels belowRels
  rfl

theorem simples_is (x : String) (hx : x = "is" ∨ x = "where") (a : List Cx) :
    simplesApplyP P env (n + 1) r rc e dir (.pc x (some a) :: ss) =
      someOf (a.map (argRes P env n rc e)) (simplesApplyP P env n r rc e dir ss) := by
  rw [simplesApplyP.eq_def]
  rcases hx with rfl | rfl <;> rfl

theorem simples_not (a : List Cx) :
    simplesApplyP P env (n + 1) r rc e dir (.pc "not" (some a) :: ss) =
      ((simplesApplyP P env n r rc e dir ss).1, notMarks env e a ++ (simplesApplyP P env n r rc e dir ss).2) := by
  rw [simplesApplyP.eq_def]; rfl

theorem simples_nest (q parent : List Cx) (prc : RCtx) :
    simplesApplyP P env (n + 1) r (q :: parent :: prc) e dir (.nest :: ss) =
      someOf (parent.map (nestArg P env n (parent :: prc) e dir)) (simplesApplyP P env n r (q :: parent :: prc) e dir ss) := by
  rw [simplesApplyP.eq_def]; rfl

theorem simples_nest_top (hrc : rc.length ≤ 1) :
    simplesApplyP P env (n + 1) r rc e dir (.nest :: ss) = simplesApplyP P env n r rc e dir ss := by
  rw [simplesApplyP.eq_def]
  match rc with
  | [] => simp only [empty_append]
  | [_] => simp only [empty_append]
  | _ :: _ :: _ => simp at hrc

theorem simples_block : simplesApplyP P env (n + 1) r rc e dir (.pc "global" none :: ss) = (true, {}) := by
  rw [simplesApplyP.eq_def]; rfl

theorem simples_global (a : List Cx) :
    simplesApplyP P env (n + 1) r rc e dir (.pc "global" (some a) :: ss) =
      if r.sels.length = 1 then
        (match a with
         | c :: _ => applySelectorP P env n c.rels rc e .bwd 0 c.rels.length
         | [] => (false, {}))
      else simplesApplyP P env n r rc e dir ss := by
  rw [simplesApplyP.eq_def]
  by_cases h : r.sels.length = 1
  · simp [h]; rfl
  · simp [h, empty_append]

end

/-- Whether a simple selector makes a relative selector global for the matching, and whether it can be
    part of one (steps 3.a to 3.f of sec-everyisglobal), as `isGlobalFM` computes it. -/
def globS (env : Env) (fuel : Nat) (rc : RCtx) (s : Simple) : Bool :=
  match s with
  | .pc x (some a) => (x == "is" || x == "where") && a.any fun c => c.rels.all fun q => isGlobalFM env fuel q rc
  | .nest => match rc.tail with
    | [] => false
    | parent :: prc => parent.any fun c => c.rels.all fun q => isGlobalFM env fuel q (parent :: prc)
  | _ => false

/-- IsUnscopedPseudoClass for a pseudo-class other than `:is(...)` and `:where(...)` (step 3.c of
    sec-everyisglobal). -/
def unscopedS (s : Simple) : Bool :=
  match s with
  | .pc x (some _) => !(x == "is" || x == "where") && s.unscopedPC
  | .pc _ none => s.unscopedPC
  | _ => false

theorem globalFM_succ (env : Env) (n : Nat) (r : Rel) (rc : RCtx) :
    isGlobalFM env (n + 1) r rc = (r.isGlobal || env.globalLike r ||
      ((r.sels.all fun s => globS env n rc s || unscopedS s) && r.sels.any (globS env n rc))) := by
  rw [isGlobalFM]
  congr 1
  generalize r.sels = l
  simp only
  generalize hg : (fun (s : Simple) => _) = f
  have flip : ∀ b : Bool, (if (!b && !false) = true then none else some b) =
      if (b || false) = true then some b else none := by decide
  have hf : ∀ s, f s = if globS env n rc s || unscopedS s then some (globS env n rc s) else none := by
    intro s
    rw [← hg]
    cases s with
    | pc x a =>
      cases a with
      | none => by_cases h : (Simple.pc x none).unscopedPC = true <;> simp [globS, unscopedS, h]
      | some a =>
        by_cases h : (x == "is" || x == "where") = true
        · simp only [globS, unscopedS, h, Bool.not_true, Bool.false_and, Bool.true_and, ↓reduceIte]; exact flip _
        · simp only [globS, unscopedS, h]
          by_cases h' : (Simple.pc x (some a)).unscopedPC = true <;> simp [h']
    | nest =>
      cases rc with
      | nil => simp [globS, unscopedS]
      | cons q rc =>
        cases rc with
        | nil => simp [globS, unscopedS]
        | cons p rc => exact flip _
    | _ => simp [globS, unscopedS]
  clear hg
  have h : l.mapM f = if l.all (fun s => globS env n rc s || unscopedS s) then some (l.map (globS env n rc)) else none := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons, hf, ih]
      cases h1 : (globS env n rc x || unscopedS x) <;>
        cases h2 : xs.all (fun s => globS env n rc s || unscopedS s) <;> simp [h1, h2]
  rw [h]
  cases l.all (fun s => globS env n rc s || unscopedS s) <;> simp

end SvelteStyle.Pkg17Styling05
