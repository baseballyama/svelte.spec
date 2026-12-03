/-
  Annex D.8 (SvelteStyle): two of the three changes of chapter 17 that the first version of the
  model did not follow (sec-annex-d-style-simplifications): Gather with the values of literals
  and step 3.a keeping every falsy value that is not nullish (sec-possibleattributevalues,
  css.analysis.attribute-values-falsy), and step 2.c.iii of ScopeComplexSelector looking at the
  simple selectors before `:global(...)` is unwrapped (sec-scopecomplexselector). The third
  (NestedSiblings scans components) is in `FullAnalysis.lean`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.PruneProofs

namespace SvelteStyle

/-! ## Values of literals -/

/-- A JavaScript primitive value, as Gather sees the value of a literal
    (sec-possibleattributevalues; ECMA-262 is a parameter, sec-annex-d-core-javascript): `undefined`,
    `null`, a Boolean, a Number given by ToString of its value (`"0"` for +0 and -0, `"NaN"`), a
    BigInt given by ToString of its value, a String. -/
inductive JsPrim where
  | undef
  | null
  | bool (b : Bool)
  | num (s : String)
  | big (s : String)
  | str (s : String)
deriving Repr, BEq, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A JavaScript value: a primitive, or an object with the String its conversion gives (an object
    is truthy; `[[IsHTMLDDA]]` objects are not modelled, sec-annex-d-style-simplifications)
    (sec-possibleattributevalues). -/
inductive JsVal where
  | prim (p : JsPrim)
  | obj (s : String)
deriving Repr, BEq, DecidableEq, Inhabited

/-- ToBoolean of a primitive ([ECMA-262 ToBoolean](https://tc39.es/ecma262/#sec-toboolean),
    step 3.a of Gather, sec-possibleattributevalues). -/
def JsPrim.truthy : JsPrim → Bool
  | .undef | .null => false
  | .bool b => b
  | .num s => s != "0" && s != "NaN"
  | .big s => s != "0"
  | .str s => !s.isEmpty

/-- `null` or `undefined` (step 3.a of Gather, sec-possibleattributevalues). -/
def JsPrim.nullish : JsPrim → Bool
  | .undef | .null => true
  | _ => false

/-- ToString of a primitive (ECMA-262 ToString; the String an attribute value gets,
    sec-attribute-runtime-client). -/
def JsPrim.toStr : JsPrim → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num s => s
  | .big s => s
  | .str s => s

/-- ToBoolean of a value (ECMA-262 ToBoolean). -/
def JsVal.truthy : JsVal → Bool
  | .prim p => p.truthy
  | .obj _ => true

/-- `null` or `undefined` (step 3.a of Gather). -/
def JsVal.nullish : JsVal → Bool
  | .prim p => p.nullish
  | .obj _ => false

/-- ToString of a value (sec-attribute-runtime-client). -/
def JsVal.toStr : JsVal → String
  | .prim p => p.toStr
  | .obj s => s

/-- An attribute expression with typed literals: the forms that Gather inspects
    (sec-possibleattributevalues), with `a || b` and `a ?? b` distinguished for the semantics
    (Gather treats them alike, step 4). The model's `GExpr` has String literals only; `GExpr.toJ`
    embeds it. -/
inductive GExprJ where
  | lit (v : JsPrim)
  | cond (a b : GExprJ)
  | and_ (a b : GExprJ)
  | or_ (a b : GExprJ)
  | coalesce (a b : GExprJ)
  | arr (xs : List GExprJ)
  | obj (keys : Option (List String))
  | other
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- Union of two finite sets of values, `none` standing for unknown (sec-possibleattributevalues). -/
def unionJ : Option (List JsPrim) → Option (List JsPrim) → Option (List JsPrim)
  | some a, some b => some (a ++ b)
  | _, _ => none

/-- The falsy values of step 3.a of Gather when the left operand is unknown: the strings `""`,
    `"false"`, `"NaN"` and `"0"` (sec-possibleattributevalues). -/
def unknownFalsy : List JsPrim := [.str "", .bool false, .num "NaN", .num "0"]

/-- Gather(e, isClass, nested) (sec-possibleattributevalues) as the specification now states it:
    the value of a literal (step 1), and in step 3.a every value of the left operand that is falsy
    and neither null nor undefined (css.analysis.attribute-values-falsy). -/
def gatherJ (isClass nested : Bool) : GExprJ → Option (List JsPrim)
  | .lit v => some [v]
  | .cond a b => unionJ (gatherJ isClass nested a) (gatherJ isClass nested b)
  | .and_ a b =>
    let falsy : List JsPrim :=
      if isClass && nested then []
      else match gatherJ isClass nested a with
        | none => unknownFalsy
        | some l => l.filter fun v => !v.truthy && !v.nullish
    unionJ (some falsy) (gatherJ isClass nested b)
  | .or_ a b => unionJ (gatherJ isClass nested a) (gatherJ isClass nested b)
  | .coalesce a b => unionJ (gatherJ isClass nested a) (gatherJ isClass nested b)
  | .arr xs =>
    if isClass then xs.attach.foldl (fun acc ⟨x, _⟩ => unionJ acc (gatherJ isClass true x)) (some [])
    else none
  | .obj keys => if isClass then keys.map (·.map JsPrim.str) else none
  | .other => none

/-- The possible String values of an expression: ToString of the values Gather computes
    (sec-possibleattributevalues, css.analysis.attribute-values-falsy). -/
def gatherStr (isClass nested : Bool) (g : GExprJ) : Option (List String) :=
  (gatherJ isClass nested g).map (·.map JsPrim.toStr)

/-- The model's expressions (String literals) as expressions with typed literals. -/
def GExpr.toJ : GExpr → GExprJ
  | .lit s => .lit (.str s)
  | .cond a b => .cond a.toJ b.toJ
  | .and_ a b => .and_ a.toJ b.toJ
  | .or_ a b => .or_ a.toJ b.toJ
  | .arr xs => .arr (xs.attach.map fun ⟨x, _⟩ => x.toJ)
  | .obj k => .obj k
  | .other => .other

/-! ### The semantics of attribute expressions -/

/-- The values that an expression can have in ECMAScript (sec-annex-d-core-javascript): a literal
    its value; a conditional expression a value of either branch (its test is not modelled); `&&`,
    `||` and `??` as ECMA-262 evaluates them; arrays, objects and every other expression any
    value. -/
inductive EvalJ : GExprJ → JsVal → Prop where
  | lit (v : JsPrim) : EvalJ (.lit v) (.prim v)
  | condL {a b : GExprJ} {v : JsVal} : EvalJ a v → EvalJ (.cond a b) v
  | condR {a b : GExprJ} {v : JsVal} : EvalJ b v → EvalJ (.cond a b) v
  | andF {a b : GExprJ} {v : JsVal} : EvalJ a v → v.truthy = false → EvalJ (.and_ a b) v
  | andT {a b : GExprJ} {v w : JsVal} : EvalJ a v → v.truthy = true → EvalJ b w →
      EvalJ (.and_ a b) w
  | orT {a b : GExprJ} {v : JsVal} : EvalJ a v → v.truthy = true → EvalJ (.or_ a b) v
  | orF {a b : GExprJ} {v w : JsVal} : EvalJ a v → v.truthy = false → EvalJ b w →
      EvalJ (.or_ a b) w
  | coN {a b : GExprJ} {v : JsVal} : EvalJ a v → v.nullish = false → EvalJ (.coalesce a b) v
  | coY {a b : GExprJ} {v w : JsVal} : EvalJ a v → v.nullish = true → EvalJ b w →
      EvalJ (.coalesce a b) w
  | arr (xs : List GExprJ) (v : JsVal) : EvalJ (.arr xs) v
  | obj (k : Option (List String)) (v : JsVal) : EvalJ (.obj k) v
  | other (v : JsVal) : EvalJ .other v

/-- A primitive stands for a value: it is the value, or both are falsy, not nullish and have the
    same String (`0` and `0n`). -/
def JsPrim.Sim (p : JsPrim) (v : JsVal) : Prop :=
  v = .prim p ∨ (p.truthy = false ∧ p.nullish = false ∧ v.truthy = false ∧ v.nullish = false ∧
    p.toStr = v.toStr)

theorem unionJ_mem {a b : Option (List JsPrim)} {vs : List JsPrim} (h : unionJ a b = some vs) :
    ∃ la lb, a = some la ∧ b = some lb ∧ vs = la ++ lb := by
  cases a <;> cases b <;> simp_all [unionJ]

theorem falsy_prim {v : JsVal} (h1 : v.truthy = false) (h2 : v.nullish = false) :
    ∃ p ∈ unknownFalsy, p.Sim v := by
  cases v with
  | obj s => simp [JsVal.truthy] at h1
  | prim p =>
    cases p with
    | undef => simp [JsVal.nullish, JsPrim.nullish] at h2
    | null => simp [JsVal.nullish, JsPrim.nullish] at h2
    | bool b =>
      cases b
      · exact ⟨.bool false, by simp [unknownFalsy], Or.inl rfl⟩
      · simp [JsVal.truthy, JsPrim.truthy] at h1
    | num s =>
      have : s = "0" ∨ s = "NaN" := by
        simp only [JsVal.truthy, JsPrim.truthy, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h1
        exact h1
      rcases this with rfl | rfl
      · exact ⟨.num "0", by simp [unknownFalsy], Or.inl rfl⟩
      · exact ⟨.num "NaN", by simp [unknownFalsy], Or.inl rfl⟩
    | big s =>
      have : s = "0" := by simpa [JsVal.truthy, JsPrim.truthy] using h1
      subst this
      refine ⟨.num "0", by simp [unknownFalsy], Or.inr ?_⟩
      simp [JsPrim.truthy, JsPrim.nullish, JsVal.truthy, JsVal.nullish, JsPrim.toStr, JsVal.toStr]
    | str s =>
      have : s = "" := by simpa [JsVal.truthy, JsPrim.truthy] using h1
      subst this
      exact ⟨.str "", by simp [unknownFalsy], Or.inl rfl⟩

/-- **Theorem (Gather is sound, sec-possibleattributevalues, css.analysis.attribute-values-falsy).**
    For an attribute other than `class`, every value that an expression can have and that is not
    null or undefined (a nullish value removes an attribute whose value is a single expression,
    sec-attribute-runtime-client) is one of the values that Gather, as the specification now
    states it, computes, or a falsy value with the same String; for every expression, `&&`
    included. -/
theorem gatherJ_sound (nested : Bool) :
    ∀ {g : GExprJ} {v : JsVal}, EvalJ g v → v.nullish = false → ∀ vs, gatherJ false nested g = some vs →
      ∃ p ∈ vs, p.Sim v := by
  intro g v h
  induction h with
  | lit p =>
    intro _ vs hg
    simp only [gatherJ, Option.some.injEq] at hg
    subst hg
    exact ⟨p, by simp, Or.inl rfl⟩
  | condL _ ih =>
    intro hn vs hg
    simp only [gatherJ] at hg
    obtain ⟨la, lb, ha, _, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn la ha
    exact ⟨p, List.mem_append_left _ hp, hs⟩
  | condR _ ih =>
    intro hn vs hg
    simp only [gatherJ] at hg
    obtain ⟨la, lb, _, hb, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn lb hb
    exact ⟨p, List.mem_append_right _ hp, hs⟩
  | @andF a b v _ hf ih =>
    intro hn vs hg
    simp only [gatherJ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg
    obtain ⟨la, lb, ha, _, rfl⟩ := unionJ_mem hg
    simp only [Option.some.injEq] at ha
    subst ha
    split
    · obtain ⟨p, hp, hs⟩ := falsy_prim hf hn
      exact ⟨p, List.mem_append_left _ hp, hs⟩
    · rename_i l hl
      obtain ⟨p, hp, hs⟩ := ih hn l hl
      refine ⟨p, List.mem_append_left _ ?_, hs⟩
      rw [List.mem_filter]
      refine ⟨hp, ?_⟩
      rcases hs with rfl | ⟨h1, h2, _⟩
      · simp [JsVal.truthy, JsVal.nullish] at hf hn; simp [hf, hn]
      · simp [h1, h2]
  | andT _ _ _ _ ih =>
    intro hn vs hg
    simp only [gatherJ, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg
    obtain ⟨la, lb, _, hb, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn lb hb
    exact ⟨p, List.mem_append_right _ hp, hs⟩
  | orT _ _ ih =>
    intro hn vs hg
    simp only [gatherJ] at hg
    obtain ⟨la, lb, ha, _, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn la ha
    exact ⟨p, List.mem_append_left _ hp, hs⟩
  | orF _ _ _ _ ih =>
    intro hn vs hg
    simp only [gatherJ] at hg
    obtain ⟨la, lb, _, hb, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn lb hb
    exact ⟨p, List.mem_append_right _ hp, hs⟩
  | coN _ _ ih =>
    intro hn vs hg
    simp only [gatherJ] at hg
    obtain ⟨la, lb, ha, _, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn la ha
    exact ⟨p, List.mem_append_left _ hp, hs⟩
  | coY _ _ _ _ ih =>
    intro hn vs hg
    simp only [gatherJ] at hg
    obtain ⟨la, lb, _, hb, rfl⟩ := unionJ_mem hg
    obtain ⟨p, hp, hs⟩ := ih hn lb hb
    exact ⟨p, List.mem_append_right _ hp, hs⟩
  | arr => intro _ vs hg; simp [gatherJ] at hg
  | obj => intro _ vs hg; simp [gatherJ] at hg
  | other => intro _ vs hg; simp [gatherJ] at hg

/-- **Theorem (css.analysis.attribute-values-falsy).** The String of every value of an expression
    that is not null or undefined is a possible value (`gatherStr`), for an attribute other than
    `class`. -/
theorem gatherStr_sound (nested : Bool) {g : GExprJ} {v : JsVal} (h : EvalJ g v)
    (hn : v.nullish = false) (vs : List String) (hg : gatherStr false nested g = some vs) :
    v.toStr ∈ vs := by
  simp only [gatherStr, Option.map_eq_some_iff] at hg
  obtain ⟨ps, hps, rfl⟩ := hg
  obtain ⟨p, hp, hs⟩ := gatherJ_sound nested h hn ps hps
  rw [List.mem_map]
  refine ⟨p, hp, ?_⟩
  rcases hs with rfl | ⟨_, _, _, _, h⟩
  · rfl
  · exact h

/-- The possible values of an expression of the model's template (String literals) with the
    corrected Gather (sec-possibleattributevalues): ToString of the values of `gatherJ` on the
    embedding. Unlike the first version of the model's `gather`, it keeps `false`, `NaN` and `0`
    from an unknown left operand of an inner `&&` (`(u && x) && y`), as the specification and the
    reference implementation do. -/
def gatherFix (isClass nested : Bool) (g : GExpr) : Option (List String) :=
  gatherStr isClass nested g.toJ

/-! ## ScopeComplexSelector step 2.c.iii -/

mutual

/-- Step 3 of sec-scopecomplexselector for one simple selector, with the corrected step 2.c.iii
    (`scopeSimple` with `scopeListFix`). -/
def scopeSimpleFix (sc : List Nat) (hasParent bumped : Bool) : Simple → Simple
  | .pc n (some a) =>
    if n == "is" || n == "where" || n == "has" || n == "not" then
      .pc n (some (scopeListFix sc hasParent bumped a))
    else .pc n (some a)
  | s => s

/-- ScopeSelectorList(list, state) (sec-scopeselectorlist) with the corrected step 2.c.iii. -/
def scopeListFix (sc : List Nat) (hasParent bumped : Bool) : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs =>
    ⟨i, (scopeRelsFix sc hasParent bumped (bumpedAfter sc bumped rels) rels []).reverse⟩ ::
      scopeListFix sc hasParent bumped cs

/-- Step 2 of ScopeComplexSelector (sec-scopecomplexselector) as the specification states it:
    step 2.c.iii decides where the scope requirement goes, and whether a compound of
    pseudo-classes and pseudo-elements that starts with `:root` or `:host` receives it, from the
    simple selectors of r before step 2.b (a `:global(...)` simple selector counting as a
    pseudo-class), and the `:global` wrappers are then removed. The first version of the model
    (`scopeRels`) applied `addScope` to the unwrapped list, so that `:root:global(.x):has(p)`
    received the scope requirement on the root element (test `17-styling/global-root-global-compound`). -/
def scopeRelsFix (sc : List Nat) (hasParent bumped argState : Bool) :
    List Rel → List Rel → List Rel
  | [], acc => acc
  | ⟨i, comb, sels⟩ :: rs, acc =>
    if selsGlobal sels then
      scopeRelsFix sc hasParent bumped argState rs (scopeGlobalRel hasParent ⟨i, comb, sels⟩ acc)
    else
      let sels' := scopeSimplesFix sc hasParent argState sels
      if Rel.getsScope sc ⟨i, comb, sels⟩ then
        scopeRelsFix sc hasParent true argState rs
          (⟨i, comb, unwrapGlobals (addScope (scopeMod bumped) sels')⟩ :: acc)
      else scopeRelsFix sc hasParent bumped argState rs (⟨i, comb, unwrapGlobals sels'⟩ :: acc)

/-- `scopeSimpleFix` on each simple selector (step 3 of sec-scopecomplexselector). -/
def scopeSimplesFix (sc : List Nat) (hasParent bumped : Bool) : List Simple → List Simple
  | [] => []
  | s :: ss => scopeSimpleFix sc hasParent bumped s :: scopeSimplesFix sc hasParent bumped ss

end

/-- The effective complex selector of a complex selector of a rule (sec-scopecomplexselector),
    with the corrected step 2.c.iii. -/
def scopeCxFix (sc : List Nat) (hasParent bumped : Bool) (c : Cx) : Cx :=
  (scopeListFix sc hasParent bumped [c]).head?.getD c

/-- The relative selector receives the scope requirement in its effective selector (step 2.c of
    sec-scopecomplexselector as now specified): `needsScope` with the compound before step 2.b. -/
def needsScopeFix (sc : List Nat) (r : Rel) : Bool :=
  r.getsScope sc && !rootHostOnly r.sels

/-- The requirement of the scoped semantics with `needsScopeFix` (sec-scoped-styles). -/
def scopeReqFix {α : Type} (sc : List Nat) : Rel → Pos α → Bool :=
  fun r q => !needsScopeFix sc r || q.info.bears

theorem scopeSimplesFix_id (sc : List Nat) (hp b : Bool) (sels : List Simple)
    (h : sels.any Simple.logical = false) : scopeSimplesFix sc hp b sels = sels := by
  induction sels with
  | nil => rw [scopeSimplesFix]
  | cons s ss ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [scopeSimplesFix, ih h.2]
    congr 1
    cases s with
    | pc n a =>
      cases a with
      | none => rw [scopeSimpleFix] <;> (intros; simp_all)
      | some a =>
        simp only [Simple.logical] at h
        rw [scopeSimpleFix]
        simp [h.1]
    | _ => rw [scopeSimpleFix] <;> (intros; simp_all)

theorem scopeRelsFix_spec {α : Type} (o : Opq α) (sc : List Nat) (argState : Bool) :
    ∀ (rels acc : List Rel) (bumped : Bool), (∀ r ∈ rels, r.scopeFrag = true) →
    ∃ L : List Rel, scopeRelsFix sc false bumped argState rels acc = L.reverse ++ acc ∧
      L.length = rels.length ∧
      ∀ (i : Nat) (r1 r2 : Rel), rels[i]? = some r1 → L[i]? = some r2 →
        r1.comb = r2.comb ∧ ∀ q, mCmp o q r2.sels = (mCmp o q r1.sels && scopeReqFix sc r1 q) := by
  intro rels
  induction rels with
  | nil => intro acc bumped _; exact ⟨[], by simp [scopeRelsFix], rfl, by simp⟩
  | cons r rs ih =>
    intro acc bumped hf
    have hr := hf r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.scopeFrag = true := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    obtain ⟨i, comb, sels⟩ := r
    by_cases hg : selsGlobal sels = true
    · have hgc : Rel.globalCompound ⟨i, comb, sels⟩ = true := by
        simpa [Rel.scopeFrag, Rel.isGlobal, hg] using hr
      simp only [Rel.globalCompound] at hgc
      split at hgc
      · rename_i ci ri rc B P
        obtain ⟨L, h1, h2, h3⟩ := ih (⟨ri, comb, B ++ P⟩ :: acc) bumped hrs
        refine ⟨⟨ri, comb, B ++ P⟩ :: L, ?_, by simp [h2], ?_⟩
        · rw [scopeRelsFix]
          simp only [hg, ↓reduceIte]
          simp [scopeGlobalRel, h1]
        · intro j r1 r2 hj1 hj2
          cases j with
          | zero =>
            simp at hj1 hj2
            subst hj1; subst hj2
            refine ⟨rfl, fun q => ?_⟩
            have hns : needsScopeFix sc ⟨i, comb, .pc "global" (some [⟨ci, [⟨ri, rc, B⟩]⟩]) :: P⟩ = false := by
              simp [needsScopeFix, Rel.getsScope, Rel.isGlobal, hg]
            simp [scopeReqFix, hns, mCmp_append, mCmp_cons, mS_global_compound]
          | succ j => exact h3 j r1 r2 (by simpa using hj1) (by simpa using hj2)
      · exact absurd hgc (by simp)
    · have hlog : sels.any Simple.logical = false := by
        have hg' : selsGlobal sels = false := by simpa using hg
        simpa [Rel.scopeFrag, Rel.isGlobal, hg'] using hr
      have hg' : selsGlobal sels = false := by simpa using hg
      by_cases hs : Rel.getsScope sc ⟨i, comb, sels⟩ = true
      · obtain ⟨L, h1, h2, h3⟩ :=
          ih (⟨i, comb, unwrapGlobals (addScope (scopeMod bumped) sels)⟩ :: acc) true hrs
        refine ⟨⟨i, comb, unwrapGlobals (addScope (scopeMod bumped) sels)⟩ :: L, ?_, by simp [h2], ?_⟩
        · rw [scopeRelsFix]
          simp only [hg', Bool.false_eq_true, ↓reduceIte, scopeSimplesFix_id sc false argState sels hlog,
            hs, h1]
          simp
        · intro j r1 r2 hj1 hj2
          cases j with
          | zero =>
            simp at hj1 hj2
            subst hj1; subst hj2
            refine ⟨rfl, fun q => ?_⟩
            rw [mCmp_unwrapGlobals, mCmp_addScope, mS_scopeMod]
            simp [scopeReqFix, needsScopeFix, hs]
          | succ j => exact h3 j r1 r2 (by simpa using hj1) (by simpa using hj2)
      · obtain ⟨L, h1, h2, h3⟩ := ih (⟨i, comb, unwrapGlobals sels⟩ :: acc) bumped hrs
        refine ⟨⟨i, comb, unwrapGlobals sels⟩ :: L, ?_, by simp [h2], ?_⟩
        · have hs' : Rel.getsScope sc ⟨i, comb, sels⟩ = false := by simpa using hs
          rw [scopeRelsFix]
          simp only [hg', Bool.false_eq_true, ↓reduceIte, scopeSimplesFix_id sc false argState sels hlog,
            hs', h1]
          simp
        · intro j r1 r2 hj1 hj2
          cases j with
          | zero =>
            simp at hj1 hj2
            subst hj1; subst hj2
            refine ⟨rfl, fun q => ?_⟩
            rw [mCmp_unwrapGlobals]
            simp [scopeReqFix, needsScopeFix, hs]
          | succ j => exact h3 j r1 r2 (by simpa using hj1) (by simpa using hj2)

/-- **Theorem (scoping preserves matching, with step 2.c.iii as specified,
    sec-scopecomplexselector, css.scope.descendant, css.global.fn-compound, css.global.root).**
    `scope_matches` for the corrected ScopeComplexSelector: the effective selector matches an
    element exactly when the selector (with each `:global(...)` read as its argument) matches it
    with every relative selector that receives the scope requirement (`needsScopeFix`, decided on
    the compound before `:global(...)` is unwrapped) matched by an element that bears the scope. -/
theorem scope_matches_fix {α : Type} (o : Opq α) (sc : List Nat) (b : Bool) (c : Cx)
    (hf : ∀ r ∈ c.rels, r.scopeFrag = true) (p : Pos α) :
    matchCx o (scopeCxFix sc false b c) p = matchesWith o (scopeReqFix sc) c p := by
  obtain ⟨cid, rels⟩ := c
  obtain ⟨L, h1, h2, h3⟩ := scopeRelsFix_spec o sc (bumpedAfter sc b rels) rels [] b hf
  have heff : scopeCxFix sc false b ⟨cid, rels⟩ = ⟨cid, L⟩ := by
    simp [scopeCxFix, scopeListFix, h1]
  rw [heff]
  simp only [matchCx, matchesWith]
  rw [h2]
  symm
  apply mRels_congr o (scopeReqFix sc) (fun _ _ => true) rels L h2.symm
  · intro j r1 r2 hj1 hj2; exact (h3 j r1 r2 hj1 hj2).1
  · intro j r1 r2 q hj1 hj2
    rw [(h3 j r1 r2 hj1 hj2).2 q]
    simp

/-- The corrected and the first ScopeComplexSelector differ only for relative selectors with a
    `:global(...)` simple selector inside a compound: without one, `unwrapGlobals` changes
    nothing, so `needsScopeFix` is `needsScope` (sec-scopecomplexselector). -/
theorem needsScopeFix_eq (sc : List Nat) (r : Rel)
    (h : r.sels.any (fun s => match s with | .pc "global" _ => true | _ => false) = false) :
    needsScopeFix sc r = needsScope sc r := by
  have hu : unwrapGlobals r.sels = r.sels := by
    generalize r.sels = l at h
    induction l with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [unwrapGlobals, List.flatMap_cons] at ih ⊢
      rw [ih h.2]
      have h1 := h.1
      split <;> simp_all
  simp [needsScopeFix, needsScope, hu]

end SvelteStyle
