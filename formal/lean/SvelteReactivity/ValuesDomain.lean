/-
  Annex D.1, reactivity values (sec-annex-d-lean-values-ext): the value domain of the reactive
  layer with object identity, the markers of the runtime, StrictEquals over it, and what signed
  zero excludes from the theorems of the machine.

  Clause references: sec-reactivity-equality, sec-strictequals, sec-safeequals,
  sec-state-proxy-records (the `~missing~` marker), sec-createstateproxy, sec-setderivedvalue,
  reactivity.equality.signed-zero, reactivity.equality.signed-zero-derived,
  reactivity.equality.object-identity, state.proxy.identity.

  ECMAScript primitives are not formalized: they are a type `P` with an oracle (`PrimOracle`)
  that answers IsStrictlyEqual, gives the Number value of a natural number, converts a
  primitive to an array length (steps 5.a to 5.c of sec-stateproxyset), and converts a String
  key to a Number (step 10.a of sec-stateproxyset). The properties of the
  oracle that a theorem needs are hypotheses of that theorem, never axioms.
-/
import SvelteReactivity.Theorems

namespace SvelteReactivity.Values

/-- The ECMAScript facts about primitives that the model uses (an oracle, sec-annex-d-lean-values).
  * `strictEq p q`: IsStrictlyEqual(p, q) (sec-strictequals) for two primitives;
  * `ofNat n`: the Number value `n`;
  * `toLength p`: `some n` if ToUint32(p) and ToNumber(p) are the same Number `n` (step 5.c of
    sec-stateproxyset does not throw), `none` if step 5.c throws a RangeError;
  * `posZero`, `negZero`: the Number values `+0` and `-0`. -/
structure PrimOracle (P : Type) where
  strictEq : P → P → Bool
  ofNat : Nat → P
  toLength : P → Option Nat
  posZero : P
  negZero : P

/-- A JavaScript value as the reactive layer sees it (sec-reactivity-equality): `undefined`, a
  primitive of the oracle (`null`, booleans, numbers, strings, ...), or an object, identified by
  its address (object identity, reactivity.equality.object-identity). -/
inductive JV (P : Type) where
  | undef
  | prim (p : P)
  | obj (a : Nat)
  deriving DecidableEq, Repr

/-- The value of a source of the model: a JavaScript value, the marker `~missing~` of a property
  that a state proxy does not have (sec-state-proxy-records), or the integer value of the
  [[Version]] source of a state proxy, which no program reads as a value. -/
inductive Val (P : Type) where
  | js (v : JV P)
  | missing
  | ver (n : Nat)
  deriving DecidableEq, Repr

instance {P : Type} : Inhabited (Val P) := ⟨.missing⟩

variable {P : Type}

/-- IsStrictlyEqual on the values of the model (sec-strictequals): primitives by the oracle,
  objects by identity, `undefined` equal to itself only. -/
def jsEq (O : PrimOracle P) : JV P → JV P → Bool
  | .undef, .undef => true
  | .prim p, .prim q => O.strictEq p q
  | .obj a, .obj b => decide (a = b)
  | _, _ => false

/-- [[Equals]] of the sources of the model (sec-reactivity-equality): StrictEquals on JavaScript
  values (the equality of `$state`, of the property sources of state proxies, and of `$derived`,
  sec-createsource, sec-createpropertysource); a marker equals itself; two versions are equal when
  they are the same integer (a version is always incremented, so this never applies). -/
def valEq (O : PrimOracle P) : Val P → Val P → Bool
  | .js a, .js b => jsEq O a b
  | .missing, .missing => true
  | .ver n, .ver m => decide (n = m)
  | _, _ => false

/-- The value of a source after Set(source, v) (step 1 and 5 of sec-internalset): unchanged if
  [[Equals]] finds `v` equal to the current value, `v` otherwise. -/
def σset (O : PrimOracle P) (σ : Nat → Val P) (i : Nat) (v : Val P) : Nat → Val P :=
  if valEq O v (σ i) = true then σ else fset σ i v

/-! ### Object identity -/

/-- Two objects are strictly equal exactly when they are the same object
  (reactivity.equality.object-identity, state.proxy.identity). -/
theorem jsEq_obj (O : PrimOracle P) (a b : Nat) : jsEq O (.obj a) (.obj b) = true ↔ a = b := by
  simp [jsEq]

/-- An object is never strictly equal to `undefined` or to a primitive. -/
theorem jsEq_obj_prim (O : PrimOracle P) (a : Nat) (p : P) :
    jsEq O (.obj a) (.prim p) = false ∧ jsEq O (.prim p) (.obj a) = false ∧
    jsEq O (.obj a) .undef = false ∧ jsEq O .undef (.obj a) = false := by
  simp [jsEq]

/-- Writing to a source the object it holds is not a change, whatever was done to the object in
  between: the source keeps the same value (reactivity.equality.object-identity). -/
theorem σset_same_obj (O : PrimOracle P) (σ : Nat → Val P) (i a : Nat) (h : σ i = .js (.obj a)) :
    σset O σ i (.js (.obj a)) = σ := by
  simp [σset, h, valEq, jsEq]

/-- Writing another object is a change: the source holds the new object. -/
theorem σset_other_obj (O : PrimOracle P) (σ : Nat → Val P) (i a b : Nat)
    (h : σ i = .js (.obj a)) (hab : b ≠ a) : σset O σ i (.js (.obj b)) i = .js (.obj b) := by
  simp [σset, h, valEq, jsEq, hab]

/-! ### Signed zero -/

/-- The laws of IsStrictlyEqual on primitives that the signed-zero theorems use (ECMA-262,
  Number::equal): it relates two distinct primitives only when they are `+0` and `-0`, and it
  relates `+0` and `-0`, which are distinct values. They are hypotheses about the oracle (sec-strictequals). -/
structure SignedZeroLaws (O : PrimOracle P) : Prop where
  only_zeros : ∀ p q, O.strictEq p q = true → p = q ∨ (p = O.posZero ∧ q = O.negZero) ∨
    (p = O.negZero ∧ q = O.posZero)
  pos_neg : O.strictEq O.posZero O.negZero = true
  neg_pos : O.strictEq O.negZero O.posZero = true
  distinct : O.posZero ≠ O.negZero

/-- `+0` and `-0` as values of sources (reactivity.equality.signed-zero). -/
def vpz (O : PrimOracle P) : Val P := .js (.prim O.posZero)
/-- `-0` as a value of a source (reactivity.equality.signed-zero). -/
def vnz (O : PrimOracle P) : Val P := .js (.prim O.negZero)

/-- [[Equals]] of the model relates two distinct values only when they are `+0` and `-0`. -/
theorem valEq_cases (O : PrimOracle P) (hz : SignedZeroLaws O) (v w : Val P)
    (h : valEq O v w = true) : v = w ∨ (v = vpz O ∧ w = vnz O) ∨ (v = vnz O ∧ w = vpz O) := by
  cases v with
  | js a =>
    cases w with
    | js b =>
      cases a <;> cases b <;> simp [valEq, jsEq] at h ⊢
      · rename_i p q
        rcases hz.only_zeros p q h with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨by simp [vpz, h1.1], by simp [vnz, h1.2]⟩)
        · exact Or.inr (Or.inr ⟨by simp [vnz, h1.1], by simp [vpz, h1.2]⟩)
      · exact Or.inl h
    | missing => simp [valEq] at h
    | ver _ => simp [valEq] at h
  | missing => cases w <;> simp [valEq] at h ⊢
  | ver n => cases w <;> simp [valEq] at h ⊢; exact Or.inl h

/-- Writing `-0` to a source holding `+0` is not a change: the source keeps `+0`
  (reactivity.equality.signed-zero). -/
theorem σset_signed_zero (O : PrimOracle P) (hz : SignedZeroLaws O) (σ : Nat → Val P) (i : Nat)
    (h : σ i = vpz O) : σset O σ i (vnz O) = σ := by
  simp [σset, h, vpz, vnz, valEq, jsEq, hz.neg_pos]

/-- Whether the function of derived `k` can return `v`, for some answers to its reads (the
  result of step 1 of sec-executederived). -/
def Returns {V : Type} (g : Graph V) (k : Nat) (v : V) : Prop := ∃ ρ : Sig → V, (g.fn k).eval ρ = v

/-- **Theorem Z (signed zero).** For a graph over the values of the model whose deriveds use
  StrictEquals (`$derived`, sec-createderived), the hypothesis `Graph.Std` of the theorems of
  Annex D.1 holds exactly when the machine runs the algorithms of the specification and no
  derived can return both `+0` and `-0`. So Theorems A to H'' hold for every such graph whose
  deriveds cannot return both zeros, and the only deriveds with StrictEquals that they leave out
  are those that can (reactivity.equality.signed-zero-derived). -/
theorem std_iff_no_signed_zero (O : PrimOracle P) [DecidableEq P] (hz : SignedZeroLaws O)
    (g : Graph (Val P)) (heq : g.derEq = some (fun _ => valEq O)) :
    g.Std ↔ g.variant = .spec ∧ ∀ k, ¬ (Returns g k (vpz O) ∧ Returns g k (vnz O)) := by
  have hde : ∀ k v w, g.derEquals k v w = valEq O v w := by
    intro k v w; simp [Graph.derEquals, heq]
  constructor
  · rintro ⟨hv, hs⟩
    refine ⟨hv, fun k ⟨h1, h2⟩ => ?_⟩
    have := hs k (vpz O) (vnz O) (by rw [hde]; simp [vpz, vnz, valEq, jsEq, hz.pos_neg]) h1 h2
    exact hz.distinct (by simpa [vpz, vnz] using this)
  · rintro ⟨hv, hs⟩
    refine ⟨hv, fun k v w he h1 h2 => ?_⟩
    rw [hde] at he
    rcases valEq_cases O hz v w he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd ⟨h1, h2⟩ (hs k)
    · exact absurd ⟨h2, h1⟩ (hs k)

/-- **Theorem H' for StrictEquals.** No update is lost for any acyclic graph over the values of
  the model whose deriveds use StrictEquals and cannot return both `+0` and `-0`: Theorem H'
  (`no_lost_updates`) with its hypothesis `Graph.Std` discharged by Theorem Z. -/
theorem no_lost_updates_strict (O : PrimOracle P) [DecidableEq P] (hz : SignedZeroLaws O)
    (g : Graph (Val P)) (hg : g.Acyclic) (heq : g.derEq = some (fun _ => valEq O))
    (hv : g.variant = .spec) (hzk : ∀ k, ¬ (Returns g k (vpz O) ∧ Returns g k (vnz O)))
    {st st' : St (Val P)} (hr : Reachable g st) (n : Nat) (hf : flush g n st = .ok st') (e : Nat)
    (he : e < g.nEff) (hl : st'.live e = true) (hh : e ∉ st'.held) (hfl : e ∉ st'.failed)
    (hsu : st'.susp e = false ∨ st'.effDeps e ≠ []) :
    st'.effStatus e = .clean ∧ st'.effRan e = true ∧
    (∀ d ∈ st'.effDeps e, curVer st'.src st'.ds d.sig = d.ver ∧
      d.val = trueVal g st'.src d.sig ∧
      (get g st'.src d.sig st'.ds).2 = d.val) ∧
    (∀ s ∈ (g.eff e).pre (trueVal g st'.src),
      lookup (st'.effDeps e) s = some (trueVal g st'.src s) ∧
      (get g st'.src s st'.ds).2 = trueVal g st'.src s) ∧
    ((g.eff e).reachesWrite (trueVal g st'.src) = false →
      ∀ d ∈ st'.effDeps e, d.sig ∈ (g.eff e).pre (trueVal g st'.src)) :=
  no_lost_updates hg ((std_iff_no_signed_zero O hz g heq).2 ⟨hv, hzk⟩) hr n hf e he hl hh hsu hfl

end SvelteReactivity.Values
