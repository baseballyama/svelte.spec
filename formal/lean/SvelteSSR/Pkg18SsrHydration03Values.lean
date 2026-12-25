/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-03: hydratable values whose promises settle at a
  time (sec-hydratable-serialize, sec-serializehydratables).

  `TV` are the values `HSer.JV` where a promise carries the time at which it settles in place of the
  flag "settled before the content was produced", which the model of `HydSer.lean` takes as given.
  `tser` is the parameter `TSer` for them: it serializes with `HSer.ser`, and `tproms` lists the
  promises of a value with the time from which each is contained in it.

  * `unsettled_iff`: the promises that count as unresolved at a time are those that the value
    contains and that have not settled then, where the fulfillment value of a promise is part of
    the value from its fulfillment on (`Unsettled`).
  * `unresolved_iff`: the warning of a render in these terms (api.hydratable.server.unresolved).
  * `tser_differ_iff`: when two values serialize differently (api.hydratable.server.clobbering).
-/
import SvelteSSR.Pkg18SsrHydration03Proofs

namespace SvelteSSR.Pkg18SsrHydration03

open SvelteSSR SvelteSSR.Hydratable SvelteSSR.HSer

set_option linter.unusedSectionVars false

/-- A hydratable value (sec-hydratable-serialize): a value without promises, an array, a plain
    object, a `Map`, a `Set`, or a promise with the time at which it settles and its fulfillment
    value, none when it is rejected. (A promise inside a `leaf` counts as settled at time 0.) -/
inductive TV (N B : Type) where
  | leaf (v : JV N B)
  | arr (xs : List (TV N B))
  | obj (ps : List (Str × TV N B))
  | map (es : List (TV N B × TV N B))
  | set (xs : List (TV N B))
  | promise (t : Nat) (out : Option (TV N B))

section
variable {N B : Type}

mutual
/-- The value without the times. -/
def toJV : TV N B → JV N B
  | .leaf v => v
  | .arr xs => .arr (toJVL xs)
  | .obj ps => .obj (toJVP ps)
  | .map es => .map (toJVM es)
  | .set xs => .set (toJVL xs)
  | .promise _ out => .promise true (toJVO out)

/-- `toJV` of a fulfillment value. -/
def toJVO : Option (TV N B) → Option (JV N B)
  | none => none
  | some v => some (toJV v)

/-- `toJV` of each element. -/
def toJVL : List (TV N B) → List (JV N B)
  | [] => []
  | x :: xs => toJV x :: toJVL xs

/-- `toJV` of the values of the properties. -/
def toJVP : List (Str × TV N B) → List (Str × JV N B)
  | [] => []
  | (k, x) :: xs => (k, toJV x) :: toJVP xs

/-- `toJV` of the keys and values of the entries. -/
def toJVM : List (TV N B × TV N B) → List (JV N B × JV N B)
  | [] => []
  | (k, x) :: xs => (toJV k, toJV x) :: toJVM xs
end

mutual
/-- The promises of a value that is part of the hydratable value from the time `k` on
    (sec-serializehydratables step 2). -/
def tproms (k : Nat) : TV N B → List TProm
  | .leaf v => (HSer.proms v).map fun p => ⟨k, 0, p.settle⟩
  | .arr xs => tpromsL k xs
  | .obj ps => tpromsP k ps
  | .map es => tpromsM k es
  | .set xs => tpromsL k xs
  | .promise t out => ⟨k, t, settleOf (toJVO out)⟩ :: tpromsO (max k t) out

/-- The promises of a fulfillment value. -/
def tpromsO (k : Nat) : Option (TV N B) → List TProm
  | none => []
  | some v => tproms k v

/-- The promises of each element. -/
def tpromsL (k : Nat) : List (TV N B) → List TProm
  | [] => []
  | x :: xs => tproms k x ++ tpromsL k xs

/-- The promises of the values of the properties. -/
def tpromsP (k : Nat) : List (Str × TV N B) → List TProm
  | [] => []
  | (_, x) :: xs => tproms k x ++ tpromsP k xs

/-- The promises of the keys and values of the entries. -/
def tpromsM (k : Nat) : List (TV N B × TV N B) → List TProm
  | [] => []
  | (x, y) :: xs => tproms k x ++ tproms k y ++ tpromsM k xs
end

/-- At time `T` the value contains a promise that settles later, at time `t`
    (api.hydratable.server.unresolved): the value is that promise, or a promise that was fulfilled
    by `T` with a value that contains it, or a container of a value that contains it. -/
inductive Unsettled (T : Nat) : TV N B → Nat → Prop
  | here {t : Nat} {out : Option (TV N B)} : T < t → Unsettled T (.promise t out) t
  | inside {t' t : Nat} {v : TV N B} : t' ≤ T → Unsettled T v t → Unsettled T (.promise t' (some v)) t
  | arr {xs : List (TV N B)} {x : TV N B} {t : Nat} : x ∈ xs → Unsettled T x t → Unsettled T (.arr xs) t
  | set {xs : List (TV N B)} {x : TV N B} {t : Nat} : x ∈ xs → Unsettled T x t → Unsettled T (.set xs) t
  | prop {ps : List (Str × TV N B)} {k : Str} {x : TV N B} {t : Nat} :
      (k, x) ∈ ps → Unsettled T x t → Unsettled T (.obj ps) t
  | key {es : List (TV N B × TV N B)} {x y : TV N B} {t : Nat} :
      (x, y) ∈ es → Unsettled T x t → Unsettled T (.map es) t
  | entry {es : List (TV N B × TV N B)} {x y : TV N B} {t : Nat} :
      (x, y) ∈ es → Unsettled T y t → Unsettled T (.map es) t

/-- A listed promise is pending at `T` and settles at `t`. -/
def Pend (T t : Nat) (ps : List TProm) : Prop := ∃ p ∈ ps, p.pendingAt T = true ∧ p.settlesAt = t

theorem pend_append (T t : Nat) (a b : List TProm) : Pend T t (a ++ b) ↔ Pend T t a ∨ Pend T t b := by
  simp only [Pend, List.mem_append]
  constructor
  · rintro ⟨p, h | h, h'⟩
    · exact .inl ⟨p, h, h'⟩
    · exact .inr ⟨p, h, h'⟩
  · rintro (⟨p, h, h'⟩ | ⟨p, h, h'⟩)
    · exact ⟨p, .inl h, h'⟩
    · exact ⟨p, .inr h, h'⟩

theorem not_pend_nil (T t : Nat) : ¬ Pend T t [] := by simp [Pend]

mutual
theorem pend_iff (T t k : Nat) : ∀ v : TV N B, Pend T t (tproms k v) ↔ k ≤ T ∧ Unsettled T v t
  | .leaf v => by
    constructor
    · rintro ⟨p, hp, h1, -⟩
      simp only [tproms, List.mem_map] at hp
      obtain ⟨q, -, rfl⟩ := hp
      simp [TProm.pendingAt] at h1
    · rintro ⟨-, h⟩; cases h
  | .arr xs => by
    rw [tproms, pend_iffL T t k xs]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, hx, h⟩; exact .arr hx h
    · intro h; cases h with | arr hx h => exact ⟨_, hx, h⟩
  | .set xs => by
    rw [tproms, pend_iffL T t k xs]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, hx, h⟩; exact .set hx h
    · intro h; cases h with | set hx h => exact ⟨_, hx, h⟩
  | .obj ps => by
    rw [tproms, pend_iffP T t k ps]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨n, x, hx, h⟩; exact .prop hx h
    · intro h; cases h with | prop hx h => exact ⟨_, _, hx, h⟩
  | .map es => by
    rw [tproms, pend_iffM T t k es]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, y, hx, h | h⟩
      · exact .key hx h
      · exact .entry hx h
    · intro h
      cases h with
      | key hx h => exact ⟨_, _, hx, .inl h⟩
      | entry hx h => exact ⟨_, _, hx, .inr h⟩
  | .promise t' none => by
    simp only [tproms, tpromsO, Pend, List.mem_singleton, exists_eq_left, TProm.pendingAt,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨h1, .here h2⟩
    · rintro ⟨h1, h⟩; cases h with | here h => exact ⟨⟨h1, h⟩, rfl⟩
  | .promise t' (some v) => by
    have ih := pend_iff T t (max k t') v
    have h0 : tproms k (.promise t' (some v)) =
        [⟨k, t', settleOf (toJVO (some v))⟩] ++ tproms (max k t') v := rfl
    rw [h0, pend_append, ih]
    simp only [Pend, List.mem_singleton, exists_eq_left, TProm.pendingAt, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, .here h2⟩
      · exact ⟨by omega, .inside (by omega) h2⟩
    · rintro ⟨h1, h⟩
      cases h with
      | here h => exact .inl ⟨⟨h1, h⟩, rfl⟩
      | inside h h' => exact .inr ⟨by omega, h'⟩

theorem pend_iffL (T t k : Nat) : ∀ xs : List (TV N B),
    Pend T t (tpromsL k xs) ↔ k ≤ T ∧ ∃ x ∈ xs, Unsettled T x t
  | [] => by simp [tpromsL, not_pend_nil]
  | x :: xs => by
    rw [tpromsL, pend_append, pend_iff T t k x, pend_iffL T t k xs]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨a, .inl b⟩
      · exact ⟨a, .inr b⟩
    · rintro ⟨a, b | b⟩
      · exact .inl ⟨a, b⟩
      · exact .inr ⟨a, b⟩

theorem pend_iffP (T t k : Nat) : ∀ ps : List (Str × TV N B),
    Pend T t (tpromsP k ps) ↔ k ≤ T ∧ ∃ n x, (n, x) ∈ ps ∧ Unsettled T x t
  | [] => by simp [tpromsP, not_pend_nil]
  | (n, x) :: ps => by
    rw [tpromsP, pend_append, pend_iff T t k x, pend_iffP T t k ps]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, m, y, hy, b⟩)
      · exact ⟨a, n, x, by simp, b⟩
      · exact ⟨a, m, y, List.mem_cons_of_mem _ hy, b⟩
    · rintro ⟨a, m, y, hy, b⟩
      rcases List.mem_cons.mp hy with hy | hy
      · cases hy; exact .inl ⟨a, b⟩
      · exact .inr ⟨a, m, y, hy, b⟩

theorem pend_iffM (T t k : Nat) : ∀ es : List (TV N B × TV N B),
    Pend T t (tpromsM k es) ↔ k ≤ T ∧ ∃ x y, (x, y) ∈ es ∧ (Unsettled T x t ∨ Unsettled T y t)
  | [] => by simp [tpromsM, not_pend_nil]
  | (x, y) :: es => by
    rw [tpromsM, pend_append, pend_append, pend_iff T t k x, pend_iff T t k y, pend_iffM T t k es]
    constructor
    · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, m, n, hy, b⟩)
      · exact ⟨a, x, y, by simp, .inl b⟩
      · exact ⟨a, x, y, by simp, .inr b⟩
      · exact ⟨a, m, n, List.mem_cons_of_mem _ hy, b⟩
    · rintro ⟨a, m, n, hy, b⟩
      rcases List.mem_cons.mp hy with hy | hy
      · cases hy
        rcases b with b | b
        · exact .inl (.inl ⟨a, b⟩)
        · exact .inl (.inr ⟨a, b⟩)
      · exact .inr ⟨a, m, n, hy, b⟩
end

/-- **The unresolved promises of a value** (api.hydratable.server.unresolved): a promise is listed as
    pending at `T` exactly when the value contains it at `T` and it settles later. -/
theorem unsettled_iff (T t : Nat) (v : TV N B) :
    (∃ p ∈ tproms 0 v, p.pendingAt T = true ∧ p.settlesAt = t) ↔ Unsettled T v t := by
  have := pend_iff T t 0 v
  simpa [Pend] using this

variable [DecidableEq N] (O : NumO N) (BO : BigO B)

/-- The values `TV` with the serialization of `HydSer.lean` as the parameter of the machine. -/
def tser : TSer (TV N B) (SV N B) where
  ser v := HSer.ser (toJV v)
  deser s := .leaf (HSer.deser s)
  enc := HSer.enc O BO
  run := HSer.run O BO
  proms := tproms 0

/-- **When a render warns** (api.hydratable.server.unresolved): for the values `TV`, a render whose
    content was produced emits `unresolved_hydratable` exactly when, at that time, the value of an
    entry of its table contains a promise that has not settled. -/
theorem unresolved_iff [DecidableEq (SV N B)] (dev : Bool) {W E : Type} (prog : List (Stm W (TV N B) E))
    (w : W) (s : St W (TV N B) (SV N B) E) (h : Reach (tser O BO) dev (init prog w) s) (r : RId)
    (x : Render (TV N B) (SV N B) E) (hx : s.renders[r]? = some x) (y : Result (TV N B) (SV N B) E)
    (hy : x.result = some y) (hok : y.err = none) :
    "unresolved_hydratable" ∈ y.warnings ↔
      ∃ e ∈ y.contentTable, ∃ t, Unsettled y.contentAt e.2.value t := by
  rw [unresolved_warnings (tser O BO) dev prog w s h r x hx y hy hok, List.mem_replicate]
  simp only [and_true, ne_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff, promsOf, List.mem_flatMap]
  constructor
  · intro hn
    obtain ⟨p, hp⟩ := Classical.not_forall.mp hn
    simp only [Classical.not_imp, Classical.not_not] at hp
    obtain ⟨⟨e, he, hm⟩, hpend⟩ := hp
    exact ⟨e, he, p.settlesAt, (unsettled_iff _ _ _).mp ⟨p, hm, hpend, rfl⟩⟩
  · rintro ⟨e, he, t, hu⟩ hn
    obtain ⟨p, hm, hp, -⟩ := (unsettled_iff _ _ _).mpr hu
    exact hn p ⟨e, he, hm⟩ hp

/-- **When two values serialize differently** (api.hydratable.server.clobbering, "including when they
    differ only in the fulfillment value of a promise"; api.hydratable.server.clobbering-equal, "even
    when their promises settle at different times"): two serializable values have the same serialization
    exactly when the values with settled promises are equal; the times do not matter. -/
theorem tser_differ_iff (v u : TV N B) (s s' : SV N B) (hv : (tser O BO).ser v = some s)
    (hu : (tser O BO).ser u = some s') : s ≠ s' ↔ settled (toJV v) ≠ settled (toJV u) := by
  exact not_congr (HSer.ser_eq_iff _ _ s s' hv hu)

end

/-! ## Strings as Numbers and BigInts -/

/-- Numbers as the texts of Number::toString, for the executable (sec-annex-d-core-javascript). -/
def strNum : NumO Str := ⟨id, ['-', '0'], id⟩

/-- BigInts as their texts, for the executable. -/
def strBig : BigO Str := ⟨id, id⟩

theorem strNum_lawful : strNum.Lawful := ⟨fun _ _ => rfl, rfl⟩
theorem strBig_lawful : strBig.Lawful := ⟨fun _ => rfl⟩

/-- Serializations with these texts can be compared: by the text of the script, which determines
    them (`HSer.run_enc`). -/
instance : DecidableEq (SV Str Str) := fun a b =>
  decidable_of_iff (enc strNum strBig [("", a)] = enc strNum strBig [("", b)])
    ⟨fun h => by
      have ha := HSer.run_enc strNum strBig strNum_lawful strBig_lawful [("", a)]
      have hb := HSer.run_enc strNum strBig strNum_lawful strBig_lawful [("", b)]
      rw [h, hb] at ha
      simpa using ha.symm, fun h => by rw [h]⟩

end SvelteSSR.Pkg18SsrHydration03
