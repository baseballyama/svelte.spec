/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: TypeScript-only syntax around the rune
  calls of `$effect` and `$effect.pre` (effect.placement.ts, ts.erase.static). The executable
  applies `check` to the erased program (`checkTs`); the theorems of this file are about the
  occurrences in the program before the erasure.
-/
import SvelteStatic.Pkg05DerivedEffects01Runes

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

theorem eraseL_eq (es : List Es) : eraseL es = es.map erase := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [eraseL, ih]

/-- The ancestors of an occurrence that remain after the erasure (ts.erase.static). -/
def eraseAnc (anc : List Es) : List Es := (anc.filter (fun e => !isWrapper e)).map erase

theorem isWrapper_spec {e : Es} (h : isWrapper e = true) :
    ∃ t x s, e = .node t [x] s ∧ t ∈ tsWrappers ∧ erase e = erase x := by
  unfold isWrapper at h
  split at h
  · rename_i t x s
    refine ⟨t, x, s, rfl, by simpa using h, ?_⟩
    have h' : t ∈ tsWrappers := by simpa using h
    simp [erase, h']
  · cases h

/-- The children of an erased node that is not a wrapper are the erased children
    (ts.erase.static). -/
theorem children_erase {e : Es} (h : isWrapper e = false) :
    Es.children (erase e) = (Es.children e).map erase := by
  cases e with
  | node t ks s =>
    match ks with
    | [] => simp [erase, Es.children, eraseL]
    | [x] =>
      simp only [isWrapper] at h
      have h' : t ∉ tsWrappers := by simpa using h
      simp [erase, h', Es.children]
    | x :: y :: ks => simp [erase, Es.children, eraseL_eq]
  | _ => simp [erase, Es.children, eraseL_eq]

/-- **The erasure keeps every occurrence** (ts.erase.static): a node of the tree, erased, occurs in
    the erased tree, and its ancestors there are its ancestors without the wrappers. -/
theorem under_erase {e x : Es} {l m : List Es} (h : Under e l x m) :
    Under (erase e) (eraseAnc l) (erase x) (eraseAnc m) := by
  induction h with
  | refl => exact .refl _ _
  | @kid e y x l m hy _ ih =>
    cases hw : isWrapper e with
    | true =>
      obtain ⟨t, z, s, rfl, _, h2⟩ := isWrapper_spec hw
      obtain rfl : y = z := by simpa [Es.children] using hy
      rw [h2]
      simpa [eraseAnc, hw] using ih
    | false =>
      refine .kid (y := erase y) ?_ (by simpa [eraseAnc, hw] using ih)
      rw [children_erase hw]
      exact List.mem_map.mpr ⟨y, hy, rfl⟩

/-- An occurrence in a program is, erased, an occurrence in the erased program
    (ts.erase.static). -/
theorem Occ.erase {p : Prog} {f : Frag} {x : Es} {anc : List Es} (h : Occ p f x anc) :
    Occ p.erase { f with root := erase f.root } (Pkg05DerivedEffects01.erase x) (eraseAnc anc) :=
  ⟨List.mem_map.mpr ⟨f, h.1, rfl⟩, under_erase h.2⟩

/-- The parent of an erased occurrence is an `ExpressionStatement` exactly when the first ancestor
    that is not a TypeScript wrapper is one (effect.placement.ts). -/
theorem inExprStmt_erase (anc : List Es) :
    InExprStmt (eraseAnc anc) ↔ InExprStmt (anc.dropWhile isWrapper) := by
  induction anc with
  | nil => rfl
  | cons a anc ih =>
    cases hw : isWrapper a with
    | true => simpa [eraseAnc, hw] using ih
    | false =>
      simp only [eraseAnc, List.filter_cons, hw, Bool.not_false, ite_true, List.map_cons,
        List.dropWhile_cons, Bool.false_eq_true, ite_false]
      cases a with
      | node t ks s =>
        have h2 : ∃ ks', erase (.node t ks s) = .node t ks' s := by
          match ks, hw with
          | [], _ => exact ⟨[], by simp [erase, eraseL]⟩
          | [x], hw =>
            simp only [isWrapper] at hw
            have h' : t ∉ tsWrappers := by simpa using hw
            exact ⟨[erase x], by simp [erase, h']⟩
          | x :: y :: ks, _ => exact ⟨eraseL (x :: y :: ks), by simp [erase]⟩
        obtain ⟨ks', h2⟩ := h2
        rw [h2]
        by_cases ht : t = "ExpressionStatement"
        · subst ht; simp [InExprStmt]
        · simp [InExprStmt, ht]
      | _ => simp [erase, InExprStmt]

/-- **A rune call in a program with TypeScript syntax** (effect.placement.ts): the callee, without
    its own wrappers, is the keypath of the rune `r`, and its identifier is a rune reference of the
    erased program. -/
structure RuneCallTs (p : Prog) (f : Frag) (r : Rune) (s : Span) (args anc : List Es) : Prop where
  occ : ∃ callee o cs, Occ p f (.call callee args o cs) anc ∧ RuneCallee r s (erase callee)
  rune : p.erase.runeAt s = true

/-- A rune call of a program with TypeScript syntax is, erased, a rune call of the erased program
    (ts.erase.static), so all theorems about `RuneCall` apply to it. -/
theorem RuneCallTs.erase {p : Prog} {f : Frag} {r : Rune} {s : Span} {args anc : List Es}
    (h : RuneCallTs p f r s args anc) :
    ∃ call, RuneCall p.erase { f with root := Pkg05DerivedEffects01.erase f.root } r s call
      (args.map Pkg05DerivedEffects01.erase) (eraseAnc anc) := by
  obtain ⟨callee, o, cs, h1, h2⟩ := h.occ
  refine ⟨_, h1.erase, ⟨Pkg05DerivedEffects01.erase callee, o, cs, ?_, h2⟩, h.rune⟩
  simp [Pkg05DerivedEffects01.erase, eraseL_eq]

/-- **[effect.placement.ts].** For every rune call of `$effect` or `$effect.pre` in a module or
    component with TypeScript syntax: `effect_invalid_placement` is reported at the call if and
    only if the innermost ancestor of the call that is not a non-null assertion, a `satisfies`
    expression, an `as` expression, an angle-bracket type assertion or an instantiation expression
    is not an `ExpressionStatement`. -/
theorem effect_placement_ts_iff {p : Prog} {f : Frag} {r : Rune} {s : Span} {args anc : List Es}
    {ds : List UDiag} (hok : checkTs p = .ok ds) (h : RuneCallTs p f r s args anc)
    (hr : r = .effect ∨ r = .effectPre) :
    ⟨.base .effect_invalid_placement, s⟩ ∈ ds ↔ ¬ InExprStmt (anc.dropWhile isWrapper) := by
  obtain ⟨call, h'⟩ := h.erase
  rw [effect_placement_iff hok h' hr, inExprStmt_erase]


/-- **[effect.placement.ts]**, the accepting side: `$effect(fn)!;`, `($effect(fn) satisfies T);`,
    `$effect(fn) as T;`, `<T>$effect(fn);`, and any nesting of them, are accepted: nothing is
    reported at the call. -/
theorem effect_placement_ts_valid {p : Prog} {f : Frag} {r : Rune} {s : Span} {a : Es}
    {anc : List Es} {ds : List UDiag} (hok : checkTs p = .ok ds) (h : RuneCallTs p f r s [a] anc)
    (hr : r = .effect ∨ r = .effectPre) (hv : InExprStmt (anc.dropWhile isWrapper))
    (ha : isSpreadArg (erase a) = false) (c : UCode) : ⟨c, s⟩ ∉ ds := by
  obtain ⟨call, h'⟩ := h.erase
  exact effect_placement_valid hok h' hr ((inExprStmt_erase anc).mpr hv) ha c

end SvelteStatic.Pkg05DerivedEffects01
