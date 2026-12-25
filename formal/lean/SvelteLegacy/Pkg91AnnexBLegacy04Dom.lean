/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-04): what a flush does to the expressions of a
  template (sec-legacy-template-expressions): every expression of the template after `mountT` was
  evaluated once, and every expression after `updateT` is either the one that was at the same place
  before, evaluated again exactly when one of the signals that it recorded changed, or a new one.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy04
import SvelteLegacy.Pkg91AnnexBLegacy05Run

namespace SvelteLegacy.Pkg91AnnexBLegacy04

open SvelteCore
open Pkg91AnnexBLegacy05 (Val Heap O DKind Bind VV veq isObj addB bump setProp)

variable (g : Cfg)

/-- Every expression of a new template was evaluated once, in the iterations around it. -/
theorem leafAt_mount (s : Snap) : ∀ (t : Tpl) (pos : List Nat) (fs : List RFrame) (p : List Dir)
    (fs' : List RFrame) (k : Kind) (e : Expr) (l : Leaf),
    leafAt t pos fs (g.mountT s t pos fs) p = some (fs', k, e, l) → l = g.fresh s fs' k e 0 := by
  intro t
  induction t with
  | nil => intro pos fs p fs' k e l h; simp [leafAt] at h
  | text e0 nx ih =>
    intro pos fs p fs' k e l h
    simp only [Cfg.mountT, leafAt] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · exact ih _ _ _ _ _ _ _ h
    · cases h
  | elem e0 nx ih =>
    intro pos fs p fs' k e l h
    simp only [Cfg.mountT, leafAt] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · exact ih _ _ _ _ _ _ _ h
    · cases h
  | button ops nx ih =>
    intro pos fs p fs' k e l h
    simp only [Cfg.mountT, leafAt] at h
    split at h
    · exact ih _ _ _ _ _ _ _ h
    · cases h
  | select r ks b nx ihb ih =>
    intro pos fs p fs' k e l h
    simp only [Cfg.mountT, leafAt] at h
    split at h
    · exact ih _ _ _ _ _ _ _ h
    · exact ihb _ _ _ _ _ _ _ h
    · cases h
  | each c x b nx ihb ih =>
    intro pos fs p fs' k e l h
    simp only [Cfg.mountT, leafAt] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · exact ih _ _ _ _ _ _ _ h
    · split at h
      · rename_i i _ _ it d hi
        simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff,
          Function.comp, Prod.mk.injEq] at hi
        obtain ⟨y, _, hy1, hy2⟩ := hi
        subst hy1; subst hy2
        simp only [Nat.zero_add] at h
        exact ihb _ _ _ _ _ _ _ h
      · cases h

/-- **What a flush does to each expression** (sec-legacy-template-expressions). The expression at a
    path of the updated template is the one that was at that path before, evaluated again exactly
    when a signal that it recorded changed (`refresh`), or, at a path of a new iteration, an
    expression evaluated for the first time. -/
theorem leafAt_update (s : Snap) (chg : Dep → Bool) : ∀ (t : Tpl) (pos : List Nat)
    (os fs : List RFrame) (d : Dom) (p : List Dir) (fs' : List RFrame) (k : Kind) (e : Expr)
    (l' : Leaf), scopeOf os = scopeOf fs → ipath os = ipath fs →
    leafAt t pos fs (g.updateT s chg t pos os fs d) p = some (fs', k, e, l') →
    (∃ os' l, leafAt t pos os d p = some (os', k, e, l) ∧ scopeOf os' = scopeOf fs' ∧
        ipath os' = ipath fs' ∧ l' = g.refresh s chg os' fs' k e l) ∨
      (leafAt t pos os d p = none ∧ l' = g.fresh s fs' k e 0) := by
  intro t
  induction t with
  | nil => intro pos os fs d p fs' k e l' _ _ h; cases d <;> simp [leafAt] at h
  | text e0 nx ih =>
    intro pos os fs d p fs' k e l' hs hi h
    cases d with
    | leaf l nd =>
      simp only [Cfg.updateT, leafAt] at h ⊢
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨os, l, rfl, hs, hi, rfl⟩
      · exact ih _ _ _ _ _ _ _ _ _ hs hi h
      · cases h
    | _ => simp [Cfg.updateT, leafAt] at h
  | elem e0 nx ih =>
    intro pos os fs d p fs' k e l' hs hi h
    cases d with
    | leaf l nd =>
      simp only [Cfg.updateT, leafAt] at h ⊢
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨os, l, rfl, hs, hi, rfl⟩
      · exact ih _ _ _ _ _ _ _ _ _ hs hi h
      · cases h
    | _ => simp [Cfg.updateT, leafAt] at h
  | button ops nx ih =>
    intro pos os fs d p fs' k e l' hs hi h
    cases d with
    | btn nd =>
      simp only [Cfg.updateT, leafAt] at h ⊢
      split at h
      · exact ih _ _ _ _ _ _ _ _ _ hs hi h
      · cases h
    | _ => simp [Cfg.updateT, leafAt] at h
  | select r ks b nx ihb ih =>
    intro pos os fs d p fs' k e l' hs hi h
    cases d with
    | sel bd nd =>
      simp only [Cfg.updateT, leafAt] at h ⊢
      split at h
      · exact ih _ _ _ _ _ _ _ _ _ hs hi h
      · exact ihb _ _ _ _ _ _ _ _ _ hs hi h
      · cases h
    | _ => simp [Cfg.updateT, leafAt] at h
  | each c x b nx ihb ih =>
    intro pos os fs d p fs' k e l' hs hi h
    cases d with
    | each l its nd =>
      simp only [Cfg.updateT, leafAt] at h ⊢
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨os, l, rfl, hs, hi, rfl⟩
      · exact ih _ _ _ _ _ _ _ _ _ hs hi h
      · split at h
        · rename_i i _ _ it dn hit
          simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map,
            Option.map_eq_some_iff, Function.comp, Nat.zero_add] at hit
          obtain ⟨y, _, hy⟩ := hit
          split at hy
          · rename_i o d0 ho
            simp only [Prod.mk.injEq] at hy
            obtain ⟨rfl, rfl⟩ := hy
            exact ihb _ _ _ _ _ _ _ _ _ (by simpa [scopeOf] using hs)
              (by simpa [ipath] using hi) h
          · rename_i ho
            simp only [Prod.mk.injEq] at hy
            obtain ⟨rfl, rfl⟩ := hy
            exact Or.inr ⟨rfl, leafAt_mount g s _ _ _ _ _ _ _ _ h⟩
        · cases h
    | _ => simp [Cfg.updateT, leafAt] at h

theorem itemsChg_self (d : Dep) : ∀ fs : List RFrame, itemsChg fs fs d = false
  | [] => rfl
  | f :: fs => by simp [itemsChg, veq, itemsChg_self d fs]

/-- A flush in which no signal changed leaves the template as it is. -/
theorem updateT_idle (s : Snap) (chg : Dep → Bool) (h : ∀ d, chg d = false) : ∀ (t : Tpl)
    (pos : List Nat) (fs : List RFrame) (d : Dom), g.updateT s chg t pos fs fs d = d := by
  have ht : ∀ fs l, touched chg fs fs l = false := by
    intro fs l; simp [touched, h, itemsChg_self]
  intro t
  induction t with
  | nil => intro pos fs d; cases d <;> rfl
  | text e nx ih => intro pos fs d; cases d <;> simp [Cfg.updateT, Cfg.refresh, ht, ih]
  | elem e nx ih => intro pos fs d; cases d <;> simp [Cfg.updateT, Cfg.refresh, ht, ih]
  | button ops nx ih => intro pos fs d; cases d <;> simp [Cfg.updateT, ih]
  | select r ks b nx ihb ih => intro pos fs d; cases d <;> simp [Cfg.updateT, ih, ihb]
  | each c x b nx ihb ih =>
    intro pos fs d
    cases d with
    | each l its nd =>
      simp only [Cfg.updateT, Cfg.refresh, ht, ih, Bool.false_eq_true, ↓reduceIte, h, nextItem,
        Dom.each.injEq, and_true, true_and]
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
      cases hi : its[i]? with
      | none => simp
      | some x => obtain ⟨o, d⟩ := x; simp [hi, ihb]
    | _ => rfl

end SvelteLegacy.Pkg91AnnexBLegacy04
