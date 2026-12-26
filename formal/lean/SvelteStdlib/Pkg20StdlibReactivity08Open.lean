/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: which runs are in progress at a point of a trace of the model of createSubscriber
  (Pkg20StdlibReactivity06.lean). A run is `opened` between its `.began` and its `.ended`.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Held

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (running_congr' record_running)

def nextOpen (x : Rx) (p : Bool) : Ev → Bool
  | .began y => if y = x then true else p
  | .ended y _ => if y = x then false else p
  | _ => p

/-- A run of `x` is in progress at the end of the trace. -/
def opened (x : Rx) (t : List Ev) : Bool := t.foldl (nextOpen x) false

theorem opened_append (x : Rx) (t t' : List Ev) : opened x (t ++ t') = t'.foldl (nextOpen x) (opened x t) := by simp [opened]

theorem snoc_split {t t1 t2 : List Ev} {a ev : Ev} (h : t ++ [a] = t1 ++ ev :: t2) : (∃ u, t = t1 ++ ev :: u) ∨ (t = t1 ∧ a = ev) := by
  rcases List.append_eq_append_iff.mp h with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
  · cases u with
    | nil => simp at hu1 hu2; exact .inr ⟨hu1.symm, hu2.1⟩
    | cons b u => simp at hu2
  · cases u with
    | nil => simp at hu1 hu2; exact .inr ⟨hu1, hu2.1.symm⟩
    | cons b u => cases hu2; exact .inl ⟨u, hu1⟩

/-- The runs that the trace shows as opened are those of the state, and only an opened run ends. -/
theorem opened_steps {E : Env} {w : St} (h : Steps E init w) : (∀ x, opened x w.tr = w.c.running x) ∧
    ∀ t1 x r t2, w.tr = t1 ++ .ended x r :: t2 → opened x t1 = true := by
  have plain : ∀ {w : St} {c : Core} {ev : Ev}, ((∀ x, opened x w.tr = w.c.running x) ∧ ∀ t1 x r t2, w.tr = t1 ++ .ended x r :: t2 → opened x t1 = true) →
      c.frames = w.c.frames → (∀ x p, nextOpen x p ev = p) → (∀ x r, ev ≠ .ended x r) →
      (∀ x, opened x (w.tr ++ [ev]) = c.running x) ∧ ∀ t1 x r t2, w.tr ++ [ev] = t1 ++ .ended x r :: t2 → opened x t1 = true := by
    intro w c ev ih h1 h2 h3
    refine ⟨fun x => ?_, fun t1 x r t2 e => ?_⟩
    · rw [opened_append, List.foldl_cons, List.foldl_nil, h2, ih.1]; simp only [Core.running, h1]
    · rcases snoc_split e with ⟨u, hu⟩ | ⟨_, hu⟩
      · exact ih.2 t1 x r u hu
      · exact absurd hu (h3 x r)
  have ended : ∀ {w : St} {c : Core} {f : Frame} {fs : List Frame} (x : Rx) (r : Res), Steps E init w →
      ((∀ x, opened x w.tr = w.c.running x) ∧ ∀ t1 x r t2, w.tr = t1 ++ .ended x r :: t2 → opened x t1 = true) → w.c.frames = f :: fs → f.rx = x → c.frames = fs →
      (∀ y, opened y (w.tr ++ [.ended x r]) = c.running y) ∧ ∀ t1 y r' t2, w.tr ++ [.ended x r] = t1 ++ .ended y r' :: t2 → opened y t1 = true := by
    intro w c f fs x r hs ih h1 h2 h3
    have hn := (inv_steps hs inv_init).nodup
    have hr : ∀ y, w.c.running y = (y == x || (fs.map (·.rx)).contains y) := by
      intro y; simp only [Core.running, h1, h2, List.map_cons, List.contains_cons]
    have hc : ∀ y, c.running y = (fs.map (·.rx)).contains y := by
      intro y; simp only [Core.running, h3]
    refine ⟨fun y => ?_, fun t1 y r' t2 e => ?_⟩
    · rw [opened_append, List.foldl_cons, List.foldl_nil, ih.1, hr, hc]
      by_cases hy : x = y
      · subst hy
        simp only [nextOpen, ite_true]
        symm
        simp only [Core.runs, h1, List.map_cons, List.map_map, List.nodup_cons, List.mem_map, not_exists, not_and, Frame.bare, h2, Function.comp_def] at hn
        rw [Bool.eq_false_iff]
        intro he
        obtain ⟨g, hg, e1⟩ := List.mem_map.mp (List.contains_iff_mem.mp he)
        exact hn.1 g hg e1
      · simp [nextOpen, hy, Ne.symm hy]
    · rcases snoc_split e with ⟨u, hu⟩ | ⟨hu1, hu⟩
      · exact ih.2 t1 y r' u hu
      · cases hu; rw [← hu1, ih.1, hr]; simp
  induction h with
  | refl => exact ⟨fun x => by simp [init, opened, Core.running], fun t1 _ _ _ h => by simp [init] at h⟩
  | @quiet w g _ q ih => exact ⟨fun x => (ih.1 x).trans (running_congr' q.runs x).symm, ih.2⟩
  | @record w y _ ih => exact ⟨fun x => (ih.1 x).trans (record_running w.c y x).symm, ih.2⟩
  | @push w y b _ _ _ ih =>
    refine ⟨fun x => ?_, fun t1 x r t2 e => ?_⟩
    · show opened x (w.tr ++ [.began y]) = _
      rw [opened_append, List.foldl_cons, List.foldl_nil, ih.1]
      by_cases hy : y = x
      · subst hy; simp [nextOpen, Core.running, St.push, St.on, St.emit]
      · simp [nextOpen, hy, Core.running, St.push, St.on, St.emit, Ne.symm hy]
    · have e : w.tr ++ [.began y] = t1 ++ .ended x r :: t2 := e
      rcases snoc_split e with ⟨u, hu⟩ | ⟨_, hu⟩
      · exact ih.2 t1 x r u hu
      · cases hu
  | @commitEff w f fs e r u hs h1 h2 ih => exact @ended w (w.c.commitEff e u) f fs _ r hs ih h1 h2 (by simp [Core.commitEff, h1])
  | @commitDer w f fs d r u hs h1 h2 ih => exact @ended w (w.c.commitDer d r u) f fs _ r hs ih h1 h2 (by simp [Core.commitDer, h1])
  | wrote y v _ ih => exact plain ih rfl (fun _ _ => rfl) (by simp)
  | updated s _ _ ih => exact plain ih rfl (fun _ _ => rfl) (by simp)
  | refused s _ _ ih => exact plain ih rfl (fun _ _ => rfl) (by simp)
  | subscribed s i r _ _ _ _ _ ih => exact plain ih rfl (fun _ _ => rfl) (by simp)
  | started s i r _ _ _ ih => exact plain ih rfl (fun _ _ => rfl) (by simp)
  | released s f _ ih => exact plain ih rfl (fun _ _ => rfl) (by simp)
  | plain ev _ h ih => exact plain ih rfl (fun _ _ => by cases ev <;> first | rfl | exact h.elim) (fun x r e => by subst e; exact h.elim)
  | create b _ ih => exact ih
  | kill e _ ih => exact ih

/-- A run that is not in progress does not end before it begins. -/
theorem not_ended {E : Env} {w : St} (h : Steps E init w) {t0 t1 : List Ev} {x : Rx} {r : Res} (ht : w.tr = t0 ++ t1) (ho : opened x t0 = false)
    (hb : .began x ∉ t1) : .ended x r ∉ t1 := by
  intro he
  obtain ⟨a, b, rfl⟩ := List.append_of_mem he
  have h1 := (opened_steps h).2 (t0 ++ a) x r b (by rw [ht, List.append_assoc])
  simp only [List.mem_append, not_or] at hb
  rw [opened_append, ho] at h1
  have h2 : ∀ (l : List Ev), .began x ∉ l → l.foldl (nextOpen x) false = false := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons ev l ih =>
      intro hl
      simp only [List.mem_cons, not_or] at hl
      have : nextOpen x false ev = false := by
        cases ev with
        | began y => simp only [nextOpen]; split
                     · next h => exact absurd (by rw [h]) hl.1
                     · rfl
        | _ => simp [nextOpen]
      rw [List.foldl_cons, this]; exact ih hl.2
  rw [h2 a hb.1] at h1; cases h1

end From
end Pkg20StdlibReactivity08
end SvelteStdlib
