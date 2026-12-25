/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: the maximal runs of bidirectional control
  characters (text.warning.bidi), and the values in which they are counted.

  `Runs p cs k` says that `cs` has `k` maximal runs of code points for which `p` holds. `bidiRuns_iff`:
  the function `XCtx.bidiRuns` of the model counts them. `mem_textValues`: the values that the model
  reads are the texts of the template, stated without the walk.
-/
import SvelteStatic.Pkg02Markup05Scope

namespace SvelteStatic.Pkg02Markup05

open SvelteCore SvelteStatic.Unified
open SvelteStatic.Pkg91AnnexBLegacy02 (FragAt fragVisits_place place_fragVisits)

/-- `cs` has exactly `k` maximal runs of code points for which `p` holds: `cs` consists of a part without
    such code points, a non-empty part with only such code points, the end of `cs` or another code
    point, and so on. -/
inductive Runs (p : Char → Bool) : List Char → Nat → Prop
  | done {cs : List Char} : (∀ c ∈ cs, p c = false) → Runs p cs 0
  | run {gap w rest : List Char} {k : Nat} : (∀ c ∈ gap, p c = false) → w ≠ [] →
      (∀ c ∈ w, p c = true) → (∀ c, rest.head? = some c → p c = false) → Runs p rest k →
      Runs p (gap ++ (w ++ rest)) (k + 1)

/-- The code points of text.warning.bidi: U+202A to U+202E and U+2066 to U+2069. -/
theorem isBidi_iff (c : Char) : XCtx.isBidi c = true ↔
    (0x202A ≤ c.toNat ∧ c.toNat ≤ 0x202E) ∨ (0x2066 ≤ c.toNat ∧ c.toNat ≤ 0x2069) := by
  simp [XCtx.isBidi]

/-- The step of the counter of the model. -/
def countStep (s : Nat × Bool) (c : Char) : Nat × Bool :=
  if XCtx.isBidi c && !s.2 then (s.1 + 1, true) else (s.1, XCtx.isBidi c)

theorem bidiRuns_fold (s : String) : XCtx.bidiRuns s = (s.toList.foldl countStep (0, false)).1 := rfl

theorem fold_gap : ∀ (g : List Char) (n : Nat) (b : Bool), (∀ c ∈ g, XCtx.isBidi c = false) →
    g.foldl countStep (n, b) = (n, if g = [] then b else false)
  | [], _, _, _ => by simp
  | c :: g, n, b, h => by
    have hc := h c List.mem_cons_self
    rw [List.foldl_cons, countStep, hc]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    rw [fold_gap g n false (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp

theorem fold_run : ∀ (w : List Char) (n : Nat), (∀ c ∈ w, XCtx.isBidi c = true) →
    w.foldl countStep (n, true) = (n, true)
  | [], _, _ => rfl
  | c :: w, n, h => by
    rw [List.foldl_cons, countStep, h c List.mem_cons_self]
    exact fold_run w n (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem fold_head {l : List Char} (h : ∀ c, l.head? = some c → XCtx.isBidi c = false) (n : Nat) :
    (l.foldl countStep (n, true)).1 = (l.foldl countStep (n, false)).1 := by
  cases l with
  | nil => rfl
  | cons c l => simp [countStep, h c rfl]

theorem runs_fold {cs : List Char} {k : Nat} (h : Runs XCtx.isBidi cs k) :
    ∀ n, (cs.foldl countStep (n, false)).1 = n + k := by
  induction h with
  | done h => intro n; rw [fold_gap _ _ _ h]; rfl
  | @run gap w rest k hg hw hc hr _ ih =>
    intro n
    obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [List.foldl_append, fold_gap _ _ _ hg, List.foldl_append, List.foldl_cons]
    have : countStep (n, if gap = [] then false else false) c = (n + 1, true) := by
      simp [countStep, hc c List.mem_cons_self]
    rw [this, fold_run _ _ (fun d hd => hc d (List.mem_cons_of_mem _ hd)), fold_head hr, ih]
    omega

/-- Every text has a number of maximal runs. -/
theorem runs_total (p : Char → Bool) (N : Nat) : ∀ cs : List Char, cs.length < N → ∃ k, Runs p cs k := by
  induction N with
  | zero => intro cs h; omega
  | succ N ih =>
    intro cs hN
    by_cases h : ∀ c ∈ cs, p c = false
    · exact ⟨0, .done h⟩
    · generalize hd : cs.dropWhile (fun c => !p c) = d
      have hcs : cs = cs.takeWhile (fun c => !p c) ++ (d.takeWhile p ++ d.dropWhile p) := by
        rw [List.takeWhile_append_dropWhile, ← hd, List.takeWhile_append_dropWhile]
      have hw : d.takeWhile p ≠ [] := by
        cases d with
        | nil =>
          refine absurd (fun c hc => ?_) h
          rw [hcs] at hc
          simp only [List.takeWhile_nil, List.dropWhile_nil, List.append_nil] at hc
          simpa using List.all_eq_true.mp List.all_takeWhile c hc
        | cons a d =>
          have := head_dropWhile (p := fun c => !p c) cs a (by rw [hd]; rfl)
          rw [List.takeWhile_cons, ite_eq_left (by simpa using this)]; simp
      have hlen : (d.dropWhile p).length < N := by
        have := congrArg List.length hcs
        have h0 : 0 < (d.takeWhile p).length := List.length_pos_iff.mpr hw
        simp only [List.length_append] at this; omega
      obtain ⟨k, hk⟩ := ih _ hlen
      have key := Runs.run (p := p) (gap := cs.takeWhile (fun c => !p c))
        (fun c hc => by simpa using List.all_eq_true.mp List.all_takeWhile c hc) hw
        (fun c hc => List.all_eq_true.mp List.all_takeWhile c hc)
        (fun c hc => head_dropWhile _ c hc) hk
      rw [← hcs] at key
      exact ⟨_, key⟩

/-- **text.warning.bidi, the count**: `bidiRuns` is the number of maximal runs. -/
theorem bidiRuns_iff (s : String) (k : Nat) : Runs XCtx.isBidi s.toList k ↔ XCtx.bidiRuns s = k := by
  have key : ∀ k, Runs XCtx.isBidi s.toList k → XCtx.bidiRuns s = k := fun k h => by
    rw [bidiRuns_fold, runs_fold h 0]; omega
  constructor
  · exact key k
  · rintro rfl
    obtain ⟨k, h⟩ := runs_total XCtx.isBidi _ s.toList (Nat.lt_succ_self _)
    rw [key k h]; exact h

theorem runs_pos {p : Char → Bool} {cs : List Char} {k : Nat} (h : Runs p cs k) :
    0 < k ↔ ∃ c ∈ cs, p c = true := by
  cases h with
  | done h =>
    simp only [Nat.lt_irrefl, false_iff]
    rintro ⟨c, hc, hp⟩; rw [h c hc] at hp; cases hp
  | @run gap w rest k _ hw hc _ _ =>
    obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    exact ⟨fun _ => ⟨c, by simp, hc c (by simp)⟩, fun _ => by omega⟩

/-- A value has a run exactly when it has one of the code points. -/
theorem bidiRuns_pos (s : String) : 0 < XCtx.bidiRuns s ↔ ∃ c ∈ s.toList, XCtx.isBidi c = true :=
  runs_pos ((bidiRuns_iff s _).mpr rfl)

/-- A **text of the template** (text.warning.bidi): the value of a text node, or of a text part of the
    value of an attribute or directive, with its span. The values are decoded (sec-text-syntax). -/
inductive TextOf (c : Component) : String → Span → Prop
  | node {up l r} {t : Text} : FragAt c up (l ++ .text t :: r) → TextOf c t.data t.span
  | attr {up l r} {e : Element} {a : Attribute} {raw data : String} {sp : Span} :
      FragAt c up (l ++ .element e :: r) → .attribute a ∈ e.attributes →
      .text raw data sp ∈ a.value.chunkList → TextOf c data sp
  | dir {up l r} {e : Element} {d : Directive} {v : AttrValue} {raw data : String} {sp : Span} :
      FragAt c up (l ++ .element e :: r) → .directive d ∈ e.attributes → d.value = some v →
      .text raw data sp ∈ v.chunkList → TextOf c data sp

theorem mem_chunkTexts {cs : List Chunk} {data : String} {sp : Span} :
    (data, sp) ∈ cs.filterMap chunkText ↔ ∃ raw, Chunk.text raw data sp ∈ cs := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp only [chunkText, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, hx⟩
  · rintro ⟨raw, h⟩; exact ⟨_, h, rfl⟩

/-- **The model counts the runs in the texts of the template, and in nothing else.** -/
theorem mem_textValues (st : JsStatic) (c : Component) (data : String) (sp : Span) :
    (data, sp) ∈ textValues st c ↔ TextOf c data sp := by
  unfold textValues
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, n, hn, h⟩
    obtain ⟨up, hp, _⟩ := fragVisits_place hv
    obtain ⟨l, r, hl⟩ := List.append_of_mem hn
    rw [hl] at hp
    cases n <;> simp only [nodeTexts, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact .node hp
    · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
      cases i <;> simp only [itemTexts, List.not_mem_nil] at h
      · obtain ⟨raw, h⟩ := mem_chunkTexts.mp h; exact .attr hp hi h
      · obtain ⟨raw, h⟩ := mem_chunkTexts.mp h
        rename_i d' _
        cases hv : d'.value with
        | none => rw [hv] at h; cases h
        | some v => rw [hv] at h; exact .dir hp hi hv h
  · intro h
    cases h with
    | node hp =>
      obtain ⟨v, hv, hl, _⟩ := place_fragVisits st hp
      exact ⟨v, hv, .text _, by rw [hl]; exact List.mem_append_right _ List.mem_cons_self, by simp [nodeTexts]⟩
    | attr hp hi h =>
      obtain ⟨v, hv, hl, _⟩ := place_fragVisits st hp
      exact ⟨v, hv, .element _, by rw [hl]; exact List.mem_append_right _ List.mem_cons_self, List.mem_flatMap.mpr ⟨_, hi, mem_chunkTexts.mpr ⟨_, h⟩⟩⟩
    | dir hp hi he h =>
      obtain ⟨v, hv, hl, _⟩ := place_fragVisits st hp
      exact ⟨v, hv, .element _, by rw [hl]; exact List.mem_append_right _ List.mem_cons_self, List.mem_flatMap.mpr ⟨_, hi, by
        rw [itemTexts, he]; exact mem_chunkTexts.mpr ⟨_, h⟩⟩⟩

end SvelteStatic.Pkg02Markup05
