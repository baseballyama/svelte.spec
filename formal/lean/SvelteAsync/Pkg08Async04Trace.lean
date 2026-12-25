/-
  Annex D.9 (SvelteAsync), work package 08-async-04: the activations of the runtime
  (`Pkg08Async04.lean`) and the positions of a trace. `level t i` is the activation of thread `i` after
  the trace `t`; its flags are decided by `InFunctionAfter`, `InCodeAfter`, `Covered` and `InLoopBody`
  (sec-async-dependency-tracking, sec-async-expressions-warnings).
-/
import SvelteAsync.Pkg08Async04

namespace SvelteAsync.Full.Pkg08Async04

variable {V : Type}

/-! ## Positions -/

theorem split_nil {t2 t1 : Trace V} {l : Nat × Lab V} : ¬ ([] : Trace V) = t2 ++ l :: t1 := by simp

/-- A position of a trace is its last label or a position before it. -/
theorem split_cons {a l : Nat × Lab V} {t t2 t1 : Trace V} :
    a :: t = t2 ++ l :: t1 ↔ (t2 = [] ∧ l = a ∧ t1 = t) ∨ ∃ t3, t2 = a :: t3 ∧ t = t3 ++ l :: t1 := by
  cases t2 with
  | nil => simp only [List.nil_append, List.cons.injEq, true_and, reduceCtorEq, false_and, exists_false, or_false]
           exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  | cons x t2 =>
    simp only [List.cons_append, List.cons.injEq, reduceCtorEq, false_and, false_or]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨t2, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨t3, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩

theorem at_nil (P : Trace V → Nat × Lab V → Prop) : ¬ At P [] := fun ⟨_, _, _, h, _⟩ => split_nil h

theorem at_cons (P : Trace V → Nat × Lab V → Prop) (l : Nat × Lab V) (t : Trace V) : At P (l :: t) ↔ P t l ∨ At P t := by
  constructor
  · rintro ⟨t2, l', t1, h, hp⟩
    rcases split_cons.1 h with ⟨_, rfl, rfl⟩ | ⟨t3, _, h⟩
    · exact .inl hp
    · exact .inr ⟨t3, l', t1, h, hp⟩
  · rintro (h | ⟨t2, l', t1, rfl, hp⟩)
    · exact ⟨[], l, t, rfl, h⟩
    · exact ⟨l :: t2, l', t1, rfl, hp⟩

theorem all_nil (P : Trace V → Nat × Lab V → Prop) : All P [] := fun _ _ _ h => absurd h split_nil

theorem all_cons (P : Trace V → Nat × Lab V → Prop) (l : Nat × Lab V) (t : Trace V) : All P (l :: t) ↔ P t l ∧ All P t := by
  constructor
  · exact fun h => ⟨h [] l t rfl, fun t2 l' t1 e => h (l :: t2) l' t1 (by rw [e]; rfl)⟩
  · rintro ⟨h1, h2⟩ t2 l' t1 e
    rcases split_cons.1 e with ⟨_, rfl, rfl⟩ | ⟨t3, _, e⟩
    · exact h1
    · exact h2 t3 l' t1 e

theorem mem_mid {t t2 t1 : Trace V} {a : Nat × Lab V} (h : t = t2 ++ a :: t1) : a ∈ t := by rw [h]; simp

theorem after_nil {zero : Bool} {good : Lab V → Bool} {i : Nat} : ¬ After zero good [] i := by
  intro h
  cases h with
  | own h => exact split_nil h
  | called h => exact split_nil h

theorem after_cons {zero : Bool} {good : Lab V → Bool} {p : Nat} {l : Lab V} {t : Trace V} {i : Nat} :
    After zero good ((p, l) :: t) i ↔
      (i = p ∧ good l = true ∧ (zero = true ∨ i ≠ 0)) ∨ (l = .spawn i ∧ After zero good t p) ∨ After zero good t i := by
  constructor
  · intro h
    cases h with
    | own h hg hz =>
      rcases split_cons.1 h with ⟨_, h', _⟩ | ⟨t3, _, h⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        exact .inl ⟨h1, h2 ▸ hg, hz⟩
      · exact .inr (.inr (.own h hg hz))
    | called h ha =>
      rcases split_cons.1 h with ⟨_, h', rfl⟩ | ⟨t3, _, h⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        exact .inr (.inl ⟨h2.symm, h1 ▸ ha⟩)
      · exact .inr (.inr (.called h ha))
  · rintro (⟨rfl, hg, hz⟩ | ⟨rfl, h⟩ | h)
    · exact .own (t2 := []) rfl hg hz
    · exact .called (t2 := []) rfl h
    · cases h with
      | own h hg hz => exact .own (t2 := (p, l) :: _) (by rw [h]; rfl) hg hz
      | called h ha => exact .called (t2 := (p, l) :: _) (by rw [h]; rfl) ha

/-- What thread `i` follows, it still follows later (sec-async-dependency-tracking). -/
theorem After.append {zero : Bool} {good : Lab V → Bool} {t : Trace V} {i : Nat} (h : After zero good t i) :
    ∀ r : Trace V, After zero good (r ++ t) i
  | [] => h
  | (_, _) :: r => after_cons.2 (.inr (.inr (h.append r)))

theorem After.mono {zero : Bool} {good good' : Lab V → Bool} (hg : ∀ l, good l = true → good' l = true) {t : Trace V} {i : Nat}
    (h : After zero good t i) : After zero good' t i := by
  induction h with
  | own h h1 h2 => exact .own h (hg _ h1) h2
  | called h _ ih => exact .called h ih

/-! ## The numbers of calls -/

/-- Thread `i` does not occur in the trace (sec-async-dependency-tracking). -/
def Fresh (t : Trace V) (i : Nat) : Prop := ∀ p l, (p, l) ∈ t → p ≠ i ∧ l ≠ .spawn i

/-- Every call has a number of its own (sec-async-dependency-tracking). -/
def Numbered (t : Trace V) : Prop := All (fun t1 l => ∀ j, l.2 = .spawn j → j ≠ 0 ∧ l.1 ≠ j ∧ Fresh t1 j) t

theorem after_fresh {zero : Bool} {good : Lab V → Bool} {t : Trace V} {i : Nat} (h : Fresh t i) : ¬ After zero good t i := by
  intro ha
  cases ha with
  | own e => exact (h _ _ (mem_mid e)).1 rfl
  | called e => exact (h _ _ (mem_mid e)).2 rfl

theorem ownBody_fresh {t : Trace V} {i : Nat} (h : Fresh t i) : ¬ OwnBody t i :=
  fun ⟨_, _, e, _⟩ => (h _ _ (mem_mid e)).1 rfl

theorem covered_fresh {t : Trace V} {i : Nat} (h : Fresh t i) : ¬ Covered t i := by
  intro ha
  cases ha with
  | own e => exact (h _ _ (mem_mid e)).1 rfl
  | called e => exact (h _ _ (mem_mid e)).2 rfl

theorem covered_nil {i : Nat} : ¬ Covered ([] : Trace V) i := covered_fresh (fun _ _ h => by simp at h)

theorem covered_cons {p : Nat} {l : Lab V} {t : Trace V} {i : Nat} :
    Covered ((p, l) :: t) i ↔
      (i = p ∧ l.cover = some true) ∨ (l = .spawn i ∧ Covered t p) ∨ (Covered t i ∧ ¬ (i = p ∧ l.cover ≠ none)) := by
  have old : ∀ {t3 : Trace V}, (∀ l', (i, l') ∈ (p, l) :: t3 → l'.cover = none) →
      (∀ l', (i, l') ∈ t3 → l'.cover = none) ∧ ¬ (i = p ∧ l.cover ≠ none) :=
    fun h => ⟨fun l' hl => h l' (List.mem_cons_of_mem _ hl), fun ⟨e, hn⟩ => hn (h l (by rw [e]; exact List.mem_cons_self))⟩
  have new : ∀ {t3 : Trace V}, (∀ l', (i, l') ∈ t3 → l'.cover = none) → ¬ (i = p ∧ l.cover ≠ none) →
      ∀ l', (i, l') ∈ (p, l) :: t3 → l'.cover = none := by
    intro t3 h1 h2 l' hl
    rcases List.mem_cons.1 hl with hl | hl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
      exact Classical.not_not.1 (fun hn => h2 ⟨rfl, hn⟩)
    · exact h1 l' hl
  constructor
  · intro h
    cases h with
    | own h hg hz =>
      rcases split_cons.1 h with ⟨_, h', _⟩ | ⟨t3, rfl, e⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        exact .inl ⟨h1, h2 ▸ hg⟩
      · exact .inr (.inr ⟨.own e hg (old hz).1, (old hz).2⟩)
    | called h hz ha =>
      rcases split_cons.1 h with ⟨_, h', rfl⟩ | ⟨t3, rfl, e⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
        exact .inr (.inl ⟨h2.symm, h1 ▸ ha⟩)
      · exact .inr (.inr ⟨.called e (old hz).1 ha, (old hz).2⟩)
  · rintro (⟨rfl, hg⟩ | ⟨rfl, h⟩ | ⟨h, hn⟩)
    · exact .own (t2 := []) rfl hg (by simp)
    · exact .called (t2 := []) rfl (by simp) h
    · cases h with
      | own h hg hz => exact .own (t2 := (p, l) :: _) (by rw [h]; rfl) hg (new hz hn)
      | called h hz ha => exact .called (t2 := (p, l) :: _) (by rw [h]; rfl) (new hz hn) ha

/-- Code that follows a covered await up to the next one has passed a covered await
  (async.warn.reactivity-loss-ignore). -/
theorem Covered.past {t : Trace V} {i : Nat} (h : Covered t i) : InCodeAfter Lab.isIgnored t i := by
  induction h with
  | own h hg _ =>
    refine .own h ?_ (.inl rfl)
    revert hg
    generalize ‹Lab V› = l
    cases l with
    | aw m r => cases m <;> simp [Lab.cover, Lab.isIgnored]
    | mark b => cases b with
      | body => simp [Lab.cover]
      | iter m => cases m <;> simp [Lab.cover, Lab.isIgnored]
    | _ => simp [Lab.cover]
  | called h _ _ ih => exact .called h ih

theorem calledInBody_fresh {t : Trace V} {i : Nat} (h : Fresh t i) : ¬ CalledInBody t i :=
  fun ⟨_, _, _, e, _⟩ => (h _ _ (mem_mid e)).2 rfl

theorem ownBody_nil {i : Nat} : ¬ OwnBody ([] : Trace V) i := fun ⟨_, _, h, _⟩ => split_nil h

theorem calledInBody_nil {i : Nat} : ¬ CalledInBody ([] : Trace V) i := fun ⟨_, _, _, h, _⟩ => split_nil h

theorem ownBody_cons {p : Nat} {l : Lab V} {t : Trace V} {i : Nat} :
    OwnBody ((p, l) :: t) i ↔ (i = p ∧ l.isBody = true) ∨ (OwnBody t i ∧ ¬ (i = p ∧ l.isIter = true)) := by
  constructor
  · rintro ⟨t2, t1, h, hi⟩
    rcases split_cons.1 h with ⟨_, h', _⟩ | ⟨t3, rfl, e⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      exact .inl ⟨h1, h2 ▸ rfl⟩
    · refine .inr ⟨⟨t3, t1, e, fun l hl => hi l (List.mem_cons_of_mem _ hl)⟩, ?_⟩
      rintro ⟨rfl, hl⟩
      rw [hi l List.mem_cons_self] at hl; simp at hl
  · rintro (⟨rfl, hl⟩ | ⟨⟨t2, t1, rfl, hi⟩, hn⟩)
    · cases l with
      | mark b => cases b <;> first | exact ⟨[], t, rfl, by simp⟩ | simp [Lab.isBody] at hl
      | _ => simp [Lab.isBody] at hl
    · refine ⟨(p, l) :: t2, t1, rfl, fun l' hl => ?_⟩
      rcases List.mem_cons.1 hl with hl | hl
      · simp only [Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        cases hx : l'.isIter with
        | false => rfl
        | true => exact absurd ⟨rfl, hx⟩ hn
      · exact hi l' hl

theorem calledInBody_cons {p : Nat} {l : Lab V} {t : Trace V} {i : Nat} :
    CalledInBody ((p, l) :: t) i ↔ (l = .spawn i ∧ InLoopBody t p) ∨ CalledInBody t i := by
  constructor
  · rintro ⟨t2, q, t1, h, hb⟩
    rcases split_cons.1 h with ⟨_, h', rfl⟩ | ⟨t3, _, h⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      exact .inl ⟨h2.symm, h1 ▸ hb⟩
    · exact .inr ⟨t3, q, t1, h, hb⟩
  · rintro (⟨rfl, h⟩ | ⟨t2, q, t1, rfl, h⟩)
    · exact ⟨[], p, t, rfl, h⟩
    · exact ⟨(p, l) :: t2, q, t1, rfl, h⟩

theorem inLoopBody_iff {t : Trace V} {i : Nat} : InLoopBody t i ↔ OwnBody t i ∨ CalledInBody t i := by
  constructor
  · intro h
    cases h with
    | own h => exact .inl h
    | called e h => exact .inr ⟨_, _, _, e, h⟩
  · rintro (h | ⟨_, _, _, e, h⟩)
    · exact .own h
    · exact .called e h

/-! ## The activations -/

/-- The activation of thread `i` after a trace (sec-async-dependency-tracking). -/
def level : Trace V → Nat → Act
  | [], _ => {}
  | (p, .spawn j) :: t, i => if i = j then (level t p).callee else level t i
  | (p, l) :: t, i => if i = p then (level t i).after i l else level t i

theorem level_other {p : Nat} {l : Lab V} (h : ∀ j, l ≠ .spawn j) (t : Trace V) (i : Nat) :
    level ((p, l) :: t) i = if i = p then (level t i).after i l else level t i := by
  cases l <;> first | exact absurd rfl (h _) | rfl

theorem numbered_cons {p : Nat} {l : Lab V} {t : Trace V} :
    Numbered ((p, l) :: t) ↔ (∀ j, l = .spawn j → j ≠ 0 ∧ p ≠ j ∧ Fresh t j) ∧ Numbered t := all_cons _ _ _

/-- A flag that only labels of the thread set (sec-async-dependency-tracking). -/
theorem flag_iff {zero : Bool} {good : Lab V → Bool} {f : Act → Bool} (hs : ∀ j, good (.spawn j) = false)
    (h0 : f {} = false) (h1 : ∀ a : Act, f a.callee = f a)
    (h2 : ∀ (a : Act) (i : Nat) (l : Lab V), f (a.after i l) = (f a || (good l && (zero || decide (i ≠ 0))))) :
    ∀ {t : Trace V}, Numbered t → ∀ i, f (level t i) = true ↔ After zero good t i
  | [], _, i => by simp [level, h0, after_nil]
  | (p, l) :: t, hn, i => by
    obtain ⟨hl, hn⟩ := numbered_cons.1 hn
    have ih := flag_iff hs h0 h1 h2 hn
    rw [after_cons]
    by_cases h : ∃ j, l = .spawn j
    · obtain ⟨j, rfl⟩ := h
      simp only [level, hs, Bool.false_eq_true, false_and, and_false, false_or, Lab.spawn.injEq]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, h1, ih, true_and, after_fresh (hl _ rfl).2.2, or_false]
      · simp only [hij, ↓reduceIte, ih, Ne.symm hij, false_and, false_or]
    · have h : ∀ j, l ≠ .spawn j := fun j hj => h ⟨j, hj⟩
      simp only [level_other h, h, false_and, false_or]
      by_cases hip : i = p
      · subst hip
        simp only [↓reduceIte, h2, Bool.or_eq_true, ih, Bool.and_eq_true, decide_eq_true_eq, true_and]
        exact or_comm
      · simp only [hip, ↓reduceIte, ih, false_and, false_or]

/-- The context is lost exactly in an async function after one of its awaits, or in what such a function
  calls then (async.expr.function-not-restored). -/
theorem level_lost {t : Trace V} (h : Numbered t) (i : Nat) : (level t i).lost = true ↔ InFunctionAfter Lab.isAw t i :=
  flag_iff (f := Act.lost) (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ _ => by simp [Act.after]) h i

theorem level_wat {t : Trace V} (h : Numbered t) (i : Nat) : (level t i).wat = true ↔ InFunctionAfter Lab.isWatched t i :=
  flag_iff (f := Act.wat) (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ _ => by simp [Act.after]) h i

theorem level_past {t : Trace V} (h : Numbered t) (i : Nat) : (level t i).past = true ↔ InCodeAfter Lab.isIgnored t i :=
  flag_iff (f := Act.past) (fun _ => rfl) rfl (fun _ => rfl) (fun _ _ _ => by simp [Act.after]) h i

/-- The last covering label (async.warn.reactivity-loss-ignore). -/
theorem level_ign : ∀ {t : Trace V}, Numbered t → ∀ i, (level t i).ign = true ↔ Covered t i
  | [], _, i => by simp [level, covered_nil]
  | (p, l) :: t, hn, i => by
    obtain ⟨hl, hn⟩ := numbered_cons.1 hn
    have ih := level_ign hn
    rw [covered_cons]
    by_cases h : ∃ j, l = .spawn j
    · obtain ⟨j, rfl⟩ := h
      simp only [level, Lab.spawn.injEq, Lab.cover, reduceCtorEq, and_false, false_or, ne_eq, not_true_eq_false, not_false_eq_true,
        and_true]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Act.callee, ih, true_and, covered_fresh (hl _ rfl).2.2, or_false]
      · simp only [hij, ↓reduceIte, ih, Ne.symm hij, false_and, false_or]
    · have h : ∀ j, l ≠ .spawn j := fun j hj => h ⟨j, hj⟩
      simp only [level_other h, h, false_and, false_or]
      by_cases hip : i = p
      · subst hip
        cases hc : l.cover with
        | none => simp [Act.after, hc, ih]
        | some b => simp [Act.after, hc]
      · simp only [hip, ↓reduceIte, ih, false_and, false_or, not_false_eq_true, and_true]

/-- The flags of loop bodies (sec-annex-e-async). -/
theorem level_body : ∀ {t : Trace V}, Numbered t → ∀ i, ((level t i).body = true ↔ OwnBody t i) ∧
    ((level t i).outer = true ↔ CalledInBody t i)
  | [], _, i => by simp [level, ownBody_nil, calledInBody_nil]
  | (p, l) :: t, hn, i => by
    obtain ⟨hl, hn⟩ := numbered_cons.1 hn
    have ih := level_body hn
    rw [ownBody_cons, calledInBody_cons]
    by_cases h : ∃ j, l = .spawn j
    · obtain ⟨j, rfl⟩ := h
      simp only [level, Lab.spawn.injEq, Lab.isBody, Lab.isIter, Bool.false_eq_true, and_false, false_or, not_false_eq_true,
        and_true]
      by_cases hij : i = j
      · subst hij
        have hf := (hl _ rfl).2.2
        simp only [↓reduceIte, Act.callee, Bool.false_eq_true, ownBody_fresh hf, Bool.or_eq_true, (ih p).1, (ih p).2,
          inLoopBody_iff, true_and, calledInBody_fresh hf, or_false]
      · simp only [hij, ↓reduceIte, ih, Ne.symm hij, false_and, false_or, and_self]
    · have h : ∀ j, l ≠ .spawn j := fun j hj => h ⟨j, hj⟩
      simp only [level_other h, h, false_and, false_or]
      by_cases hip : i = p
      · subst hip
        simp only [↓reduceIte, Act.after, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', (ih i).1, (ih i).2, true_and,
          Bool.not_eq_true, and_self]
      · simp only [hip, ↓reduceIte, ih, false_and, false_or, not_false_eq_true, and_true, and_self]

theorem level_loop {t : Trace V} (h : Numbered t) (i : Nat) :
    ((level t i).body || (level t i).outer) = true ↔ InLoopBody t i := by
  rw [Bool.or_eq_true, (level_body h i).1, (level_body h i).2, inLoopBody_iff]

end SvelteAsync.Full.Pkg08Async04
