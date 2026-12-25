/-
  Annex D.1, package 05-derived-effects-06: the values that teardowns see in a flush, stated on
  the history of its writes (effect.teardown.values, effect.teardown.write).

  A flush has a history in parts (`Phase`): the traversals, and the user effects of each batch. For
  every read of a teardown in it, `teardown_values` gives the value in terms of the writes that come
  before the read in the history and of the values that the sources had before the writes that
  caused the flush; `teardown_write` says that a value written by a teardown is what every later
  teardown reads and what the source holds after the flush, while nothing else writes the source.

  Clause references: sec-teardown-view, sec-teardownvalue, sec-teardownwrite, sec-processbatch,
  sec-flushbatch, reactivity.inv.teardown-view.
-/
import SvelteReactivity.Pkg05DerivedEffects06Log

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity
open SvelteReactivity.TView (VSame tdw PI VInv OInv Path)

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Histories -/

/-- The last write to source `i` in a history: whether a teardown made it, and the value. -/
def lastW : List (HE V) → Nat → Option (Bool × V)
  | [], _ => none
  | .rd _ _ :: l, i => lastW l i
  | .tw j v :: l, i => match lastW l i with
    | some x => some x
    | none => if i = j then some (true, v) else none
  | .uw j v :: l, i => match lastW l i with
    | some x => some x
    | none => if i = j then some (false, v) else none

theorem lastW_append : ∀ (l1 l2 : List (HE V)) (i : Nat),
    lastW (l1 ++ l2) i = match lastW l2 i with | some x => some x | none => lastW l1 i
  | [], l2, i => by simp only [List.nil_append, lastW]; cases lastW l2 i <;> rfl
  | .rd _ _ :: l1, l2, i => by simp only [List.cons_append, lastW]; exact lastW_append l1 l2 i
  | .tw j v :: l1, l2, i => by
    simp only [List.cons_append, lastW, lastW_append l1 l2 i]; cases lastW l2 i <;> rfl
  | .uw j v :: l1, l2, i => by
    simp only [List.cons_append, lastW, lastW_append l1 l2 i]; cases lastW l2 i <;> rfl

/-- The values of the sources after a history that starts from the values `c`. -/
def after (c : Nat → V) (l : List (HE V)) (i : Nat) : V :=
  match lastW l i with
  | some x => x.2
  | none => c i

/-- What a teardown sees of source `i` when the history since the batch started is `l`: the value
  written by the last write, if a teardown made it; otherwise the value `a` that the source had
  before the writes of the batch (effect.teardown.values, first sentence and first exception). -/
def seenBefore (a : Nat → V) (l : List (HE V)) (i : Nat) : V :=
  match lastW l i with
  | some (true, v) => v
  | _ => a i

/-- What a teardown sees while the user effects of a batch run, when `l` is the history of the
  batch before they started, `b` the values when they started and `l'` the history since: the value
  written by the last write since, if a teardown made it; the value `b` of a source that a user
  effect has written since (second exception of effect.teardown.values); otherwise as before. -/
def seenDuring (a b : Nat → V) (l l' : List (HE V)) (i : Nat) : V :=
  match lastW l' i with
  | some (true, v) => v
  | some (false, _) => b i
  | none => seenBefore a l i

section
variable (g : Graph V) (Q : St V → List Nat)

/-- The value of a signal for given values of the sources: that of the source, or the result of the
  derived computed from them (sec-teardownvalue). -/
def valueOf (f : Nat → V) (s : Sig) : V := trueVal g ⟨f, fun _ => 0⟩ s

/-- The meaning of a signal depends on the values of the sources only, not on their versions. -/
theorem trueVal_vals {x y : Src V} (h : x.val = y.val) (s : Sig) : trueVal g x s = trueVal g y s := by
  have hd : ∀ j, trueDer g x j = trueDer g y j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rw [trueDer, trueDer]
      congr 1
      funext s
      cases s with
      | src i => exact congrFun h i
      | der m =>
        dsimp only
        split
        · exact ih m (by assumption)
        · rfl
  cases s with
  | src i => exact congrFun h i
  | der j => exact hd j

/-- Every read of a teardown in the history `l` returned the value that `f`, given the part of the
  history before the read, says. -/
def ReadsAs (f : List (HE V) → Nat → V) (l : List (HE V)) : Prop :=
  ∀ A s v B, l = A ++ .rd s v :: B → v = valueOf g (f A) s

/-! ### The invariant along a history -/

/-- The sources that a teardown wrote last. -/
def tdLast (l : List (HE V)) (i : Nat) : Bool :=
  match lastW l i with
  | some (b, _) => b
  | none => false

theorem lastW_snoc_rd (l : List (HE V)) (s : Sig) (v : V) (i : Nat) : lastW (l ++ [.rd s v]) i = lastW l i := by
  rw [lastW_append]; simp [lastW]

theorem lastW_snoc_tw (l : List (HE V)) (j : Nat) (v : V) (i : Nat) :
    lastW (l ++ [.tw j v]) i = if i = j then some (true, v) else lastW l i := by
  rw [lastW_append]; simp only [lastW]; split <;> simp_all

theorem lastW_snoc_uw (l : List (HE V)) (j : Nat) (v : V) (i : Nat) :
    lastW (l ++ [.uw j v]) i = if i = j then some (false, v) else lastW l i := by
  rw [lastW_append]; simp only [lastW]; split <;> simp_all

/-- What the machine keeps of a history `l` that started with the values `c`: the invariant of the
  teardown view (`VInv`), the values of the sources, and which sources [[Previous]] records. -/
structure HInv (a : Nat → V) (p0 : Nat → Option (V × Nat)) (Wo : Nat → Bool) (a' c : Nat → V)
    (W0 : Nat → Bool) (l : List (HE V)) (st : St V) : Prop where
  view : VInv a p0 Wo a' (fun i => match lastW l i with | some (b, _) => b | none => W0 i) st
  val : st.src.val = after c l

theorem HInv.steps {a a' c : Nat → V} {p0 : Nat → Option (V × Nat)} {Wo W0 : Nat → Bool} {st st' : St V}
    {l : List (HE V)} (h : HRun g st l st') : ∀ (l0 : List (HE V)), HInv a p0 Wo a' c W0 l0 st →
    HInv a p0 Wo a' c W0 (l0 ++ l) st' ∧
    ∀ A s v B, l = A ++ .rd s v :: B →
      ∃ st1, HInv a p0 Wo a' c W0 (l0 ++ A) st1 ∧ HRun g st A st1 ∧ v = viewVal g st1 s := by
  induction h with
  | nil st => intro l0 h; exact ⟨by simpa using h, fun A s v B e => by simp at e⟩
  | @frame x y z l hv _ ih =>
    intro l0 h
    have h1 : HInv a p0 Wo a' c W0 l0 y :=
      ⟨VInv.step g (.frame x y _ hv) h.view, by rw [hv.1]; exact h.val⟩
    obtain ⟨i1, i2⟩ := ih l0 h1
    refine ⟨i1, fun A s v B e => ?_⟩
    obtain ⟨st1, j1, j2, j3⟩ := i2 A s v B e
    exact ⟨st1, j1, .frame hv j2, j3⟩
  | @rd x z l s0 _ ih =>
    intro l0 h
    have h1 : HInv a p0 Wo a' c W0 (l0 ++ [.rd s0 (viewVal g x s0)]) x := by
      refine ⟨?_, ?_⟩
      · simp only [lastW_snoc_rd]; exact h.view
      · funext i; simp only [after, lastW_snoc_rd]; exact congrFun h.val i
    obtain ⟨i1, i2⟩ := ih _ h1
    refine ⟨by simpa using i1, fun A s v B e => ?_⟩
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, HE.rd.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, _⟩ := e
      exact ⟨x, by simpa using h, .nil x, rfl⟩
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨st1, j1, j2, j3⟩ := i2 A s v B e
      exact ⟨st1, by simpa using j1, .rd s0 j2, j3⟩
  | @tw x z l i0 v0 _ ih =>
    intro l0 h
    have h1 : HInv a p0 Wo a' c W0 (l0 ++ [.tw i0 ((tdw g x i0 v0).src.val i0)]) (tdw g x i0 v0) := by
      refine ⟨?_, ?_⟩
      · have := VInv.step g (.td x _ i0 v0) h.view
        refine cast ?_ this
        congr 1
        funext i
        rw [lastW_snoc_tw]
        by_cases hi : i = i0
        · subst hi; simp
        · simp [hi, fset_ne _ _ hi]
      · funext i
        simp only [after, lastW_snoc_tw]
        by_cases hi : i = i0
        · subst hi; simp
        · simp only [hi, ite_false]
          have hx : (tdw g x i0 v0).src.val i = x.src.val i := by
            show (set g x i0 v0).src.val i = _
            by_cases he : g.srcEquals i0 v0 (x.src.val i0) = true
            · rw [set_eq_self g x i0 v0 he]
            · rw [(TView.set_fields g x i0 v0 he).1, fset_ne _ _ hi]
          rw [hx]; exact congrFun h.val i
    obtain ⟨i1, i2⟩ := ih _ h1
    refine ⟨by simpa using i1, fun A s v B e => ?_⟩
    cases A with
    | nil => simp at e
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨st1, j1, j2, j3⟩ := i2 A s v B e
      exact ⟨st1, by simpa using j1, .tw i0 v0 j2, j3⟩
  | @uw x z l i0 v0 hv _ ih =>
    intro l0 h
    have h1 : HInv a p0 Wo a' c W0 (l0 ++ [.uw i0 v0]) (set g x i0 v0) := by
      refine ⟨?_, ?_⟩
      · have := VInv.step g (.user x _ i0 v0) h.view
        simp only [ite_eq_right hv] at this
        refine cast ?_ this
        congr 1
        funext i
        rw [lastW_snoc_uw]
        by_cases hi : i = i0
        · subst hi; simp
        · simp [hi, fset_ne _ _ hi]
      · funext i
        simp only [after, lastW_snoc_uw]
        rw [(TView.set_fields g x i0 v0 hv).1]
        by_cases hi : i = i0
        · subst hi; simp
        · simp only [hi, ite_false]; rw [fset_ne _ _ hi]; exact congrFun h.val i
    obtain ⟨i1, i2⟩ := ih _ h1
    refine ⟨by simpa using i1, fun A s v B e => ?_⟩
    cases A with
    | nil => simp at e
    | cons y A =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨st1, j1, j2, j3⟩ := i2 A s v B e
      exact ⟨st1, by simpa using j1, .uw i0 v0 hv j2, j3⟩

theorem HRun.val {st st' : St V} {l : List (HE V)} (h : HRun g st l st') :
    ∀ (c : Nat → V) (l0 : List (HE V)), st.src.val = after c l0 → st'.src.val = after c (l0 ++ l) := by
  induction h with
  | nil => intro c l0 h; simpa using h
  | frame hv _ ih => intro c l0 h; exact ih c l0 (by rw [hv.1]; exact h)
  | @rd x z l s0 _ ih =>
    intro c l0 h
    have := ih c (l0 ++ [.rd s0 (viewVal g x s0)]) (by rw [h]; funext i; simp only [after, lastW_snoc_rd])
    simpa using this
  | @tw x z l i0 v0 _ ih =>
    intro c l0 h
    have := ih c (l0 ++ [.tw i0 ((tdw g x i0 v0).src.val i0)]) (by
      funext i
      simp only [after, lastW_snoc_tw]
      by_cases hi : i = i0
      · subst hi; simp
      · simp only [hi, ite_false]
        have hx : (tdw g x i0 v0).src.val i = x.src.val i := by
          show (set g x i0 v0).src.val i = _
          by_cases he : g.srcEquals i0 v0 (x.src.val i0) = true
          · rw [set_eq_self g x i0 v0 he]
          · rw [(TView.set_fields g x i0 v0 he).1, fset_ne _ _ hi]
        rw [hx]; exact congrFun h i)
    simpa using this
  | @uw x z l i0 v0 hv _ ih =>
    intro c l0 h
    have := ih c (l0 ++ [.uw i0 v0]) (by
      funext i
      simp only [after, lastW_snoc_uw]
      rw [(TView.set_fields g x i0 v0 hv).1]
      by_cases hi : i = i0
      · subst hi; simp
      · simp only [hi, ite_false]; rw [fset_ne _ _ hi]; exact congrFun h i)
    simpa using this

/-- [[Previous]] of the current batch has an entry exactly for the sources with a changing write
  since the batch started, up to writes of teardowns that changed nothing. -/
theorem HRun.prev {st st' : St V} {l : List (HE V)} (h : HRun g st l st') (i : Nat) :
    (lastW l i = none → st'.prev i = st.prev i) ∧ (st.prev i ≠ none → st'.prev i ≠ none) ∧
    ((∃ v, lastW l i = some (false, v)) → st'.prev i ≠ none) := by
  have hset : ∀ (x : St V) (j : Nat) (v : V), (i ≠ j → (set g x j v).prev i = x.prev i) ∧
      (x.prev i ≠ none → (set g x j v).prev i ≠ none) := by
    intro x j v
    by_cases he : g.srcEquals j v (x.src.val j) = true
    · rw [set_eq_self g x j v he]; exact ⟨fun _ => rfl, id⟩
    · rw [(TView.set_fields g x j v he).2.1]
      constructor
      · intro hij; rw [TView.recPrev_apply]; simp [hij]
      · intro hp; rw [TView.recPrev_apply]; split
        · simp
        · exact hp
  induction h with
  | nil => exact ⟨fun _ => rfl, id, fun ⟨v, h⟩ => by simp [lastW] at h⟩
  | frame hv _ ih => rw [← hv.2.1]; exact ih
  | rd s _ ih => exact ih
  | @tw x z l j v _ ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨d, e⟩ := hset x j v
    refine ⟨fun h => ?_, fun h => b (e h), fun ⟨w, h⟩ => ?_⟩
    · simp only [lastW] at h
      cases hl : lastW l i with
      | some y => rw [hl] at h; cases h
      | none =>
        rw [hl] at h
        by_cases hij : i = j
        · simp [hij] at h
        · exact (a hl).trans (d hij)
    · simp only [lastW] at h
      cases hl : lastW l i with
      | some y => rw [hl] at h; exact c ⟨w, by rw [hl]; exact h⟩
      | none =>
        rw [hl] at h
        dsimp only at h
        split at h <;> simp at h
  | @uw x z l j v hv _ ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨d, e⟩ := hset x j v
    refine ⟨fun h => ?_, fun h => b (e h), fun ⟨w, h⟩ => ?_⟩
    · simp only [lastW] at h
      cases hl : lastW l i with
      | some y => rw [hl] at h; cases h
      | none =>
        rw [hl] at h
        by_cases hij : i = j
        · simp [hij] at h
        · exact (a hl).trans (d hij)
    · simp only [lastW] at h
      cases hl : lastW l i with
      | some y => rw [hl] at h; exact c ⟨w, by rw [hl]; exact h⟩
      | none =>
        rw [hl] at h
        by_cases hij : i = j
        · refine b ?_
          rw [(TView.set_fields g x j v hv).2.1, hij]
          exact TView.recPrev_self x j
        · simp [hij] at h

/-! ### The reads of a traversal and of a commit -/

/-- The invariant at a state of the traversals of a batch with the anchor `a`: `l` is the history
  since the batch started, from the values `c`. -/
def TH (a c : Nat → V) (l : List (HE V)) (st : St V) : Prop :=
  HInv a (fun _ => none) (fun _ => false) a c (fun _ => false) l st

theorem valueOf_view (st : St V) (f : Nat → V) (h : ∀ i, viewSrc st i = f i) (s : Sig) :
    viewVal g st s = valueOf g f s := by
  have : viewSrc st = f := funext h
  unfold viewVal valueOf
  rw [this]
  exact trueVal_vals g (x := ⟨f, st.src.ver⟩) (y := ⟨f, fun _ => 0⟩) rfl s

theorem trav_reads {a c : Nat → V} {l h : List (HE V)} {st st' : St V} (hi : TH a c l st)
    (hr : HRun g st h st') : TH a c (l ++ h) st' ∧ ReadsAs g (fun A => seenBefore a (l ++ A)) h := by
  obtain ⟨h1, h2⟩ := HInv.steps g hr l hi
  refine ⟨h1, fun A s v B e => ?_⟩
  obtain ⟨st1, j1, _, j3⟩ := h2 A s v B e
  rw [j3]
  refine valueOf_view g st1 _ (fun i => ?_) s
  rw [VInv.view j1.view i, j1.val]
  unfold seenBefore after
  cases hl : lastW (l ++ A) i with
  | none => simp [hl]
  | some x => obtain ⟨t, v⟩ := x; cases t <;> simp [hl]

theorem commit_reads {a c : Nat → V} {l h : List (HE V)} {st st' : St V} (hi : TH a c l st)
    (hr : HRun g (TView.commitStart st) h st') :
    TH (after c l) (after c l) h { st' with tview := prune st'.tview st'.prev, held := [], mid := false } ∧
    ReadsAs g (seenDuring a (after c l) l) h := by
  have hv := TView.commit_start (W := fun i => match lastW l i with | some (b, _) => b | none => false)
    (show TView.TInv a _ st from hi.view)
  have h0 : HInv a st.prev (fun i => match lastW l i with | some (b, _) => b | none => false) st.src.val
      st.src.val (fun _ => false) [] (TView.commitStart st) := ⟨by simpa [lastW] using hv, by
    funext i; simp [after, lastW, TView.commitStart]⟩
  obtain ⟨h1, h2⟩ := HInv.steps g hr [] h0
  rw [List.nil_append] at h1
  have hval : st.src.val = after c l := hi.val
  constructor
  · rw [← hval]
    have hc := h1.view
    refine ⟨⟨hc.fl, ⟨hc.pi.1, hc.pi.2⟩, fun i => ?_, fun _ _ he => by simp at he⟩, h1.val⟩
    show prune st'.tview st'.prev i = _
    unfold prune
    rw [hc.tv i]
    generalize (match lastW h i with | some (b, _) => b | none => false) = w
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hp : st'.prev i with
      | none => simp
      | some e => simp
    · simp
  · intro A s v B e
    obtain ⟨st1, j1, j2, j3⟩ := h2 A s v B e
    rw [j3]
    refine valueOf_view g st1 _ (fun i => ?_) s
    rw [VInv.view j1.view i, j1.val, hval]
    obtain ⟨k1, _, k3⟩ := HRun.prev g j2 i
    simp only [List.nil_append]
    unfold seenDuring
    cases hl : lastW A i with
    | some x =>
      obtain ⟨t, w⟩ := x
      cases t
      · have := k3 ⟨w, hl⟩
        simp [this]
      · simp [after, hl]
    | none =>
      have hp1 : st1.prev i = none := by rw [k1 hl]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hp1, true_and]
      unfold seenBefore
      cases hl2 : lastW l i with
      | some x =>
        obtain ⟨t, w⟩ := x
        cases t
        · by_cases hq : (st.prev i).isSome = true
          · simp [hq]
          · have hn : st.prev i = none := by cases h : st.prev i with
              | none => rfl
              | some _ => rw [h] at hq; simp at hq
            simp [hn]
            rw [← hval]; exact hi.view.pi.pnone i hn
        · simp [after, hl2]
      | none =>
        by_cases hq : (st.prev i).isSome = true
        · simp [hq]
        · have hn : st.prev i = none := by cases h : st.prev i with
            | none => rfl
            | some _ => rw [h] at hq; simp at hq
          simp [hn]
          rw [← hval]; exact hi.view.pi.pnone i hn

/-! ### The history of a flush -/

/-- `visitC` with its history. -/
def visitCH (g0 : Nat → Nat) (st : St V) (e : Nat) : St V × List (HE V) :=
  if gen st e = g0 e then visitH g st e else (st, [])

theorem visitCH_both (g0 : Nat → Nat) (st : St V) (e : Nat) :
    (visitCH g g0 st e).1 = visitC g g0 st e ∧ HPath g st (visitCH g g0 st e).1 (visitCH g g0 st e).2 := by
  unfold visitCH visitC
  split
  · exact visitH_both g st e
  · exact ⟨rfl, HRun.refl g st⟩

/-- A part of a flush with its history: the traversal of a round (or the teardowns that an error
  boundary calls for the error of the round limit), or the user effects of a batch. -/
inductive Phase (V : Type) where
  | trav (l : List (HE V))
  | commit (l : List (HE V))

/-- The history of a traversal (`pass`). -/
def passW (st : St V) : List (HE V) :=
  (foldLH (visitH g) (travList g) ({ st with sched := [], again := false }, [])).2

theorem passW_hrun (st : St V) : HRun g st (passW g st) (pass g st) := by
  obtain ⟨h1, h2⟩ := visitsH_both g (travList g) { st with sched := [], again := false }
  rw [h1] at h2
  exact HRun.pre g h2 ⟨rfl, rfl, rfl, rfl⟩

/-- The history of the user effects of a batch (`commit`). -/
def commitW (st : St V) : List (HE V) :=
  (foldLH (visitCH g (gen st)) (userRunQ g Q st) (TView.commitStart st, [])).2

theorem commitW_hrun (st : St V) : HRun g (TView.commitStart st) (commitW g Q st)
    ((userRunQ g Q st).foldl (visitC g (gen st)) (TView.commitStart st)) := by
  have h1 := foldLH_fst (visitCH g (gen st)) (visitC g (gen st)) (userRunQ g Q st) (TView.commitStart st, [])
    (fun a x _ => (visitCH_both g (gen st) a x).1)
  have h2 := foldLH_hrun g (visitCH g (gen st)) (TView.commitStart st) (userRunQ g Q st)
    (TView.commitStart st, []) (HRun.refl g _) (fun a x _ => (visitCH_both g (gen st) a x).2)
  rw [h1] at h2
  exact h2

/-- The history of a round (`step`). -/
def stepW (st : St V) : List (Phase V) :=
  if (pass g st).exc = false ∧ (pass g st).again = false then
    [.trav (passW g st), .commit (commitW g Q (pass g st))]
  else [.trav (passW g st)]

/-- The history of the error of the round limit (`raise`): the teardowns that a boundary calls. -/
def raiseW (st : St V) : List (HE V) :=
  match st.sched.getLast? with
  | some e => (invokeBoundaryH g e { st with exc := true }).2
  | none => []

theorem raiseW_hrun (st : St V) : HRun g st (raiseW g st) (raise g st) := by
  unfold raiseW raise
  cases he : st.sched.getLast? with
  | some e =>
    simp only
    obtain ⟨h1, h2⟩ := invokeBoundaryH_both g e { st with exc := true }
    rw [h1] at h2
    exact HRun.pre g h2 ⟨rfl, rfl, rfl, rfl⟩
  | none => exact HRun.ofSame g ⟨rfl, rfl, rfl, rfl⟩

/-- The history of the rounds after the limit (`overLoop`). -/
def overLoopW : Nat → St V → List (Phase V)
  | 0, _ => []
  | k + 1, st => if settled st then [] else
    if (raise g st).exc = true then [.trav (raiseW g st)] else
    .trav (raiseW g st) :: (stepW g Q (raise g st) ++
      if (step g Q (raise g st)).exc = true then [] else overLoopW k (step g Q (raise g st)))

/-- The history of the rounds of a flush (`flushLoop`). -/
def flushLoopW (k : Nat) : Nat → St V → List (Phase V)
  | 0, st => overLoopW g Q k st
  | n + 1, st => if settled st then [] else
    stepW g Q st ++ if (step g Q st).exc = true then [] else flushLoopW k n (step g Q st)

/-- The history of a flush (`flush`), in parts. -/
def flushW (n k : Nat) (st : St V) : List (Phase V) := flushLoopW g Q k n (flushStart st)

/-- **What the teardowns of a flush see** (effect.teardown.values), as a condition on its history.
  `a` are the values that the sources had before the writes of the batch being processed, `c` those
  from which its history `l` starts. In a traversal, a teardown sees `seenBefore`; while the user
  effects run, `seenDuring`; then the next batch is processed, whose history starts with that of
  the user effects and whose writes were made after the values `after c l`: the writes of the round
  that is over are not undone. -/
def Sees : (a c : Nat → V) → List (HE V) → List (Phase V) → Prop
  | _, _, _, [] => True
  | a, c, l, .trav h :: ps => ReadsAs g (fun A => seenBefore a (l ++ A)) h ∧ Sees a c (l ++ h) ps
  | a, c, l, .commit h :: ps =>
    ReadsAs g (seenDuring a (after c l) l) h ∧ Sees (after c l) (after c l) h ps

/-- The invariant at the end of some parts. -/
def EndsAs (a c : Nat → V) : List (HE V) → List (Phase V) → St V → Prop
  | l, [], st => TH a c l st
  | l, .trav h :: ps, st => EndsAs a c (l ++ h) ps st
  | l, .commit h :: ps, st => EndsAs (after c l) (after c l) h ps st

theorem Sees.append : ∀ (ps qs : List (Phase V)) (a c : Nat → V) (l : List (HE V)) (st : St V),
    Sees g a c l ps → EndsAs a c l ps st →
    (∀ a c l, TH a c l st → Sees g a c l qs) → Sees g a c l (ps ++ qs)
  | [], _, _, _, _, _, _, he, h => h _ _ _ he
  | .trav _ :: ps, qs, a, c, _, st, hs, he, hq => ⟨hs.1, Sees.append ps qs a c _ st hs.2 he hq⟩
  | .commit _ :: ps, qs, _, _, _, st, hs, he, hq => ⟨hs.1, Sees.append ps qs _ _ _ st hs.2 he hq⟩

include g in
theorem TH.same {a c : Nat → V} {l : List (HE V)} {st st' : St V} (h : TH a c l st) (hv : VSame st st') :
    TH a c l st' := by
  have := (HInv.steps g (HRun.ofSame g hv) l h).1
  rw [List.append_nil] at this
  exact this

theorem stepW_sees {a c : Nat → V} {l : List (HE V)} {st : St V} (h : TH a c l st) :
    Sees g a c l (stepW g Q st) ∧ EndsAs a c l (stepW g Q st) (step g Q st) := by
  obtain ⟨h1, h2⟩ := trav_reads g h (passW_hrun g st)
  unfold stepW step
  by_cases hc : (pass g st).exc = false ∧ (pass g st).again = false
  · obtain ⟨h3, h4⟩ := commit_reads g h1 (commitW_hrun g Q (pass g st))
    rw [ite_eq_left hc]
    simp only [hc.1, hc.2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨h2, h4, trivial⟩, h3⟩
  · rw [ite_eq_right hc]
    refine ⟨⟨h2, trivial⟩, ?_⟩
    show TH a c (l ++ passW g st) _
    dsimp only
    split
    · exact h1
    · split
      · exact TH.same g h1 ⟨rfl, rfl, rfl, rfl⟩
      · rename_i a b; exact absurd ⟨by simpa using a, by simpa using b⟩ hc

theorem overLoopW_sees : ∀ (k : Nat) (a c : Nat → V) (l : List (HE V)) (st : St V), TH a c l st →
    Sees g a c l (overLoopW g Q k st)
  | 0, _, _, _, _, _ => trivial
  | k + 1, a, c, l, st, h => by
    obtain ⟨h1, h2⟩ := trav_reads g h (raiseW_hrun g st)
    unfold overLoopW
    split
    · trivial
    · split
      · exact ⟨h2, trivial⟩
      · obtain ⟨h3, h4⟩ := stepW_sees g Q h1
        refine ⟨h2, Sees.append g _ _ _ _ _ _ h3 h4 (fun a c l h => ?_)⟩
        split
        · trivial
        · exact overLoopW_sees k a c l _ h

theorem flushLoopW_sees (k : Nat) : ∀ (n : Nat) (a c : Nat → V) (l : List (HE V)) (st : St V), TH a c l st →
    Sees g a c l (flushLoopW g Q k n st)
  | 0, a, c, l, st, h => overLoopW_sees g Q k a c l st h
  | n + 1, a, c, l, st, h => by
    unfold flushLoopW
    split
    · trivial
    · obtain ⟨h3, h4⟩ := stepW_sees g Q h
      refine Sees.append g _ _ _ _ _ _ h3 h4 (fun a c l h => ?_)
      split
      · trivial
      · exact flushLoopW_sees k n a c l _ h

/-! ### The values before the writes that caused the flush -/

/-- The reachable states (`Reach`) with the values `a` that the sources had when the pending batch
  started, that is before any write made since the last flush. -/
inductive Anchor : St V → (Nat → V) → Prop
  | init (vals : Nat → V) : Anchor (init g vals) vals
  | set {st : St V} {a : Nat → V} (i : Nat) (v : V) : Anchor st a → Anchor (set g st i v) a
  | get {st : St V} {a : Nat → V} (s : Sig) : Anchor st a →
      Anchor { st with ds := (SvelteReactivity.get g st.src s st.ds).1 } a
  | flush {st : St V} {a : Nat → V} (Q : St V → List Nat) (n k : Nat) : Anchor st a →
      Anchor (flush g Q n k st).state (flush g Q n k st).state.src.val
  | destroy {st : St V} {a : Nat → V} (e : Nat) : Anchor st a → Anchor (destroyTop g e st) a
  | createTop {st : St V} {a : Nat → V} (e : Nat) : Anchor st a → Anchor (createTop g e st) a
  | pause {st : St V} {a : Nat → V} (e : Nat) : Anchor st a → Anchor (pause g e st) a
  | resume {st : St V} {a : Nat → V} (e : Nat) : Anchor st a → Anchor (resume g e st) a
  | suspend {st : St V} {a : Nat → V} (e : Nat) : Anchor st a → Anchor (suspend g e st) a
  | resumeOwned {st : St V} {a : Nat → V} (e : Nat) : Anchor st a → Anchor (resumeOwned g e st) a

/-- Every reachable state has these values. -/
theorem reach_anchor {st : St V} (h : Reach g st) : ∃ a, Anchor g st a := by
  induction h with
  | init vals => exact ⟨vals, .init vals⟩
  | set i v _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .set i v h⟩
  | get s _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .get s h⟩
  | flush Q n k _ ih => obtain ⟨a, h⟩ := ih; exact ⟨_, .flush Q n k h⟩
  | destroy e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .destroy e h⟩
  | createTop e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .createTop e h⟩
  | pause e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .pause e h⟩
  | resume e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .resume e h⟩
  | suspend e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .suspend e h⟩
  | resumeOwned e _ ih => obtain ⟨a, h⟩ := ih; exact ⟨a, .resumeOwned e h⟩

theorem Anchor.inv {st : St V} {a : Nat → V} (h : Anchor g st a) : OInv a st := by
  induction h with
  | init vals => exact ⟨rfl, fun _ _ => rfl, fun _ _ hj => by simp [SvelteReactivity.init] at hj⟩
  | set i v _ ih => exact OInv.path g (Path.set g _ i v) ih
  | get s _ ih => exact OInv.path g (Path.frame g (by exact ⟨rfl, rfl, rfl, rfl⟩)) ih
  | @flush st a Q n k _ _ =>
    obtain ⟨s, _, ⟨h1, _⟩ | h1⟩ := flush_state g Q n k st <;> rw [h1] <;>
      exact ⟨rfl, fun _ _ => rfl, fun _ _ hj => by simp [flushEnd, flushDrop] at hj⟩
  | destroy e _ ih => exact OInv.path g (TView.destroyTop_path g e _) ih
  | createTop e _ ih => exact OInv.path g (TView.createTop_path g e _) ih
  | pause e _ ih => exact OInv.path g (TView.pause_path g e _) ih
  | resume e _ ih => exact OInv.path g (TView.resume_path g e _) ih
  | suspend e _ ih => exact OInv.path g (TView.suspend_path g e _) ih
  | resumeOwned e _ ih => exact OInv.path g (TView.resumeOwned_path g e _) ih

/-- **The values that teardowns see in a flush** (effect.teardown.values,
  reactivity.inv.teardown-view). Let `a` be the values that the sources had before the writes made
  since the last flush. Every read of a teardown in the flush, whatever the effects do and however
  the flush ends, returned the value that `Sees` says: for each source, the value before the writes
  of the batch (`a` for the first one), unless the last write to it is of a teardown (that value),
  or a user effect of the round has written it (its value when the user effects of the round
  started); for a derived, its meaning for these values. -/
theorem teardown_values {st : St V} {a : Nat → V} (h : Anchor g st a) (n k : Nat) :
    Sees g a st.src.val [] (flushW g Q n k st) := by
  have hi := h.inv
  refine flushLoopW_sees g Q k n a st.src.val [] _ ⟨⟨rfl, ⟨hi.2.pnone, hi.2.psome⟩, fun i => ?_, fun _ _ he => by simp at he⟩, ?_⟩
  · simp only [lastW, Bool.false_eq_true, ↓reduceIte, flushStart]
    cases st.prev i <;> simp
  · funext i; simp [after, lastW, flushStart]

/-! ### effect.teardown.write -/

/-- The history of the parts, joined. -/
def hist : List (Phase V) → List (HE V)
  | [] => []
  | .trav l :: ps => l ++ hist ps
  | .commit l :: ps => l ++ hist ps

theorem hist_append : ∀ (ps qs : List (Phase V)), hist (ps ++ qs) = hist ps ++ hist qs
  | [], _ => rfl
  | .trav l :: ps, qs => by simp [hist, hist_append ps qs]
  | .commit l :: ps, qs => by simp [hist, hist_append ps qs]

theorem after_after (c : Nat → V) (l1 l2 : List (HE V)) : after (after c l1) l2 = after c (l1 ++ l2) := by
  funext i; simp only [after, lastW_append]; cases lastW l2 i <;> rfl

theorem stepW_val (st : St V) : (step g Q st).src.val = after st.src.val (hist (stepW g Q st)) := by
  have h1 := HRun.val g (passW_hrun g st) st.src.val [] (by funext i; simp [after, lastW])
  rw [List.nil_append] at h1
  unfold stepW step
  by_cases hc : (pass g st).exc = false ∧ (pass g st).again = false
  · have h2 := HRun.val g (commitW_hrun g Q (pass g st)) st.src.val (passW g st) h1
    rw [ite_eq_left hc]
    simp only [hc.1, hc.2, Bool.false_eq_true, ↓reduceIte, hist, List.append_nil]
    exact h2
  · rw [ite_eq_right hc]
    simp only [hist, List.append_nil]
    split
    · exact h1
    · split
      · exact h1
      · rename_i a b; exact absurd ⟨by simpa using a, by simpa using b⟩ hc

theorem raiseW_val (st : St V) : (raise g st).src.val = after st.src.val (raiseW g st) := by
  have := HRun.val g (raiseW_hrun g st) st.src.val [] (by funext i; simp [after, lastW])
  simpa using this

theorem after_nil (c : Nat → V) : after c [] = c := by funext i; simp [after, lastW]

theorem overLoopW_val : ∀ (k : Nat) (st : St V),
    (overLoop g Q k st).state.src.val = after st.src.val (hist (overLoopW g Q k st))
  | 0, st => by unfold overLoop overLoopW; split <;> simp [Outcome.state, hist, after_nil]
  | k + 1, st => by
    unfold overLoop overLoopW
    split
    · simp [Outcome.state, hist, after_nil]
    · dsimp only
      split
      · simp only [Outcome.state, hist, List.append_nil]; exact raiseW_val g st
      · simp only [hist, hist_append]
        rw [← after_after, ← after_after, ← raiseW_val, ← stepW_val]
        split
        · simp [Outcome.state, hist, after_nil]
        · exact overLoopW_val k _

/-- The values of the sources at the end of a flush are those of the last writes of its history. -/
theorem flushW_val (n k : Nat) (st : St V) :
    (flush g Q n k st).state.src.val = after st.src.val (hist (flushW g Q n k st)) := by
  have hl : ∀ (n : Nat) (st : St V),
      (flushLoop g Q k n st).state.src.val = after st.src.val (hist (flushLoopW g Q k n st)) := by
    intro n
    induction n with
    | zero => intro st; exact overLoopW_val g Q k st
    | succ n ih =>
      intro st
      unfold flushLoop flushLoopW
      split
      · simp [Outcome.state, hist, after_nil]
      · dsimp only
        rw [hist_append, ← after_after, ← stepW_val]
        split
        · simp [Outcome.state, hist, after_nil]
        · exact ih _
  have h := hl n (flushStart st)
  unfold flushW
  have h0 : (flushStart st).src.val = st.src.val := rfl
  rw [h0] at h
  rw [← h]
  unfold flush
  cases flushLoop g Q k n (flushStart st) <;> rfl

/-- Every read in the history computes with the value `v` for the source `i`. -/
def SeesValue (i : Nat) (v : V) (l : List (HE V)) : Prop :=
  ∀ s x, .rd s x ∈ l → ∃ f : Nat → V, f i = v ∧ x = valueOf g f s

theorem lastW_mem_none {l A B : List (HE V)} {i : Nat} (h : lastW l i = none) (e : l = A ++ B) :
    lastW A i = none ∧ lastW B i = none := by
  subst e
  rw [lastW_append] at h
  cases hb : lastW B i with
  | none => rw [hb] at h; exact ⟨h, rfl⟩
  | some x => rw [hb] at h; cases h

/-- While nothing writes source `i`, the teardowns see the value `v` that a teardown wrote last, or
  that the source had when the batch started. -/
theorem sees_carried {i : Nat} {v : V} : ∀ (ps : List (Phase V)) (a c : Nat → V) (l : List (HE V)),
    Sees g a c l ps → (lastW l i = some (true, v) ∨ (lastW l i = none ∧ a i = v ∧ c i = v)) →
    lastW (hist ps) i = none → SeesValue g i v (hist ps)
  | [], _, _, _, _, _, _ => fun _ _ h => by simp [hist] at h
  | .trav h :: ps, a, c, l, hs, hl, hn => by
    obtain ⟨n1, n2⟩ := lastW_mem_none hn rfl
    have hl' : lastW (l ++ h) i = some (true, v) ∨ (lastW (l ++ h) i = none ∧ a i = v ∧ c i = v) := by
      rw [lastW_append, n1]; exact hl
    intro s x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
      obtain ⟨m1, _⟩ := lastW_mem_none n1 rfl
      refine ⟨_, ?_, hs.1 A s x B rfl⟩
      show seenBefore a (l ++ A) i = v
      unfold seenBefore
      rw [lastW_append, m1]
      rcases hl with hl | ⟨hl, ha, _⟩ <;> simp [hl]
      exact ha
    · exact sees_carried ps a c _ hs.2 hl' n2 s x hx
  | .commit h :: ps, a, c, l, hs, hl, hn => by
    obtain ⟨n1, n2⟩ := lastW_mem_none hn rfl
    have hb : after c l i = v := by
      unfold after
      rcases hl with hl | ⟨hl, _, hc⟩ <;> simp [hl]
      exact hc
    intro s x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
      obtain ⟨m1, _⟩ := lastW_mem_none n1 rfl
      refine ⟨_, ?_, hs.1 A s x B rfl⟩
      unfold seenDuring seenBefore
      rw [m1]
      rcases hl with hl | ⟨hl, ha, _⟩ <;> simp [hl]
      exact ha
    · exact sees_carried ps _ _ _ hs.2 (Or.inr ⟨n1, hb, hb⟩) n2 s x hx

theorem sees_written {i : Nat} {v : V} : ∀ (ps : List (Phase V)) (a c : Nat → V) (l A B : List (HE V)),
    Sees g a c l ps → hist ps = A ++ .tw i v :: B → lastW B i = none → SeesValue g i v B
  | [], _, _, _, A, B, _, e, _ => by simp [hist] at e
  | p :: ps, a, c, l, A, B, hs, e, hn => by
    -- the part `h` of the history of `p`, and the rest
    have key : ∀ (h : List (HE V)) (f : List (HE V) → Nat → V) (a' c' : Nat → V) (l' : List (HE V)),
        h ++ hist ps = A ++ .tw i v :: B → ReadsAs g f h → Sees g a' c' l' ps →
        (∀ h1 h2, h = h1 ++ .tw i v :: h2 → lastW h2 i = none →
          (∀ D E, h2 = D ++ E → f (h1 ++ .tw i v :: D) i = v) ∧ lastW l' i = some (true, v)) →
        SeesValue g i v B := by
      intro h f a' c' l' e hr hs' hf
      rcases List.append_eq_append_iff.mp e with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
      · exact sees_written ps a' c' l' C B hs' h2 hn
      · cases C with
        | nil => exact sees_written ps a' c' l' [] B hs' (by simpa using h2.symm) hn
        | cons y C =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨n1, n2⟩ := lastW_mem_none hn rfl
          obtain ⟨f1, f2⟩ := hf A C h1 n1
          intro s x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨D, E, rfl⟩ := List.append_of_mem hx
            exact ⟨_, f1 D _ rfl, hr (A ++ .tw i v :: D) s x E (by rw [h1]; simp)⟩
          · exact sees_carried g ps a' c' l' hs' (Or.inl f2) n2 s x hx
    have last : ∀ (h1 h2 : List (HE V)), lastW h2 i = none → lastW (h1 ++ .tw i v :: h2) i = some (true, v) := by
      intro h1 h2 h
      rw [lastW_append]; simp [lastW, h]
    cases p with
    | trav h =>
      refine key h _ a c (l ++ h) e hs.1 hs.2 (fun h1 h2 e hn => ⟨fun D E e2 => ?_, ?_⟩)
      · obtain ⟨n1, _⟩ := lastW_mem_none hn e2
        have := last (l ++ h1) D n1
        rw [List.append_assoc] at this
        simp only [seenBefore, this]
      · rw [e, ← List.append_assoc]; exact last _ _ hn
    | commit h =>
      refine key h _ _ _ h e hs.1 hs.2 (fun h1 h2 e hn => ⟨fun D E e2 => ?_, ?_⟩)
      · obtain ⟨n1, _⟩ := lastW_mem_none hn e2
        simp only [seenDuring, last h1 D n1]
      · rw [e]; exact last _ _ hn

/-- **What a write of a teardown writes** (effect.teardown.write). When the program of a teardown
  assigns `v` to source `i`, whatever view it reads through, the source has the value `v` at once,
  or keeps its value if its equality function finds the two equal (step 1 of sec-internalset); the
  rest of the program runs from that state, and the history records the value that the source then
  has (the entry `tw` of `teardown_write`). -/
theorem teardown_writes (st : St V) (i : Nat) (v : V) (next : Eff V) :
    ((tdw g st i v).src.val i = if g.srcEquals i v (st.src.val i) = true then st.src.val i else v) ∧
    runTd g (.write i v next) st = runTd g next (tdw g st i v) ∧
    (runTdH g (.write i v next) st).2 = .tw i ((tdw g st i v).src.val i) :: (runTdH g next (tdw g st i v)).2 := by
  refine ⟨?_, rfl, rfl⟩
  show (set g st i v).src.val i = _
  split
  · rename_i h; rw [set_eq_self g st i v h]
  · rename_i h; rw [(TView.set_fields g st i v h).1]; simp [fset]

/-- **A write of a teardown takes effect** (effect.teardown.write,
  reactivity.effect.teardown-own-writes). In a flush from a reachable state, let a teardown write
  source `i`, which then has the value `v`, and let nothing write `i` later in the flush (`B` is the
  rest of the history). Then every later read of a teardown in the flush, of `i` or of a derived,
  computes with the value `v` for `i`, and the source has the value `v` after the flush, whatever
  was written before the flush and whatever the teardown had read. -/
theorem teardown_write {st : St V} {a : Nat → V} (h : Anchor g st a) (n k : Nat) {i : Nat} {v : V}
    {A B : List (HE V)} (e : hist (flushW g Q n k st) = A ++ .tw i v :: B) (hn : lastW B i = none) :
    SeesValue g i v B ∧ (flush g Q n k st).state.src.val i = v := by
  refine ⟨sees_written g _ _ _ _ A B (teardown_values g Q h n k) e hn, ?_⟩
  rw [flushW_val, e]
  simp only [after, lastW_append, lastW, hn, ↓reduceIte]

end

end SvelteReactivity.Pkg05DerivedEffects06
