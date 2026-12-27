/-
  Annex D.1, package 10-template-tags-14: which debug tags a flush runs.

  * `Printed`: the entry is what the effect of the debug tag writes when it runs in a state: the object that `collect` gives.
  * `runTag_reads`: one run of the effect: at most one entry; no signal changes; the effect is not dirty afterwards, and no other becomes dirty.
  * `pass_reads`, `flush_reads`: a flush that completes writes one entry for each debug tag that is due when it starts, in the order of their
    instantiation, and nothing else; afterwards none is due.
  * `due_acts`: a debug tag that was not dirty is due after code of the program ran exactly if this changed a source that the tag depends on, or
    a derived that it depends on has another value.

  Clause references: sec-flush, sec-runeffect, sec-isdirty, sec-markreactions, sec-renderdebugtag.
-/
import SvelteReactivity.Pkg10TemplateTags14Read

namespace SvelteReactivity.Pkg10TemplateTags14

open SvelteReactivity SvelteReactivity.Pkg04State11
open SvelteReactivity.StateExt hiding CSt
open SvelteReactivity.Pkg04State06 (Ev Stays StaysAt EnvStays)
open SvelteReactivity.Pkg06Props08 (changes derive Der)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {C : Ctx P} {md : Mode}

/-- The entry `en` is what the effect of the debug tag number `i` writes when it runs with the memory `h` and the values `σ` of the signals:
  one call of `console.log`, whose argument has the properties that step 1.b of sec-renderdebugtag gives. -/
def Printed (C : Ctx P) (md : Mode) (args : List (Arg P)) (h : H P) (σ : Nat → SV P) (en : Entry P) : Prop :=
  ∃ B σ', Pkg04State11.Run (eqOf C.E.O md) (collect C md args []) ⟨startRun .effect h, σ⟩ en.obj B ⟨en.mem, σ'⟩

/-- The deriveds are signals that exist. -/
def DerOk (s : S P) : Prop := ∀ d ∈ s.ders, d.src < s.h.nsrc

theorem isDer_lt {s : S P} (hd : DerOk s) {x : Nat} (h : s.isDer x = true) : x < s.h.nsrc := by
  unfold S.isDer at h
  rw [List.any_eq_true] at h
  obtain ⟨d, h1, h2⟩ := h
  exact (of_decide_eq_true h2) ▸ hd d h1

theorem cur_kept {s s' : S P} (hσ : s'.σ = s.σ) (hk : Kept s.h s'.h) {x : Nat} (hx : x < s.h.nsrc) : s'.cur x = s.cur x := by
  unfold S.cur M.resolve
  rw [hσ, hk.inits x hx]

theorem mark_nil (t : Tag P) : t.mark [] = t := by
  cases t with | mk a l r => cases r with | mk d s b => simp [Tag.mark, Pkg06Props08.Rec.mark]

theorem map_mark_nil (l : List (Tag P)) : l.map (Tag.mark []) = l := by
  have : Tag.mark (P := P) [] = id := funext mark_nil
  rw [this, List.map_id]

theorem lset_at {α : Type} (l : List α) (i j : Nat) (a : α) : (lset l i a)[j]? = if j = i ∧ i < l.length then some a else l[j]? := by
  by_cases h : j = i
  · subst h
    by_cases hl : j < l.length
    · rw [lset_self l j a _ (List.getElem?_eq_getElem hl)]; simp [hl]
    · have : l[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hl)
      have h2 : (lset l j a).length = l.length := lset_length l j a
      rw [List.getElem?_eq_none (by rw [h2]; exact Nat.le_of_not_lt hl)]; simp [hl]
  · rw [lset_getElem?_ne _ _ _ _ h]; simp [h]

/-- What one run of an effect, a pass or a flush keeps of the state when the effects only read. -/
structure Same (s s' : S P) : Prop where
  σ : s'.σ = s.σ
  ders : s'.ders = s.ders
  kept : Kept s.h s'.h
  len : s'.tags.length = s.tags.length
  tags : ∀ (j : Nat) t, s.tags[j]? = some t → ∃ r, s'.tags[j]? = some { t with rcd := r }

theorem Same.refl (s : S P) : Same s s := ⟨rfl, rfl, .refl _, rfl, fun _ t h => ⟨t.rcd, h⟩⟩
theorem Same.trans {a b c : S P} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.σ.trans h1.σ, h2.ders.trans h1.ders, h1.kept.trans h2.kept, h2.len.trans h1.len, fun j t h => by
    obtain ⟨r, h3⟩ := h1.tags j t h
    obtain ⟨r', h4⟩ := h2.tags j _ h3
    exact ⟨r', h4⟩⟩
theorem Same.derOk {s s' : S P} (h : Same s s') (hd : DerOk s) : DerOk s' := fun d hm =>
  Nat.lt_of_lt_of_le (hd d (h.ders ▸ hm)) h.kept.nsrc

theorem Same.moved {s s' : S P} (h : Same s s') (hd : DerOk s) (r : Rcd P) (x : Nat) : s'.moved C.E r x = s.moved C.E r x := by
  have h1 : s'.isDer x = s.isDer x := by unfold S.isDer; rw [h.ders]
  unfold S.moved
  rw [h1]
  cases hx : s.isDer x with
  | false => simp
  | true => rw [cur_kept h.σ h.kept (isDer_lt hd hx)]

theorem Same.dirty {s s' : S P} (h : Same s s') (hd : DerOk s) (r : Rcd P) : s'.dirty C.E r = s.dirty C.E r := by
  unfold S.dirty
  rw [show s'.moved C.E r = s.moved C.E r from funext (h.moved hd r)]

/-- A tag that is due exists. -/
theorem due_lt {s : S P} {i : Nat} (h : s.due C.E i = true) : i < s.tags.length := by
  unfold S.due at h
  split at h
  · exact (List.getElem?_eq_some_iff.mp (by assumption)).1
  · cases h

/-- **One run of the effect of a debug tag.** Its arguments are only read: it changes no signal, it is not dirty afterwards, and no other debug tag
  becomes dirty or stops being so. If no exception is thrown, `console.log` was called once, and otherwise it was not called. -/
theorem runTag_reads {s : S P} {i : Nat} {t : Tag P} (hd : DerOk s) (ht : s.tags[i]? = some t) (hR : Reads C.E t.args) :
    let q := runTag C md i t s
    Same s q.2 ∧ (∀ j, q.2.due C.E j = if j = i then false else s.due C.E j) ∧
      ((q.1 = none ∧ ∃ en : Entry P, en.tag = i ∧ q.2.log = s.log ++ [en] ∧ Printed C md t.args s.h s.σ en) ∨ (q.1 ≠ none ∧ q.2.log = s.log)) := by
  intro q
  have hS := still_collect (C := C) md (args := t.args) [] hR (startRun .effect s.h)
  obtain ⟨e1, e2⟩ := hS.exec (eqOf C.E.O md) _ s.σ
  have hK : Stays (startRun .effect s.h) (((collect C md t.args [] (startRun .effect s.h)).exec (eqOf C.E.O md) s.σ).1.mem) :=
    Prg.All.exec (Q := fun r : Res P _ => Stays (startRun .effect s.h) r.mem) (eqOf C.E.O md) s.σ _ (stays_collect (C := C) md (args := t.args) [] hR (startRun .effect s.h))
  have hlt : i < s.tags.length := (List.getElem?_eq_some_iff.mp ht).1
  generalize hr : (collect C md t.args [] (startRun .effect s.h)).exec (eqOf C.E.O md) s.σ = r at e2 hK
  obtain ⟨res, B, σ'⟩ := r
  simp only at e2
  subst e2
  -- the state after the run, up to the console
  let cu : Nat → SV P := fun x => M.resolve (endRun res.mem) x (s.σ x)
  let s2 : S P := ⟨endRun res.mem, s.σ, s.ders, lset s.tags i { t with rcd := ⟨Prg.Act.tracked B, cu, false⟩ }, s.log⟩
  have hsame : Same s s2 := ⟨rfl, rfl, (Kept.of hK).run, lset_length _ _ _, fun j t' hj => by
    show ∃ r, (lset s.tags i _)[j]? = _
    rw [lset_at]
    by_cases hji : j = i
    · subst hji; rw [ht] at hj; cases hj; exact ⟨⟨Prg.Act.tracked B, cu, false⟩, by simp [hlt]⟩
    · exact ⟨t'.rcd, by simp [hji, hj]⟩⟩
  have hdue : ∀ j, s2.due C.E j = if j = i then false else s.due C.E j := by
    intro j
    show (match (lset s.tags i _)[j]? with | some t => t.live && s2.dirty C.E t.rcd | none => false) = _
    rw [lset_at]
    by_cases hji : j = i
    · simp only [hji, hlt, and_self, ite_true]
      have : s2.dirty C.E ⟨Prg.Act.tracked B, cu, false⟩ = false := by
        unfold S.dirty S.moved
        simp only [Bool.false_or, List.any_eq_false]
        intro x _
        have : s2.cur x = cu x := rfl
        simp [this]
      rw [this, Bool.and_false]
    · simp only [hji, false_and, ite_false]
      unfold S.due
      cases s.tags[j]? with
      | some t => simp only [hsame.dirty hd]
      | none => rfl
  have hq : q = match res with
      | .ok ps h => (none, { s2 with log := s.log ++ [⟨i, ps, h⟩] })
      | .err e _ => (some e, s2) := by
    show runTag C md i t s = _
    unfold runTag S.after
    simp only [e1, hr, map_mark_nil, ite_true]
    cases res <;> rfl
  cases res with
  | ok ps h =>
    rw [hq]
    exact ⟨⟨hsame.σ, hsame.ders, hsame.kept, hsame.len, hsame.tags⟩, hdue, .inl ⟨rfl, _, rfl, rfl, B, s.σ, hr⟩⟩
  | err e h => rw [hq]; exact ⟨hsame, hdue, .inr ⟨by simp, rfl⟩⟩

/-- The arguments of the debug tags whose effects exist are only read. -/
def ReadsAll (C : Ctx P) (s : S P) : Prop := ∀ (i : Nat) t, s.tags[i]? = some t → t.live = true → Reads C.E t.args

theorem Same.readsAll {s s' : S P} (h : Same s s') (hR : ReadsAll C s) : ReadsAll C s' := fun i t hi hl => by
  have hlt : i < s.tags.length := by rw [← h.len]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨r, h1⟩ := h.tags i _ (List.getElem?_eq_getElem hlt)
  rw [hi] at h1; cases h1
  exact hR i s.tags[i] (List.getElem?_eq_getElem hlt) hl

/-- The entries that a pass or a flush writes: one for each debug tag of the list `is`, in this order, each with what the tag had to write. -/
structure Wrote (C : Ctx P) (md : Mode) (s : S P) (is : List Nat) (L : List (Entry P)) : Prop where
  tags : L.map (·.tag) = is
  objs : ∀ en ∈ L, ∃ t h, s.tags[en.tag]? = some t ∧ t.live = true ∧ Kept s.h h ∧ Printed C md t.args h s.σ en

theorem pass_reads : ∀ (is : List Nat) {s : S P}, is.Nodup → DerOk s → ReadsAll C s → (pass C md is s).1 = none →
    Same s (pass C md is s).2 ∧ (∀ j, (pass C md is s).2.due C.E j = if j ∈ is then false else s.due C.E j) ∧
      ∃ L, (pass C md is s).2.log = s.log ++ L ∧ Wrote C md s (is.filter (s.due C.E)) L
  | [], s, _, _, _, _ => ⟨.refl s, fun j => by simp [pass], [], by simp [pass], rfl, by simp⟩
  | i :: is, s, hn, hd, hR, h => by
    obtain ⟨hi, hn'⟩ := List.nodup_cons.1 hn
    -- the tag `i` is not due: nothing happens
    have skip : s.due C.E i = false → pass C md (i :: is) s = pass C md is s →
        Same s (pass C md (i :: is) s).2 ∧ (∀ j, (pass C md (i :: is) s).2.due C.E j = if j ∈ i :: is then false else s.due C.E j) ∧
          ∃ L, (pass C md (i :: is) s).2.log = s.log ++ L ∧ Wrote C md s ((i :: is).filter (s.due C.E)) L := fun h1 h2 => by
      rw [h2] at h ⊢
      obtain ⟨a, b, L, c, d⟩ := pass_reads is hn' hd hR h
      refine ⟨a, fun j => ?_, L, c, by rw [List.filter_cons, h1]; exact d⟩
      rw [b]
      by_cases hj : j = i
      · subst hj; simp [hi, h1]
      · simp [hj]
    cases ht : s.tags[i]? with
    | none => exact skip (by simp [S.due, ht]) (by simp [pass, ht])
    | some t =>
      by_cases hl : (t.live && s.dirty C.E t.rcd) = true
      · have hdue : s.due C.E i = true := by simp only [S.due, ht]; exact hl
        obtain ⟨a, b, c⟩ := runTag_reads (C := C) (md := md) hd ht (hR i t ht (by simp only [Bool.and_eq_true] at hl; exact hl.1))
        simp only [pass, ht, hl, ite_true] at h ⊢
        generalize runTag C md i t s = q at h a b c ⊢
        obtain ⟨x, s1⟩ := q
        cases x with
        | some e => simp at h
        | none =>
          simp only at h a b c ⊢
          obtain ⟨_, en, c1, c2, c3⟩ | ⟨c1, _⟩ := c
          · obtain ⟨a', b', L, c', d'⟩ := pass_reads is hn' (a.derOk hd) (a.readsAll hR) h
            have hf : is.filter (s1.due C.E) = is.filter (s.due C.E) := List.filter_congr (fun j hj => by
              rw [b, ite_eq_right (show ¬ j = i from fun e => hi (e ▸ hj))])
            refine ⟨a.trans a', fun j => ?_, en :: L, by rw [c', c2]; simp, ?_, ?_⟩
            · rw [b', b]
              by_cases hj : j = i
              · simp [hj]
              · simp [hj]
            · rw [List.map_cons, d'.tags, hf, List.filter_cons, hdue, c1]; rfl
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact ⟨t, s.h, by rw [c1]; exact ht, by simp only [Bool.and_eq_true] at hl; exact hl.1, .refl _, c3⟩
              · obtain ⟨t', h', k1, k2, k3, k4⟩ := d'.objs e he
                have hlt : e.tag < s.tags.length := by rw [← a.len]; exact (List.getElem?_eq_some_iff.mp k1).1
                obtain ⟨r, k5⟩ := a.tags _ _ (List.getElem?_eq_getElem hlt)
                rw [k1] at k5; cases k5
                exact ⟨_, h', List.getElem?_eq_getElem hlt, k2, a.kept.trans k3, by rw [← a.σ]; exact k4⟩
          · exact absurd rfl c1
      · exact skip (by simp only [S.due, ht]; simpa using hl) (by simp [pass, ht, hl])

/-- **What a flush writes to the console** (req debug.rerun, sec-flush): one entry for each debug tag that is due when the flush starts, in the order in
  which the tags were instantiated, and nothing else. Afterwards no debug tag is due, so another flush writes nothing. `n + 1` is the bound on the
  passes, which is never reached; `hR`: the arguments and the functions that their copies call write no state. -/
theorem flush_reads (n : Nat) {s : S P} (hd : DerOk s) (hR : ReadsAll C s) (h : (flush C md (n + 1) s).1 = none) :
    Same s (flush C md (n + 1) s).2 ∧ (∀ j, (flush C md (n + 1) s).2.due C.E j = false) ∧
      ∃ L, (flush C md (n + 1) s).2.log = s.log ++ L ∧ Wrote C md s ((List.range s.tags.length).filter (s.due C.E)) L := by
  have quiet : ∀ {s : S P} (n : Nat), (∀ j, s.due C.E j = false) → flush C md n s = (none, s) := by
    intro s n h1
    have : (List.range s.tags.length).any (s.due C.E) = false := by simp [h1]
    cases n <;> simp [flush, this]
  by_cases ha : (List.range s.tags.length).any (s.due C.E) = true
  · have hp := pass_reads (C := C) (md := md) (List.range s.tags.length) (s := s) List.nodup_range hd hR
    simp only [flush, ha, ite_true] at h ⊢
    generalize pass C md (List.range s.tags.length) s = q at h hp ⊢
    obtain ⟨x, s1⟩ := q
    cases x with
    | some e => simp at h
    | none =>
      obtain ⟨a, b, L, c, d⟩ := hp rfl
      have hq : ∀ j, s1.due C.E j = false := fun j => by
        rw [show s1.due C.E j = _ from b j]
        by_cases hj : j ∈ List.range s.tags.length
        · simp [hj]
        · rw [ite_eq_right hj]
          cases hx : s.due C.E j with
          | false => rfl
          | true => exact absurd (List.mem_range.2 (due_lt hx)) hj
      simp only [quiet n hq]
      exact ⟨a, hq, L, c, d⟩
  · have hn : ∀ j, s.due C.E j = false := fun j => by
      cases hx : s.due C.E j with
      | false => rfl
      | true => exact absurd (List.any_eq_true.2 ⟨j, List.mem_range.2 (due_lt hx), hx⟩) ha
    rw [quiet (n + 1) hn]
    exact ⟨.refl s, hn, [], by simp, by simp [List.filter_eq_nil_iff, hn], by simp⟩

/-! ### Code of the program between two flushes -/

/-- Code of the program, one piece after the other (event handlers), without a flush between them. -/
def acts (C : Ctx P) (md : Mode) (ms : List (M P Unit)) (s : S P) : S P := ms.foldl (fun s m => act C md m s) s

/-- One of the pieces of code changes the source `x`: it performs a Set with a value that [[Equals]] finds different (step 1 of sec-internalset). -/
def Touched (C : Ctx P) (md : Mode) : List (M P Unit) → S P → Nat → Prop
  | [], _, _ => False
  | m :: ms, s, x => x ∈ changes (eqOf C.E.O md) s.σ (m (endRun s.h)) ∨ Touched C md ms (act C md m s) x

theorem act_tags (m : M P Unit) (s : S P) : (act C md m s).tags = s.tags.map (Tag.mark (changes (eqOf C.E.O md) s.σ (m (endRun s.h)))) := rfl

/-- What code of the program does to the record of a debug tag: it can only make it stale, and it does so exactly if it changes a source that the tag depends on. -/
theorem acts_tag : ∀ (ms : List (M P Unit)) {s : S P} {i : Nat} {t : Tag P}, s.tags[i]? = some t →
    ∃ b, (acts C md ms s).tags[i]? = some { t with rcd := ⟨t.rcd.deps, t.rcd.seen, b⟩ } ∧ (b = true ↔ t.rcd.stale = true ∨ ∃ x ∈ t.rcd.deps, Touched C md ms s x)
  | [], s, i, t, h => ⟨t.rcd.stale, h, by simp [Touched]⟩
  | m :: ms, s, i, t, h => by
    have h1 : (act C md m s).tags[i]? = some (t.mark (changes (eqOf C.E.O md) s.σ (m (endRun s.h)))) := by rw [act_tags, List.getElem?_map, h]; rfl
    obtain ⟨b, h2, h3⟩ := acts_tag ms h1
    refine ⟨b, h2, h3.trans ?_⟩
    simp only [Tag.mark, Pkg06Props08.Rec.mark, Touched, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | ⟨x, h4, h5⟩) | ⟨x, h4, h5⟩)
      · exact .inl h
      · exact .inr ⟨x, h4, .inl h5⟩
      · exact .inr ⟨x, h4, .inr h5⟩
    · rintro (h | ⟨x, h4, h5 | h5⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨x, h4, h5⟩)
      · exact .inr ⟨x, h4, h5⟩

/-- **When a debug tag has to run again** (sec-isdirty, sec-markreactions): the effect of the tag `t` was not stale. After the pieces of code `ms` it is due exactly if one
  of them changed a source that it depends on, or a derived that it depends on now has another value than its last run saw. -/
theorem due_acts (ms : List (M P Unit)) {s : S P} {i : Nat} {t : Tag P} (ht : s.tags[i]? = some t) (hl : t.live = true) (hs : t.rcd.stale = false) :
    (acts C md ms s).due C.E i = true ↔ (∃ x ∈ t.rcd.deps, Touched C md ms s x) ∨ ∃ x ∈ t.rcd.deps, (acts C md ms s).moved C.E t.rcd x = true := by
  obtain ⟨b, h1, h2⟩ := acts_tag (C := C) (md := md) ms ht
  simp only [S.due, h1, hl, Bool.true_and, S.dirty, Bool.or_eq_true, List.any_eq_true, h2, hs, Bool.false_eq_true, false_or]
  exact Iff.rfl

end SvelteReactivity.Pkg10TemplateTags14
