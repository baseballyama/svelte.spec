/-
  Annex D.6 (SvelteRender), work package 14-element-directives-07: what the operations of a page do to
  one attach tag exactly: when no exception ends the sequence (`pass_fine`, `tearAll_exact`), up to the
  tag that a flush has reached (`Reached`), and after the removal of the element (`run_closed`).
-/
import SvelteRender.Pkg14ElementDirectives07Life

namespace SvelteRender.Pkg14ElementDirectives07

open SvelteCore
open SvelteRender.Pkg14ElementDirectives05 (HM hostH)

variable {V H : Type} {O : JsOracle V H} {b : Bool} {el : V} {i : Nat}

/-! ## Phases -/

/-- One step of a destruction. -/
theorem tearAll_cons (live : Bool) (j : Nat) (is : List Nat) (p : Page V H) :
    (p.atts[j]? = none ∧ tearAll O live (j :: is) p = tearAll O live is p) ∨
    ∃ a, p.atts[j]? = some a ∧
      ((∃ hs, tearAll O live (j :: is) p =
          tearAll O live is { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs }) ∨
        ∃ e, tearAll O live (j :: is) p = (p.add j (tearTag O (hostH p.sc) a p.heap), some e)) := by
  cases ha : p.atts[j]? with
  | none => left; exact ⟨rfl, by conv => lhs; unfold tearAll; simp only [ha]⟩
  | some a =>
    refine .inr ⟨a, rfl, ?_⟩
    cases he : (tearTag O (hostH p.sc) a p.heap).err with
    | none => 
      left
      refine ⟨p.handled, ?_⟩
      conv => lhs; unfold tearAll
      simp only [ha, he]
      rfl
    | some e =>
      cases e with
      | js v =>
        cases live with
        | true => left; exact ⟨_, by conv => lhs; unfold tearAll; simp only [ha, he, ite_true]⟩
        | false => right; exact ⟨_, by conv => lhs; unfold tearAll; simp only [ha, he, Bool.false_eq_true, ite_false]⟩
      | model m => right; exact ⟨_, by conv => lhs; unfold tearAll; simp only [ha, he]⟩

theorem tearAll_phase (live : Bool) : ∀ (is : List Nat) (p : Page V H),
    (tearAll O live is p).1.phase = p.phase
  | [], _ => rfl
  | j :: is, p => by
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_phase live is p
    · exact tearAll_phase live is _
    · rfl

theorem remove_phase (live : Bool) (p : Page V H) : (remove O live p).1.phase = .gone := by
  unfold remove
  split
  · rename_i h; exact h
  · exact tearAll_phase live _ _

/-- The two ways in which an exception is handled: by the boundary, which destroys the element, or not. -/
theorem fail_cases (b : Bool) (p : Page V H) (e : Err V) :
    (∃ hs, fail O b p e = ({ (remove O true p).1 with handled := hs }, (remove O true p).2)) ∨
      fail O b p e = ({ p with atts := p.atts.map Att.drop }, some e) := by
  cases e with
  | model m => exact .inr rfl
  | js v => cases b <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩

theorem fail_phase {p : Page V H} {e : Err V} (h : (fail O b p e).2 = none) :
    (fail O b p e).1.phase = .gone := by
  rcases fail_cases b p e with ⟨hs, he⟩ | he <;> rw [he] at h ⊢
  · exact remove_phase true p
  · cases h

/-! ## Passes without a failure -/

/-- The operation has not been ended by an exception: none is thrown, and no boundary has destroyed the
    element. -/
def Fine (r : Page V H × Option (Err V)) : Prop := r.2 = none ∧ r.1.phase ≠ .gone

theorem fail_not_fine {p : Page V H} {e : Err V} : ¬ Fine (fail O b p e) :=
  fun h => h.2 (fail_phase h.1)

variable {f : JsHost (HM V H) V H → Att V → H → TR V H} {sel : Nat → Att V → Bool}

/-- One step of a pass. -/
theorem pass_cons (j : Nat) (is : List Nat) (p : Page V H) :
    (p.atts[j]? = none ∧ pass O f sel b (j :: is) p = pass O f sel b is p) ∨
    ∃ a, p.atts[j]? = some a ∧
      ((sel j a = false ∧ pass O f sel b (j :: is) p = pass O f sel b is p) ∨
        (sel j a = true ∧ (f (hostH p.sc) a p.heap).err = none ∧
          pass O f sel b (j :: is) p = pass O f sel b is (p.add j (f (hostH p.sc) a p.heap))) ∨
        (sel j a = true ∧ ∃ e, (f (hostH p.sc) a p.heap).err = some e ∧
          pass O f sel b (j :: is) p = fail O b (p.add j (f (hostH p.sc) a p.heap)) e)) := by
  cases ha : p.atts[j]? with
  | none => left; exact ⟨rfl, by conv => lhs; unfold pass; simp only [ha]⟩
  | some a =>
    refine .inr ⟨a, rfl, ?_⟩
    cases hs : sel j a with
    | false => left; exact ⟨rfl, by conv => lhs; unfold pass; simp only [ha, hs, Bool.false_eq_true, ite_false]⟩
    | true =>
      right
      cases he : (f (hostH p.sc) a p.heap).err with
      | none => left; exact ⟨rfl, rfl, by conv => lhs; unfold pass; simp only [ha, hs, he, ite_true]⟩
      | some e => right; exact ⟨rfl, e, rfl, by conv => lhs; unfold pass; simp only [ha, hs, he, ite_true]⟩

/-- A pass over two lists: the second part runs on the page after the first one, unless the first part
    has been ended by an exception. -/
theorem pass_split : ∀ (xs ys : List Nat) (p : Page V H), p.phase ≠ .gone →
    (Fine (pass O f sel b xs p) ∧ pass O f sel b (xs ++ ys) p = pass O f sel b ys (pass O f sel b xs p).1) ∨
      (¬ Fine (pass O f sel b xs p) ∧ pass O f sel b (xs ++ ys) p = pass O f sel b xs p)
  | [], ys, p, hp => .inl ⟨⟨rfl, hp⟩, rfl⟩
  | x :: xs, ys, p, hp => by
    rw [List.cons_append]
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) x xs p with
      ⟨h0, h⟩ | ⟨a, h0, ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, e, h2, h⟩⟩ <;>
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) x (xs ++ ys) p with
      ⟨g0, g⟩ | ⟨c, g0, ⟨g1, g⟩ | ⟨g1, g2, g⟩ | ⟨g1, e', g2, g⟩⟩ <;>
    (rw [h0] at g0; cases g0) <;>
    first
      | (rw [h1] at g1; cases g1; done)
      | (rw [h2] at g2; cases g2; done)
      | (rw [h, g]; exact pass_split xs ys _ hp)
      | (rw [h2] at g2; cases g2; rw [h, g]; exact .inr ⟨fail_not_fine, rfl⟩)

/-- What a pass keeps: the scope, the element and its place. -/
def Same (p q : Page V H) : Prop := q.sc = p.sc ∧ q.inst = p.inst ∧ q.phase = p.phase

theorem Same.mark {p q : Page V H} (h : Same p q) (i : Nat) (l : List (Ev V)) : q.mark i l = p.mark i l := by
  unfold Page.mark; rw [h.2.1, h.2.2]

theorem pass_same : ∀ (is : List Nat) (p : Page V H), Fine (pass O f sel b is p) →
    Same p (pass O f sel b is p).1
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | j :: is, p, hf => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at hf ⊢
    · exact pass_same is p hf
    · exact pass_same is p hf
    · exact pass_same is _ hf
    · exact absurd hf fail_not_fine

theorem add_atts_other {p : Page V H} {j : Nat} (h : j ≠ i) (o : TR V H) : (p.add j o).atts[i]? = p.atts[i]? :=
  List.getElem?_set_ne h

theorem add_proj_other {p : Page V H} {j : Nat} (h : j ≠ i) (o : TR V H) :
    proj i (p.add j o).log = proj i p.log := by
  show proj i (p.log ++ p.mark j o.evs) = _
  rw [proj_append, proj_mark_other h, List.append_nil]

theorem add_atts_same {p : Page V H} {a : Att V} (h : p.atts[i]? = some a) (o : TR V H) :
    (p.add i o).atts[i]? = some o.att := by
  show (p.atts.set i o.att)[i]? = _
  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp h).1]

theorem add_proj_same (p : Page V H) (o : TR V H) :
    proj i (p.add i o).log = proj i p.log ++ p.mark i o.evs := by
  show proj i (p.log ++ p.mark i o.evs) = _
  rw [proj_append, proj_mark_same]

/-- A pass without a failure leaves the tags alone at whose positions it does not go. -/
theorem pass_fine_other : ∀ (is : List Nat) (p : Page V H), Fine (pass O f sel b is p) → i ∉ is →
    (pass O f sel b is p).1.atts[i]? = p.atts[i]? ∧ proj i (pass O f sel b is p).1.log = proj i p.log
  | [], _, _, _ => ⟨rfl, rfl⟩
  | j :: is, p, hf, hi => by
    have hj' : j ≠ i := fun he => hi (by rw [he]; exact List.mem_cons_self)
    have hi' : i ∉ is := fun hm => hi (List.mem_cons_of_mem _ hm)
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at hf ⊢
    · exact pass_fine_other is p hf hi'
    · exact pass_fine_other is p hf hi'
    · obtain ⟨h1, h2⟩ := pass_fine_other is _ hf hi'
      exact ⟨h1.trans (add_atts_other hj' _), h2.trans (add_proj_other hj' _)⟩
    · exact absurd hf fail_not_fine

/-- **A pass without a failure**: the effect of each tag that is selected runs once, to its end, in the
    scope of the page, and nothing else happens to the tag. -/
theorem pass_fine : ∀ (is : List Nat) (p : Page V H), is.Nodup → Fine (pass O f sel b is p) → i ∈ is →
    ∀ {a : Att V}, p.atts[i]? = some a →
    if sel i a then ∃ h, (f (hostH p.sc) a h).err = none ∧
        (pass O f sel b is p).1.atts[i]? = some (f (hostH p.sc) a h).att ∧
        proj i (pass O f sel b is p).1.log = proj i p.log ++ p.mark i (f (hostH p.sc) a h).evs
      else (pass O f sel b is p).1.atts[i]? = some a ∧ proj i (pass O f sel b is p).1.log = proj i p.log
  | [], _, _, _, hi, _, _ => by cases hi
  | j :: is, p, hn, hf, hi, a, ha => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst hji
      rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
        ⟨h0, h⟩ | ⟨c, h0, ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, e, _, h⟩⟩ <;> rw [h] at hf ⊢ <;>
        (rw [ha] at h0; cases h0)
      · rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true)]
        obtain ⟨g1, g2⟩ := pass_fine_other is _ hf hn1
        exact ⟨g1.trans ha, g2⟩
      · rw [ite_eq_left h1]
        obtain ⟨g1, g2⟩ := pass_fine_other is _ hf hn1
        exact ⟨p.heap, h2, g1.trans (add_atts_same ha _), g2.trans (add_proj_same _ _)⟩
      · exact absurd hf fail_not_fine
    · have hi' : i ∈ is := (List.mem_cons.mp hi).resolve_left (fun he => hji he.symm)
      rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
        ⟨_, h⟩ | ⟨c, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at hf ⊢
      · exact pass_fine is p hn2 hf hi' ha
      · exact pass_fine is p hn2 hf hi' ha
      · have := pass_fine is _ hn2 hf hi' ((add_atts_other hji _).trans ha)
        rw [add_proj_other hji] at this
        exact this
      · exact absurd hf fail_not_fine

/-! ## Destruction -/

theorem tearAll_other (live : Bool) : ∀ (is : List Nat) (p : Page V H), i ∉ is →
    (tearAll O live is p).1.atts[i]? = p.atts[i]? ∧ proj i (tearAll O live is p).1.log = proj i p.log
  | [], _, _ => ⟨rfl, rfl⟩
  | j :: is, p, hi => by
    have hj' : j ≠ i := fun he => hi (by rw [he]; exact List.mem_cons_self)
    have hi' : i ∉ is := fun hm => hi (List.mem_cons_of_mem _ hm)
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_other live is p hi'
    · obtain ⟨h1, h2⟩ := tearAll_other live is
        { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs } hi'
      exact ⟨h1.trans (add_atts_other hj' _), h2.trans (add_proj_other hj' _)⟩
    · exact ⟨add_atts_other hj' _, add_proj_other hj' _⟩

/-- **The destruction of the attach tags**, when no exception leaves it: the only event of each tag is the
    call of its cleanup, if it has one. -/
theorem tearAll_exact (live : Bool) : ∀ (is : List Nat) (p : Page V H), is.Nodup →
    (tearAll O live is p).2 = none → i ∈ is → ∀ {a : Att V}, p.atts[i]? = some a →
    (tearAll O live is p).1.atts[i]? = some { a with child := none } ∧
      proj i (tearAll O live is p).1.log = proj i p.log ++ p.mark i (cleanEvs O a.cleanup?)
  | [], _, _, _, hi, _, _ => by cases hi
  | j :: is, p, hn, hf, hi, a, ha => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst hji
      rcases tearAll_cons (O := O) live j is p with ⟨h0, h⟩ | ⟨c, h0, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h] at hf ⊢ <;>
        (rw [ha] at h0; cases h0)
      · obtain ⟨h1, h2⟩ := tearAll_other (O := O) live is
          { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs } hn1
        refine ⟨h1.trans (add_atts_same ha _), h2.trans ((add_proj_same _ _).trans ?_)⟩
        show _ ++ p.mark j (callClean O (hostH p.sc) a.cleanup? p.heap).2.1 = _
        rw [callClean_evs]
      · cases hf
    · have hi' : i ∈ is := (List.mem_cons.mp hi).resolve_left (fun he => hji he.symm)
      rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨c, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h] at hf ⊢
      · exact tearAll_exact live is p hn2 hf hi' ha
      · have := tearAll_exact live is
          { p.add j (tearTag O (hostH p.sc) c p.heap) with handled := hs } hn2 hf hi'
          ((add_atts_other hji _).trans ha)
        refine ⟨this.1, this.2.trans ?_⟩
        rw [show proj i ({ p.add j (tearTag O (hostH p.sc) c p.heap) with handled := hs } : Page V H).log =
          proj i p.log from add_proj_other hji _]
        rfl
      · cases hf

theorem mem_all {p : Page V H} {a : Att V} (h : p.atts[i]? = some a) : i ∈ p.all :=
  List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1

theorem all_nodup (p : Page V H) : p.all.Nodup := List.nodup_range

theorem remove_exact {live : Bool} {p : Page V H} (hp : p.phase ≠ .gone) (h : (remove O live p).2 = none)
    {a : Att V} (ha : p.atts[i]? = some a) :
    (remove O live p).1.atts[i]? = some { a with child := none } ∧
      proj i (remove O live p).1.log = proj i p.log ++
        (cleanEvs O a.cleanup?).map (fun e => ⟨i, e, false, Inst.viewL p.inst⟩) := by
  have he : remove O live p = tearAll O live p.all { p with phase := .gone } := ite_eq_right hp
  rw [he] at h ⊢
  exact tearAll_exact live _ _ (all_nodup p) h (mem_all ha) ha

/-! ## After the removal nothing is left to clean up -/

/-- No attach tag has a cleanup that has not been called. -/
def Closed (p : Page V H) : Prop :=
  ∀ (i : Nat) (a : Att V), p.atts[i]? = some a → a.cleanup? = none

/-- If the operation ends without an exception and the element is gone, everything is cleaned up. -/
def Tidy (r : Page V H × Option (Err V)) : Prop := r.2 = none → r.1.phase = .gone → Closed r.1

theorem tearAll_length (live : Bool) : ∀ (is : List Nat) (p : Page V H),
    (tearAll O live is p).1.atts.length = p.atts.length
  | [], _ => rfl
  | j :: is, p => by
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_length live is p
    · exact (tearAll_length live is _).trans List.length_set
    · exact List.length_set

theorem remove_tidy (live : Bool) {p : Page V H} (hp : p.phase ≠ .gone) : Tidy (remove O live p) := by
  intro h _ j a ha
  have hlen : (remove O live p).1.atts.length = p.atts.length := by
    rw [show remove O live p = _ from ite_eq_right hp]; exact tearAll_length live _ _
  have hj : j < p.atts.length := hlen ▸ (List.getElem?_eq_some_iff.mp ha).1
  have := (remove_exact hp h (List.getElem?_eq_getElem hj)).1
  rw [this] at ha; cases ha; rfl

theorem fail_tidy {p : Page V H} (hp : p.phase ≠ .gone) (e : Err V) : Tidy (fail O b p e) := by
  intro h hg
  rcases fail_cases (O := O) b p e with ⟨hs, he⟩ | he <;> rw [he] at h hg ⊢
  · exact remove_tidy true hp h (remove_phase true p)
  · cases h

theorem pass_tidy : ∀ (is : List Nat) (p : Page V H), p.phase ≠ .gone → Tidy (pass O f sel b is p)
  | [], p, hp => fun _ hg => absurd hg hp
  | j :: is, p, hp => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h]
    · exact pass_tidy is p hp
    · exact pass_tidy is p hp
    · exact pass_tidy is _ hp
    · exact fail_tidy (p := p.add j (f (hostH p.sc) a p.heap)) hp e

theorem shown_ne {p : Page V H} (h : p.phase = .shown) : p.phase ≠ .gone := by rw [h]; intro h; cases h

/-- After the creation the element is waiting to be inserted, or it is gone. -/
theorem create_phase (T : Tmpl V) (exprs : List Js) (sc : Scope V) (h : H)
    (hq : (create O b T exprs sc h).2 = none) :
    (create O b T exprs sc h).1.phase = .built ∨ (create O b T exprs sc h).1.phase = .gone := by
  unfold create at hq ⊢
  split at hq
  · exact .inr (fail_phase hq)
  · rename_i is _
    by_cases hf : (evalAll O b (fun _ => true) { start O exprs sc h with inst := is }).1.phase = .gone
    · exact .inr hf
    · exact .inl (pass_same _ _ ⟨hq, hf⟩).2.2

theorem create_tidy (T : Tmpl V) (exprs : List Js) (sc : Scope V) (h : H) : Tidy (create O b T exprs sc h) := by
  unfold create
  split
  · exact fail_tidy (by intro h; cases h) _
  · exact pass_tidy _ _ (by intro h; cases h)

theorem mountPage_tidy (T : Tmpl V) (exprs : List Js) (sc : Scope V) (h : H) :
    Tidy (mountPage O b T el exprs sc h) := by
  unfold mountPage
  dsimp only
  split
  · exact pass_tidy _ _ (by intro h; cases h)
  · rename_i hne
    intro h3 _
    exact create_tidy T exprs sc h h3 ((create_phase T exprs sc h h3).resolve_left (hne h3))

theorem step_tidy (T : Tmpl V) {p : Page V H} (hp : p.phase = .gone → Closed p) (o : Op V) :
    Tidy (step O b T el p o) := by
  have hrem : ∀ live, Tidy (remove O live p) := by
    intro live
    by_cases hg : p.phase = .gone
    · rw [show remove O live p = (p, none) from ite_eq_left hg]; exact fun _ _ => hp hg
    · exact remove_tidy live hg
  cases o with
  | remove => exact hrem b
  | unmount => exact hrem false
  | change sc re rr =>
    unfold step
    dsimp only
    split
    · rename_i hs
      split
      · exact fail_tidy (p := { p with sc := sc, gen := p.gen + 1 }) (shown_ne hs) _
      · split
        · rename_i hq; exact pass_tidy _ _ (shown_ne hq)
        · exact pass_tidy _ _ (shown_ne hs)
    · exact fun _ hg => hp hg

theorem steps_closed (T : Tmpl V) : ∀ (ops : List (Op V)) (p : Page V H), (p.phase = .gone → Closed p) →
    (∀ x ∈ (steps O b T el p ops).2, x = none) → (steps O b T el p ops).1.phase = .gone →
    Closed (steps O b T el p ops).1
  | [], _, hp, _, hg => hp hg
  | o :: os, _, hp, hn, hg =>
    steps_closed T os _ (step_tidy T hp o (hn _ List.mem_cons_self))
      (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hg

theorem run_closed (T : Tmpl V) (exprs : List Js) (sc : Scope V) (h : H) (ops : List (Op V))
    (hn : ∀ x ∈ (run O b T el exprs sc h ops).2, x = none) (hg : (run O b T el exprs sc h ops).1.phase = .gone) :
    Closed (run O b T el exprs sc h ops).1 :=
  steps_closed T ops _ (mountPage_tidy T exprs sc h (hn _ List.mem_cons_self))
    (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hg

/-! ## The tag that a flush reaches -/

/-- The flush of the `user` effects on the page `q` gets to the attach tag at position `i`, with the page
    `p`: the effects of the tags before it have run without an exception. -/
def Reached (O : JsOracle V H) (b : Bool) (el : V) (rr : Nat → Bool) (q : Page V H) (i : Nat) (p : Page V H) :
    Prop :=
  i < q.atts.length ∧ q.phase = .shown ∧ p.phase = .shown ∧
    pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b (List.range i) q = (p, none)

theorem range_split {i n : Nat} (h : i < n) : ∃ rest, List.range n = List.range i ++ i :: rest ∧ i ∉ rest := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - i - 1, by omega⟩
  refine ⟨(List.range k).map (fun x => i + (x + 1)), ?_, by simp⟩
  rw [List.range_add, List.range_succ_eq_map]
  simp [Function.comp_def]

/-- At the tag that the flush reaches: its state is the one before the flush, its effect runs, and then
    either the later tags follow or the exception is handled (`fail`). -/
theorem flush_reached {rr : Nat → Bool} {q p : Page V H} (hr : Reached O b el rr q i p) {a : Att V}
    (ha : q.atts[i]? = some a) {c : Child V} (hc : a.child = some c) (hd : (c.due || rr i) = true) :
    p.atts[i]? = some a ∧ proj i p.log = proj i q.log ∧ Same q p ∧ ∃ rest, i ∉ rest ∧
      flush O b el rr q = match (runTag O (hostH p.sc) el a p.heap).err with
        | none => pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b rest
            (p.add i (runTag O (hostH p.sc) el a p.heap))
        | some e => fail O b (p.add i (runTag O (hostH p.sc) el a p.heap)) e := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hf : Fine (pass O (fun hst => runTag O hst el) (fun i a => a.child.any (fun c => c.due || rr i)) b (List.range i) q) := by
    rw [h4]; exact ⟨rfl, by rw [h3]; intro h; cases h⟩
  have hs := pass_same _ _ hf
  obtain ⟨h5, h6⟩ := pass_fine_other (i := i) _ _ hf (by simp)
  rw [h4] at hs h5 h6
  obtain ⟨rest, h7, h8⟩ := range_split h1
  refine ⟨h5.trans ha, h6, hs, rest, h8, ?_⟩
  have h9 : flush O b el rr q = pass O (fun hst => runTag O hst el)
      (fun i a => a.child.any (fun c => c.due || rr i)) b (i :: rest) p := by
    unfold flush Page.all
    rw [h7]
    rcases pass_split (List.range i) (i :: rest) q (by rw [h2]; intro h; cases h) with ⟨_, h⟩ | ⟨h, _⟩
    · rw [h, h4]
    · exact absurd hf h
  rw [h9]
  have hsel : a.child.any (fun c => c.due || rr i) = true := by rw [hc]; exact hd
  rcases pass_cons (O := O) (f := fun hst => runTag O hst el)
      (sel := fun i a => a.child.any (fun c => c.due || rr i)) (b := b) i rest p with
    ⟨h0, _⟩ | ⟨a', h0, ⟨h, _⟩ | ⟨_, h, h'⟩ | ⟨_, e, h, h'⟩⟩
  · rw [h5.trans ha] at h0; cases h0
  · rw [h5.trans ha] at h0; cases h0; rw [hsel] at h; cases h
  · rw [h5.trans ha] at h0; cases h0; rw [h', h]
  · rw [h5.trans ha] at h0; cases h0; rw [h', h]

/-- Only cleanups, called when the element is not in the document any more. -/
def Late (O : JsOracle V H) (t : List (Entry V)) : Prop :=
  ∀ e ∈ t, e.live = false ∧ ∃ g, e.ev = .clean g O.null []

theorem Late.append {s t : List (Entry V)} (h1 : Late O s) (h2 : Late O t) : Late O (s ++ t) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h1 e he
  · exact h2 e he

theorem late_nil : Late O ([] : List (Entry V)) := by intro e he; cases he

theorem tearAll_late (live : Bool) : ∀ (is : List Nat) (p : Page V H), p.phase = .gone →
    ∃ t, proj i (tearAll O live is p).1.log = proj i p.log ++ t ∧ Late O t
  | [], p, _ => ⟨[], by simp [tearAll], late_nil⟩
  | j :: is, p, hg => by
    have key : ∀ a, ∃ t, proj i (p.add j (tearTag O (hostH p.sc) a p.heap)).log = proj i p.log ++ t ∧ Late O t := by
      intro a
      refine ⟨proj i (p.mark j (tearTag O (hostH p.sc) a p.heap).evs), proj_append _ _ _, ?_⟩
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      have hx : x ∈ (callClean O (hostH p.sc) a.cleanup? p.heap).2.1 := hx
      rw [callClean_evs] at hx
      refine ⟨by simp [hg], ?_⟩
      cases hg' : a.cleanup? with
      | none => rw [hg'] at hx; cases hx
      | some g => rw [hg'] at hx; exact ⟨g, List.mem_singleton.mp hx⟩
    rcases tearAll_cons (O := O) live j is p with ⟨_, h⟩ | ⟨a, _, ⟨hs, h⟩ | ⟨e, h⟩⟩ <;> rw [h]
    · exact tearAll_late live is p hg
    · obtain ⟨t, h1, h2⟩ := key a
      obtain ⟨t', h3, h4⟩ := tearAll_late live is
        { p.add j (tearTag O (hostH p.sc) a p.heap) with handled := hs } hg
      exact ⟨t ++ t', h3.trans (by rw [← List.append_assoc, ← h1]), h2.append h4⟩
    · exact key a

/-- What a failure adds to the events of a tag: nothing, or its cleanup, when the boundary destroys the
    element. -/
def LateIn (O : JsOracle V H) (r : Page V H) (t : List (Entry V)) : Prop := Late O t ∧ (r.phase ≠ .gone → t = [])

theorem fail_late (p : Page V H) (e : Err V) :
    ∃ t, proj i (fail O b p e).1.log = proj i p.log ++ t ∧ LateIn O (fail O b p e).1 t := by
  rcases fail_cases (O := O) b p e with ⟨hs, he⟩ | he <;> rw [he]
  · have hg := remove_phase (O := O) true p
    unfold remove at hg ⊢
    split
    · exact ⟨[], by simp, late_nil, fun _ => rfl⟩
    · obtain ⟨t, h1, h2⟩ := tearAll_late (i := i) (O := O) true p.all { p with phase := .gone } rfl
      exact ⟨t, h1, h2, fun h => absurd (tearAll_phase true _ _) h⟩
  · exact ⟨[], by simp, late_nil, fun _ => rfl⟩

/-- What a tag can still show in a pass that does not go to it: its cleanup, if a boundary destroys the
    element because of another tag. -/
theorem pass_late : ∀ (is : List Nat) (p : Page V H), i ∉ is →
    ∃ t, proj i (pass O f sel b is p).1.log = proj i p.log ++ t ∧ LateIn O (pass O f sel b is p).1 t
  | [], p, _ => ⟨[], by simp [pass], late_nil, fun _ => rfl⟩
  | j :: is, p, hi => by
    have hj' : j ≠ i := fun he => hi (by rw [he]; exact List.mem_cons_self)
    have hi' : i ∉ is := fun hm => hi (List.mem_cons_of_mem _ hm)
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h]
    · exact pass_late is p hi'
    · exact pass_late is p hi'
    · obtain ⟨t, h1, h2⟩ := pass_late is (p.add j (f (hostH p.sc) a p.heap)) hi'
      exact ⟨t, h1.trans (by rw [add_proj_other hj']), h2⟩
    · obtain ⟨t, h1, h2⟩ := fail_late (i := i) (O := O) (b := b) (p.add j (f (hostH p.sc) a p.heap)) e
      exact ⟨t, h1.trans (by rw [add_proj_other hj']), h2⟩

/-- What a pass, also one that an exception ends, does to a tag at one of its positions: nothing if it
    does not select it; otherwise its effect runs at most once. -/
theorem pass_tag : ∀ (is : List Nat) (p : Page V H), is.Nodup → ∀ {a : Att V}, p.atts[i]? = some a →
    ∃ t, LateIn O (pass O f sel b is p).1 t ∧
      (proj i (pass O f sel b is p).1.log = proj i p.log ++ t ∨
        sel i a = true ∧ ∃ h, proj i (pass O f sel b is p).1.log =
          proj i p.log ++ (p.mark i (f (hostH p.sc) a h).evs ++ t))
  | [], p, _, _, _ => ⟨[], ⟨late_nil, fun _ => rfl⟩, .inl (by simp [pass])⟩
  | j :: is, p, hn, a, ha => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    by_cases hji : j = i
    · subst hji
      rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
        ⟨h0, h⟩ | ⟨c, h0, ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, e, he, h⟩⟩ <;> rw [h] <;>
        (rw [ha] at h0; cases h0)
      · obtain ⟨t, g1, g2⟩ := pass_late (O := O) (f := f) (sel := sel) (b := b) is p hn1
        exact ⟨t, g2, .inl g1⟩
      · obtain ⟨t, g1, g2⟩ := pass_late (O := O) (f := f) (sel := sel) (b := b) is
          (p.add j (f (hostH p.sc) a p.heap)) hn1
        exact ⟨t, g2, .inr ⟨h1, p.heap, by rw [g1, add_proj_same, List.append_assoc]⟩⟩
      · obtain ⟨t, g1, g2⟩ := fail_late (i := j) (O := O) (b := b) (p.add j (f (hostH p.sc) a p.heap)) e
        exact ⟨t, g2, .inr ⟨h1, p.heap, by rw [g1, add_proj_same, List.append_assoc]⟩⟩
    · rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
        ⟨_, h⟩ | ⟨c, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h]
      · exact pass_tag is p hn2 ha
      · exact pass_tag is p hn2 ha
      · have := pass_tag is (p.add j (f (hostH p.sc) c p.heap)) hn2 ((add_atts_other hji _).trans ha)
        rw [add_proj_other hji] at this
        exact this
      · obtain ⟨t, g1, g2⟩ := fail_late (i := i) (O := O) (b := b)
          (p.add j (f (hostH p.sc) c p.heap)) e
        exact ⟨t, g2, .inl (g1.trans (by rw [add_proj_other hji]))⟩

/-! ## No effect waits for its first run between two operations -/

/-- No `user` effect is waiting for its first run. -/
def Settled (p : Page V H) : Prop := ∀ (i : Nat) (a : Att V) (c : Child V), p.atts[i]? = some a →
  a.child = some c → c.due = false

theorem fail_settled (p : Page V H) (e : Err V) (h : (fail O b p e).1.phase ≠ .gone) :
    Settled (fail O b p e).1 := by
  rcases fail_cases (O := O) b p e with ⟨hs, he⟩ | he <;> rw [he] at h ⊢
  · exact absurd (remove_phase true p) h
  · intro j a c ha hc
    have ha : (p.atts.map Att.drop)[j]? = some a := ha
    rw [List.getElem?_map] at ha
    cases h1 : p.atts[j]? with
    | none => rw [h1] at ha; cases ha
    | some a' =>
      rw [h1] at ha; cases ha
      have hc : a'.child.map (fun c => { c with due := false }) = some c := hc
      cases h2 : a'.child with
      | none => rw [h2] at hc; cases hc
      | some c' => rw [h2] at hc; cases hc; rfl

/-- A pass that does not end as a pass without a failure ends with one. -/
theorem pass_failed : ∀ (is : List Nat) (p : Page V H), p.phase ≠ .gone → ¬ Fine (pass O f sel b is p) →
    ∃ q e, pass O f sel b is p = fail O b q e
  | [], _, hp, h => absurd ⟨rfl, hp⟩ h
  | j :: is, p, hp, hf => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at hf ⊢
    · exact pass_failed is p hp hf
    · exact pass_failed is p hp hf
    · exact pass_failed is _ hp hf
    · exact ⟨_, e, rfl⟩

theorem pass_length : ∀ (is : List Nat) (p : Page V H), Fine (pass O f sel b is p) →
    (pass O f sel b is p).1.atts.length = p.atts.length
  | [], _, _ => rfl
  | j :: is, p, hf => by
    rcases pass_cons (O := O) (f := f) (sel := sel) (b := b) j is p with
      ⟨_, h⟩ | ⟨a, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, e, _, h⟩⟩ <;> rw [h] at hf ⊢
    · exact pass_length is p hf
    · exact pass_length is p hf
    · exact (pass_length is _ hf).trans List.length_set
    · exact absurd hf fail_not_fine

theorem flush_settled {rr : Nat → Bool} {p : Page V H} (hp : p.phase ≠ .gone)
    (h : (flush O b el rr p).1.phase ≠ .gone) : Settled (flush O b el rr p).1 := by
  by_cases hf : Fine (flush O b el rr p)
  · intro j a c ha hc
    have hj : j < p.atts.length := by
      have := (List.getElem?_eq_some_iff.mp ha).1
      rwa [show (flush O b el rr p).1.atts.length = _ from pass_length _ _ hf] at this
    have hj' := List.getElem?_eq_getElem hj
    have := pass_fine (i := j) p.all p (all_nodup p) hf (mem_all hj') hj'
    split at this
    · obtain ⟨h1, _, h2, _⟩ := this
      rw [show (flush O b el rr p).1.atts[j]? = _ from h2] at ha
      cases ha
      have hs := runTag_spec O (hostH p.sc) el p.atts[j] h1
      revert hc
      generalize runTag O (hostH p.sc) el p.atts[j] h1 = t at hs
      intro hc
      cases hs with
      | idle _ hn => rw [hn] at hc; cases hc
      | failed _ _ _ _ _ _ => cases hc; rfl
      | notCallable _ _ _ => cases hc; rfl
      | threw _ _ _ _ => cases hc; rfl
      | called _ _ _ _ _ => cases hc; rfl
    · rename_i hs
      rw [show (flush O b el rr p).1.atts[j]? = _ from this.1] at ha
      cases ha
      cases hd : c.due with
      | false => rfl
      | true => exact absurd (by rw [hc]; simp [hd]) hs
  · obtain ⟨q, e, hq⟩ := pass_failed _ _ hp hf
    have hq : flush O b el rr p = fail O b q e := hq
    rw [hq] at h ⊢
    exact fail_settled q e h

theorem evalAll_settled {re : Nat → Bool} {p : Page V H} (hp : p.phase ≠ .gone)
    (hf : ¬ Fine (evalAll O b re p)) (h : (evalAll O b re p).1.phase ≠ .gone) :
    Settled (evalAll O b re p).1 := by
  obtain ⟨q, e, hq⟩ := pass_failed _ _ hp hf
  have hq : evalAll O b re p = fail O b q e := hq
  rw [hq] at h ⊢
  exact fail_settled q e h

/-- A change whose `block` effects end without a failure goes on with the flush of the `user` effects. -/
theorem change_flush {T : Tmpl V} {p : Page V H} {sc : Scope V} {re rr : Nat → Bool} {is : List (Inst V)}
    (hs : p.phase = .shown)
    (he : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc [T.node] p.inst = .ok is)
    (hf : Fine (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is })) :
    step O b T el p (.change sc re rr) =
      flush O b el rr (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is }).1 := by
  have h2 := (pass_same _ _ hf).2.2.trans hs
  have h2 : (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is }).1.phase = .shown := h2
  unfold step
  simp only [hs, ite_true, he]
  simp only [hs] at hf h2
  simp only [hf.1, h2]

/-- A change that an exception of a `block` effect ends. -/
theorem change_failed {T : Tmpl V} {p : Page V H} {sc : Scope V} {re rr : Nat → Bool} {is : List (Inst V)}
    (hs : p.phase = .shown)
    (he : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc [T.node] p.inst = .ok is)
    (hf : ¬ Fine (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is })) :
    step O b T el p (.change sc re rr) = evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is } := by
  unfold step
  simp only [hs, ite_true, he]
  simp only [hs] at hf
  split
  · rename_i h1 h2; exact absurd ⟨h1, shown_ne h2⟩ hf
  · rfl

theorem step_settled (T : Tmpl V) {p : Page V H} (hp : p.phase ≠ .gone → Settled p) (o : Op V)
    (h : (step O b T el p o).1.phase ≠ .gone) : Settled (step O b T el p o).1 := by
  cases o with
  | remove => exact absurd (remove_phase b p) h
  | unmount => exact absurd (remove_phase false p) h
  | change sc re rr =>
    by_cases hs : p.phase = .shown
    · cases he : update T.prog (ctxOf O ⟨p.heap, T.settled⟩) (p.gen + 1) T.fuel [] sc [T.node] p.inst with
      | error e =>
        have heq : step O b T el p (.change sc re rr) = fail O b { p with sc := sc, gen := p.gen + 1 } e := by
          unfold step; simp only [hs, ite_true, he]
        rw [heq] at h ⊢; exact fail_settled _ _ h
      | ok is =>
        have hs' : ({ p with sc := sc, gen := p.gen + 1, inst := is } : Page V H).phase ≠ .gone := shown_ne hs
        by_cases hf : Fine (evalAll O b re { p with sc := sc, gen := p.gen + 1, inst := is })
        · have hq := (pass_same _ _ hf).2.2.trans hs
          rw [change_flush hs he hf] at h ⊢
          exact flush_settled (shown_ne hq) h
        · rw [change_failed hs he hf] at h ⊢
          exact evalAll_settled hs' hf h
    · have heq : step O b T el p (.change sc re rr) = ({ p with sc := sc }, none) := by
        unfold step; simp only [hs, ite_false]
      rw [heq] at h ⊢; exact hp h

theorem run_settled (T : Tmpl V) (exprs : List Js) (sc : Scope V) (h : H) : ∀ (ops : List (Op V)),
    (run O b T el exprs sc h ops).1.phase ≠ .gone → Settled (run O b T el exprs sc h ops).1 := by
  have hm : (mountPage O b T el exprs sc h).1.phase ≠ .gone → Settled (mountPage O b T el exprs sc h).1 := by
    unfold mountPage
    dsimp only
    split
    · exact flush_settled (by intro h; cases h)
    · intro hg; exact absurd rfl hg
  have hs : ∀ (ops : List (Op V)) (p : Page V H), (p.phase ≠ .gone → Settled p) →
      (steps O b T el p ops).1.phase ≠ .gone → Settled (steps O b T el p ops).1 := by
    intro ops
    induction ops with
    | nil => exact fun _ hp => hp
    | cons o os ih => exact fun p hp => ih _ (step_settled T hp o)
  exact fun ops => hs ops _ hm

end SvelteRender.Pkg14ElementDirectives07
