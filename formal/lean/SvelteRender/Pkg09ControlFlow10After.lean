/-
  Annex D.6 (SvelteRender), package 09-control-flow-10: what the statements of `Pkg09ControlFlow10Reqs.lean` leave open.

  - An outro ends only by an operation that ends it (`ended_by`), so the case "the outro has ended" of `StaysFor`
    does not hide an early removal.
  - A unit that is being removed is in the content only while an outro of its group has not ended (`leaving_waits`): the
    removal is not late either, also when the outros end one after the other.
  - The end of outros, aborted ones included, never removes a unit that is shown (`shown_stays`): an outro that was
    aborted has no effect on the content that is kept.
  - What an if block shows in every reachable state (`if_shows`), also when it showed nothing before.
-/
import SvelteRender.Pkg09ControlFlow10Reqs

namespace SvelteRender.Pkg09ControlFlow10

open Pkg09ControlFlow05 (JV)

/-! ## Outros end only when they are ended -/

/-- From `S` to `S'` no outro ends. -/
def Quiet (S S' : St) : Prop := ∃ e, S'.hist = S.hist ++ e ∧ ∀ e' i, Ev.ended e' i ∉ e

theorem Quiet.refl (S : St) : Quiet S S := ⟨[], by simp, by simp⟩

theorem Quiet.trans {S S1 S2 : St} (h : Quiet S S1) (h' : Quiet S1 S2) : Quiet S S2 := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h3, h4⟩ := h'
  refine ⟨e ++ e', by rw [h3, h1, List.append_assoc], fun a i hm => ?_⟩
  exact (List.mem_append.1 hm).elim (h2 a i) (h4 a i)

theorem Quiet.emit (S : St) {e : List Ev} (h : ∀ a i, Ev.ended a i ∉ e) : Quiet S (S.emit e) := ⟨e, rfl, h⟩

theorem Quiet.next (S : St) : Quiet S S.next := ⟨[], by simp [St.next], by simp⟩

theorem instUnits_quiet {f : St → Key × Scope → St × N} (hf : ∀ S w, Quiet S (f S w).1) :
    ∀ (ws : List (Key × Scope)) (S : St), Quiet S (instUnits f S ws).1 := by
  intro ws
  induction ws with
  | nil => exact Quiet.refl
  | cons w ws ih => exact fun S => (hf S w).trans (ih _)

theorem inst_quiet (ie : Bool) (t : T) : ∀ (S : St) (sc : Scope) (inn : Option Bool), Quiet S (inst ie S sc inn t).1 := by
  induction t with
  | nil => exact fun S _ _ => Quiet.refl S
  | text e n ih => exact fun S sc inn => (Quiet.next S).trans (ih _ _ _)
  | el id dirs a n iha ihn =>
    intro S sc inn
    refine (((Quiet.next S).trans (Quiet.emit _ ?_)).trans (iha _ sc inn)).trans (ihn _ sc inn)
    intro a i h
    simp at h
  | slot k body n ihb ihn =>
    exact fun S sc inn => ((Quiet.next S).trans (instUnits_quiet (fun S' w => ihb _ S' _ _) _ _)).trans (ihn _ sc inn)

theorem upd_quiet (n : N) :
    (∀ S sc, Quiet S (upd S sc n).1) ∧ ∀ S w g, Quiet S (updUnits S w g n).1 := by
  induction n with
  | nil => exact ⟨fun S _ => Quiet.refl S, fun S _ _ => Quiet.refl S⟩
  | text m e v n ih => exact ⟨fun S sc => ih.1 S sc, fun S _ _ => Quiet.refl S⟩
  | el e id dirs a n iha ihn => exact ⟨fun S sc => (iha.1 S sc).trans (ihn.1 _ sc), fun S _ _ => Quiet.refl S⟩
  | slot b k body sc0 us n ihu ihn =>
    refine ⟨fun S sc => ?_, fun S _ _ => Quiet.refl S⟩
    rw [upd_slot]
    refine Quiet.trans ?_ (ihn.1 _ sc)
    refine (((Quiet.next S).trans (ihu.2 _ _ _)).trans
      (instUnits_quiet (fun S' x => inst_quiet _ _ _ _ _) _ _)).trans (Quiet.emit _ ?_)
    intro a i h
    simp at h
  | unit key st a n iha ihn =>
    refine ⟨fun S _ => Quiet.refl S, fun S w g => ?_⟩
    simp only [updUnits]
    split
    · refine ((Quiet.emit S ?_).trans (iha.1 _ _)).trans (ihn.2 _ w g)
      intro a i h
      cases st <;> simp [resumed] at h
    · split
      · refine (Quiet.emit S ?_).trans (ihn.2 _ w g)
        intro a i h
        simp at h
      · exact ihn.2 S w g

theorem endN_ended (xs : List (Nat × Nat)) (n : N) :
    (∀ x : Nat × Nat, .ended x.1 x.2 ∈ (endN xs n).1 → x ∈ xs) ∧
    ∀ x : Nat × Nat, .ended x.1 x.2 ∈ (endUnits xs n).1 → x ∈ xs := by
  induction n with
  | nil => simp [endN, endUnits]
  | text m e v n ih => exact ⟨ih.1, by simp [endUnits]⟩
  | el e id dirs a n iha ihn =>
    exact ⟨fun x h => (List.mem_append.1 h).elim (iha.1 x) (ihn.1 x), by simp [endUnits]⟩
  | slot b k body sc us n ihu ihn =>
    refine ⟨fun x h => ?_, by simp [endUnits]⟩
    simp only [endN, List.mem_append] at h
    rcases h with (h | h) | h
    · exact ihu.2 x h
    · simp at h
    · exact ihn.1 x h
  | unit key st a n iha ihn =>
    refine ⟨by simp [endN], fun x h => ?_⟩
    simp only [endUnits, List.mem_append] at h
    rcases h with h | h | h
    · cases st with
      | on => simp [USt.over] at h
      | leaving g t =>
        obtain ⟨y, hy, h1⟩ := List.mem_map.1 h
        injection h1 with h2 h3
        obtain rfl : y = x := Prod.ext h2 h3
        simpa using (List.mem_filter.1 hy).2
    · exact iha.1 x h
    · exact ihn.2 x h

/-- **An outro ends only by an operation that ends it.** If the outro `x` has ended after some operations, one of them is
    the end of outros among which is `x`; a flush ends no outro. -/
theorem ended_by {W : World} (h : Reach W) (ops : List Op) {x : Nat × Nat} (hx : .ended x.1 x.2 ∈ news W (run W ops)) :
    ∃ xs, .ends xs ∈ ops ∧ x ∈ xs := by
  induction ops generalizing W with
  | nil => simp [news, run] at hx
  | cons op ops ih =>
    obtain ⟨e1, h2⟩ := step_post h.inv op
    obtain ⟨_, e2, h3⟩ := run_grows (h.step op).inv ops
    have h4 : news W (run W (op :: ops)) = e1 ++ e2 := news_eq (by
      show (run (step W op) ops).S.hist = _
      rw [h3, h2.hist, List.append_assoc])
    rw [h4] at hx
    rcases List.mem_append.1 hx with hx | hx
    · cases op with
      | flush vars =>
        obtain ⟨e, h5, h6⟩ := (upd_quiet W.tree).1 W.S ⟨vars, []⟩
        have : e1 = e := List.append_cancel_left (h2.hist.symm.trans h5)
        exact absurd (this ▸ hx) (h6 _ _)
      | ends xs =>
        have : e1 = (endN xs W.tree).1 := List.append_cancel_left (h2.hist.symm.trans (ends_post h.inv xs).hist)
        exact ⟨xs, List.mem_cons_self, (endN_ended xs W.tree).1 x (this ▸ hx)⟩
    · obtain ⟨xs, h5, h6⟩ := ih (h.step op) (by rw [news_eq h3]; exact hx)
      exact ⟨xs, List.mem_cons_of_mem _ h5, h6⟩

/-! ## No removal is late -/

/-- **A unit that is being removed waits for an outro.** In every reachable state, if a unit is being removed, an outro of
    its group has not ended: one of the unit itself, or, for an item of an each block, one of an item that the same update
    removed. So a unit is not in the content any more as soon as all of them have ended, in whatever order. -/
theorem leaving_waits {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree) {u : U}
    (hu : u ∈ units s.us) {g : Nat} {t : List (Nat × Nat)} (hst : u.2.1 = .leaving g t) :
    ∃ v ∈ units s.us, ∃ t', v.2.1 = .leaving g t' ∧ t' ≠ [] ∧ (v = u ∨ (u.1.isItem = true ∧ v.1.isItem = true)) := by
  obtain ⟨v0, hg⟩ := h.inv.good
  have hok := ((good_block W.tree).1 _ hg true _ hs).1
  dsimp only at hok
  have hf := hok.waits u hu
  apply Classical.byContradiction
  intro hno
  have : finished (units s.us) u.2.1 = true := by
    refine (finished_iff _ _).2 ⟨g, t, hst, fun v hv t' ht' => ?_⟩
    apply Classical.byContradiction
    intro hne
    refine hno ⟨v, hv, t', ht', hne, ?_⟩
    rcases hok.alone u hu v hv g t t' hst ht' with h1 | h1
    · exact .inl (hok.keys.eq hv hu (Key.beq_symm h1))
    · exact .inr h1
  rw [hf] at this
  simp at this

/-! ## The end of outros does not remove shown content -/

theorem endN_back (xs : List (Nat × Nat)) (n : N) (key : Key) (fs : List Nat) (b : Nat) :
    (Shape false n → Own n → (ids n).Nodup → Has (Back key fs) n b →
      Has (Back key fs) (endN xs n).2 b ∨ .gone b ∈ (endN xs n).1) ∧
    (Shape true n → Own n → (ids n).Nodup → ∀ u ∈ units n, Has (Back key fs) u.2.2 b →
      Has (Back key fs) (endN xs u.2.2).2 b ∨ .gone b ∈ (endN xs u.2.2).1) := by
  induction n with
  | nil =>
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ u hu => by simp [units] at hu⟩
    obtain ⟨l, s, h, _⟩ := h
    simp [blocks] at h
  | text m e v n ih => exact ⟨fun h ho hd hw => ih.1 h.2 ho (List.nodup_cons.1 hd).2 hw, fun h => absurd h.1 (by simp)⟩
  | el e id dirs a n iha ihn =>
    refine ⟨fun h ho hd hw => ?_, fun h => absurd h.1 (by simp)⟩
    have hd' := List.nodup_append.1 (List.nodup_cons.1 hd).2
    rcases has_el hw with hw | hw
    · exact (iha.1 h.2.1 ho.1 hd'.1 hw).imp (fun h => has_left h _ _ _ _) (List.mem_append_left _)
    · exact (ihn.1 h.2.2 ho.2 hd'.2.1 hw).imp (fun h => has_right h _ _ _ _) (List.mem_append_right _)
  | slot b0 k body sc us n ihu ihn =>
    refine ⟨fun h ho hd hw => ?_, fun h => absurd h.1 (by simp)⟩
    have hd' := List.nodup_append.1 (List.nodup_cons.1 hd).2
    simp only [endN]
    rcases has_slot (shape_units us h.2.1) hw with ⟨rfl, a, hw, hfs⟩ | ⟨u, hu1, hw⟩ | hw
    · have hmem : endUnit xs (key, .on, a) ∈ (endUnits xs us).2 := by
        rw [endUnits_eq]; exact List.mem_map_of_mem hw
      exact .inl (has_here ⟨(endN xs a).2, mem_sweep.2 ⟨hmem, rfl⟩, by rw [endN_frame]; exact hfs⟩)
    · have hmem : endUnit xs u ∈ (endUnits xs us).2 := by
        rw [endUnits_eq]; exact List.mem_map_of_mem hu1
      cases hf : finished (endUnits xs us).2 (endUnit xs u).2.1 with
      | false =>
        exact (ihu.2 h.2.1 ho.1 hd'.1 u hu1 hw).imp (fun h => has_unit (mem_sweep.2 ⟨hmem, hf⟩) h)
          (fun hev => List.mem_append_left _ (List.mem_append_left _ ((endUnits_evs xs us u hu1).2 _ hev)))
      | true =>
        exact .inr (List.mem_append_left _ (end_swept xs h.2.1 ho.1 hd'.1 hu1 hf _ (has_ids hw)))
    · exact (ihn.1 h.2.2 ho.2 hd'.2.1 hw).imp (fun h => has_next h _ _ _ _ _) (List.mem_append_right _)
  | unit key st a n iha ihn =>
    refine ⟨fun h => absurd h.1 (by simp), fun h ho hd u hu hw => ?_⟩
    have hd' := List.nodup_append.1 hd
    rcases List.mem_cons.1 hu with rfl | hu
    · exact iha.1 h.2.1 ho.2.1 hd'.1 hw
    · exact ihn.2 h.2.2 ho.2.2 hd'.2.1 u hu hw

/-- **The end of outros never removes a shown unit.** A unit that is shown, such as one that was selected again (`Kept`),
    stays shown with the same nodes when any outros end, in any number of operations, also those that were aborted;
    unless its block is destroyed with a unit around it, which was being removed. A flush keeps it if its block still
    selects it (`unit_kept`). -/
theorem shown_stays {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree) {key : Key} {a : N}
    (hu : (key, .on, a) ∈ units s.us) (xss : List (List (Nat × Nat))) :
    (∃ l' s' a', (l', s') ∈ blocks true (run W (xss.map .ends)).tree ∧ s'.b = s.b ∧ (key, .on, a') ∈ units s'.us ∧
      frame a' = frame a) ∨ .gone s.b ∈ news W (run W (xss.map .ends)) := by
  have main : ∀ (xss : List (List (Nat × Nat))) {W : World}, Reach W → Has (Back key (frame a)) W.tree s.b →
      Has (Back key (frame a)) (run W (xss.map .ends)).tree s.b ∨ .gone s.b ∈ news W (run W (xss.map .ends)) := by
    intro xss
    induction xss with
    | nil => exact fun _ h => .inl h
    | cons xs xss ih =>
      intro W h hw
      have hi := h.inv
      have h2 := ends_post hi xs
      obtain ⟨_, e2, h3⟩ := run_grows (h.step (.ends xs)).inv (xss.map .ends)
      have h4 : news W (run W ((xs :: xss).map .ends)) = (endN xs W.tree).1 ++ e2 := news_eq (by
        show (run (step W (.ends xs)) (xss.map .ends)).S.hist = _
        rw [h3, show (step W (.ends xs)).S.hist = _ from h2.hist, List.append_assoc])
      rw [h4]
      rcases (endN_back xs W.tree key (frame a) s.b).1 hi.own.1 hi.own.2 hi.nd hw with h5 | h5
      · rcases ih (h.step (.ends xs)) h5 with h6 | h6
        · exact .inl h6
        · rw [news_eq h3] at h6
          exact .inr (List.mem_append_right _ h6)
      · exact .inr (List.mem_append_left _ h5)
  rcases main xss h ⟨l, s, hs, rfl, a, hu, rfl⟩ with ⟨l', s', h1, h2, a', h3, h4⟩ | h1
  · exact .inl ⟨l', s', a', h1, h2, h3, h4⟩
  · exact .inr h1

/-! ## What an if block shows -/

/-- In every reachable state, after the mount, any flush and any end of outros, an if block shows an instance, up to date, of
    the fragment that its tests select (`if_wants`) and nothing else; nothing if they select nothing. The tests are those
    of the last run of the block, for a shown block with the current values (`shown_scope`). -/
theorem if_shows {W : World} (h : Reach W) {l : Bool} {s : Blk} (hs : (l, s) ∈ blocks true W.tree)
    {tests : List Expr} {els : Bool} (hk : s.k = .ifs tests els) :
    (∀ x ∈ (Kind.ifs tests els).wants s.sc, ∃ u ∈ units s.us, u.2.1 = .on ∧ (x.1 == u.1) = true ∧
      Inst u.2.2 (s.body u.1.body) ∧ Good W.S.nid s.sc u.2.2) ∧
    (∀ u ∈ units s.us, u.2.1 = .on → ∃ x ∈ (Kind.ifs tests els).wants s.sc, (x.1 == u.1) = true) ∧
    ∀ u ∈ units s.us, ∀ v ∈ units s.us, u.2.1 = .on → v.2.1 = .on → u = v := by
  obtain ⟨v0, hg⟩ := h.inv.good
  obtain ⟨hok, hgu⟩ := (good_block W.tree).1 _ hg true _ hs
  dsimp only at hok hgu
  rw [hk] at hok hgu
  have hun := (goodU_units _ hgu).2
  have hsel : ∀ u ∈ units s.us, u.2.1 = .on → ∃ x ∈ (Kind.ifs tests els).wants s.sc, (x.1 == u.1) = true ∧
      Good W.S.nid s.sc u.2.2 := by
    intro u hu hon
    have h1 := hun u hu
    unfold UnitOk at h1
    rw [hon] at h1
    obtain ⟨sc', h2, h3⟩ := h1
    obtain ⟨x, hx, h4, h5⟩ := sel_some h2
    have h6 := ((if_wants _ _ _ _).1 hx).1
    rw [h5] at h6
    exact ⟨x, hx, h4, h6 ▸ h3⟩
  have one : ∀ x ∈ (Kind.ifs tests els).wants s.sc, ∀ y ∈ (Kind.ifs tests els).wants s.sc, x = y := by
    intro x hx y hy
    simp only [Kind.wants] at hx hy
    split at hx
    · rename_i i hi
      rw [hi] at hy
      rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
    · rename_i hi
      rw [hi] at hy
      dsimp only at hy
      split at hx
      · rename_i he
        rw [ite_eq_left he] at hy
        rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
      · simp at hx
  refine ⟨fun x hx => ?_, fun u hu hon => ?_, fun u hu v hv hon hon' => ?_⟩
  · obtain ⟨u, hu, hon, h1⟩ := hok.shown x hx
    obtain ⟨_, _, _, h2⟩ := hsel u hu hon
    exact ⟨u, hu, hon, h1, unit_inst h hs u hu, h2⟩
  · obtain ⟨x, hx, h1, _⟩ := hsel u hu hon
    exact ⟨x, hx, h1⟩
  · obtain ⟨x, hx, h1, _⟩ := hsel u hu hon
    obtain ⟨y, hy, h2, _⟩ := hsel v hv hon'
    rw [one y hy x hx] at h2
    exact hok.keys.eq hu hv (Key.beq_trans (Key.beq_symm h1) h2)

end SvelteRender.Pkg09ControlFlow10
