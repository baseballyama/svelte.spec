/-
  Annex D.6 (SvelteRender), work package 12-events-08: an update leaves only items whose keys are present.

  `Fresh σ ctx E`: every block around a unit of `E`, apart from those in `ctx`, has the key of the item that
  contains the unit in the state `σ`. `upd_keys` and `round_keys` state it for the units after an update and after
  a round of a Flush, for the state in which it began; an update does not change the state.
-/
import SvelteRender.Pkg12Events08World

namespace SvelteRender.Pkg12Events08

open SvelteRender.Pkg12Events02 (eventAttributeTarget)
open SvelteRender.Pkg12Events05 (Obj Status defers)

/-! ## The state during an update -/

theorem removes_sig : ∀ (rs : List Ref) (m : M), (rs.foldl removeRef m).sig = m.sig
  | [], _ => rfl
  | r :: rs, m => (removes_sig rs (removeRef m r)).trans rfl

theorem applyKeys_sig {dl : String → Bool} {reg tear : Bool} {u x : Nat} {prev new : Merged} :
    ∀ (ks : List String) (s : M × List Ref), (ks.foldl (applyKey dl reg tear u x prev new) s).1.sig = s.1.sig
  | [], _ => rfl
  | k :: ks, s => by
    refine (applyKeys_sig ks _).trans ?_
    unfold applyKey addManaged
    split
    · rfl
    split
    · rfl
    split
    · exact removes_sig _ _
    · split <;> rfl
    · rfl

theorem applyAttrs_sig {dl : String → Bool} {reg tear : Bool} {u x : Nat} {prev new : Merged} (s : M × List Ref) :
    (applyAttrs dl reg tear u x prev new s).1.sig = s.1.sig := applyKeys_sig (evKeys prev new) s

theorem destroy_sig (L : Live) (m : M) : (destroy L m).sig = m.sig := by
  have : ∀ (xs : List Nat) (m : M), (xs.foldl (fun m x => m.op (.remove x)) m).sig = m.sig := by
    intro xs
    induction xs with
    | nil => intro m; rfl
    | cons x xs ih => intro m; exact (ih _).trans rfl
  exact (this _ _).trans (removes_sig _ _)

/-! ## The keys of the items -/

/-- See the head of this file. -/
def Fresh (σ : Nat → Bool) (ctx : List (Keys × String)) (E : List It) : Prop :=
  ∀ i ∈ E, ∀ c ∈ i.ctx, c ∈ ctx ∨ c.2 ∈ c.1 σ

theorem Fresh.append {σ : Nat → Bool} {ctx : List (Keys × String)} {A B : List It} (a : Fresh σ ctx A)
    (b : Fresh σ ctx B) : Fresh σ ctx (A ++ B) :=
  fun i hi => (List.mem_append.mp hi).elim (a i) (b i)

theorem Fresh.cons {σ : Nat → Bool} {ctx : List (Keys × String)} {A : List It} {i : It} (h : i.ctx = ctx)
    (a : Fresh σ ctx A) : Fresh σ ctx (i :: A) := fun j hj c hc => by
  rcases List.mem_cons.mp hj with rfl | hj
  · exact .inl (h ▸ hc)
  · exact a j hj c hc

theorem Fresh.nil {σ : Nat → Bool} {ctx : List (Keys × String)} : Fresh σ ctx [] := fun _ h => by cases h

/-- An item whose key is present. -/
theorem Fresh.item {σ : Nat → Bool} {ctx : List (Keys × String)} {K : Keys} {k : String} {A : List It}
    (h : k ∈ K σ) (a : Fresh σ ((K, k) :: ctx) A) : Fresh σ ctx A := fun i hi c hc => by
  rcases a i hi c hc with hc | hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr h
    · exact .inl hc
  · exact .inr hc

theorem buildItems_keys {b : String → M → M × Live × Status}
    (hb : ∀ k m K ctx, (b k m).1.sig = m.sig ∧ Fresh m.sig ctx (flat K ctx (b k m).2.1)) :
    ∀ (ks : List String) (m : M) (K : Keys) (ctx : List (Keys × String)), (∀ k ∈ ks, k ∈ K m.sig) →
      (buildItems b ks m).1.sig = m.sig ∧ Fresh m.sig ctx (flat K ctx (buildItems b ks m).2.1)
  | [], _, _, _, _ => ⟨rfl, Fresh.nil⟩
  | k :: ks, m, K, ctx, h => by
    obtain ⟨s1, f1⟩ := hb k m K ((K, k) :: ctx)
    have f1 := f1.item (h k (List.mem_cons_self ..))
    simp only [buildItems]
    split
    · obtain ⟨s2, f2⟩ := buildItems_keys hb ks (b k m).1 K ctx
        (fun j hj => by rw [s1]; exact h j (List.mem_cons_of_mem _ hj))
      rw [s1] at s2 f2
      exact ⟨s2, f1.append f2⟩
    · exact ⟨s1, f1.append Fresh.nil⟩

theorem build_keys (dl : String → Bool) (hyd : Bool) (T : Tm) : ∀ (p : Nat) (m : M) (K : Keys)
    (ctx : List (Keys × String)), (build dl hyd T p m).1.sig = m.sig ∧
      Fresh m.sig ctx (flat K ctx (build dl hyd T p m).2.1) := by
  induction T with
  | nil => intros; exact ⟨rfl, Fresh.nil⟩
  | fail r _ => intros; exact ⟨rfl, Fresh.nil⟩
  | mismatch r ih =>
    intro p m K ctx
    simp only [build]
    split
    · exact ⟨rfl, Fresh.nil⟩
    · exact ih p m K ctx
  | el d c r ihc ihr =>
    intro p m K ctx
    simp only [build]
    generalize ha : applyAttrs dl true (isMedia d.tag) m.next m.doc.size [] (d.attrs.obj m.sig) (newEl p d.key m, []) = a
    have sa : a.1.sig = m.sig := by rw [← ha, applyAttrs_sig]; rfl
    obtain ⟨s1, f1⟩ := ihc m.doc.size a.1 K ctx
    rw [sa] at s1 f1
    split
    · obtain ⟨s2, f2⟩ := ihr p (build dl hyd c m.doc.size a.1).1 K ctx
      rw [s1] at s2 f2
      exact ⟨s2, Fresh.cons rfl (f1.append f2)⟩
    · exact ⟨s1, Fresh.cons rfl (f1.append Fresh.nil)⟩
  | special o as r ihr =>
    intro p m K ctx
    simp only [build]
    generalize ha : applyAttrs dl false true m.next o.node [] (plainObj as) ({ m with next := m.next + 1 }, []) = a
    have sa : a.1.sig = m.sig := by rw [← ha, applyAttrs_sig]
    obtain ⟨s1, f1⟩ := ihr p a.1 K ctx
    rw [sa] at s1 f1
    exact ⟨s1, Fresh.cons rfl f1⟩
  | blk keys body r ihb ihr =>
    intro p m K ctx
    obtain ⟨s1, f1⟩ := buildItems_keys (b := fun k m => build dl hyd (body k) p m)
      (fun k m K ctx => ihb k p m K ctx) (keys m.sig).eraseDups m keys ctx (fun k hk => List.mem_eraseDups.mp hk)
    simp only [build]
    split
    · obtain ⟨s2, f2⟩ := ihr p _ K ctx
      rw [s1] at s2 f2
      exact ⟨s2, f1.append f2⟩
    · exact ⟨s1, f1.append Fresh.nil⟩

/-- **After an update every block has exactly items of present keys**: the items of the other keys are destroyed,
    also when an expression threw (sec-if-block, sec-each-block, sec-key-block, sec-svelte-element). -/
theorem upd_keys (dl : String → Bool) (L : Live) : ∀ (ks : List String) (p : Nat) (m : M) (K : Keys)
    (ctx : List (Keys × String)), (∀ k ∈ ks, k ∈ K m.sig) →
    (upd dl L ks p m).1.sig = m.sig ∧ Fresh m.sig ctx (flat K ctx (upd dl L ks p m).2.1) := by
  induction L with
  | nil => intros; exact ⟨rfl, Fresh.nil⟩
  | el u x d ran obj tds b r ihb ihr =>
    intro ks p m K ctx h
    simp only [upd]
    generalize ha : applyAttrs dl true (isMedia d.tag) u x obj (d.attrs.obj m.sig) (m, tds) = a
    have sa : a.1.sig = m.sig := by rw [← ha, applyAttrs_sig]
    obtain ⟨s1, f1⟩ := ihb [] x a.1 K ctx (fun k hk => by cases hk)
    rw [sa] at s1 f1
    obtain ⟨s2, f2⟩ := ihr ks p (upd dl b [] x a.1).1 K ctx (by rw [s1]; exact h)
    rw [s1] at s2 f2
    exact ⟨s2, Fresh.cons rfl (f1.append f2)⟩
  | sp u o as tds r ihr =>
    intro ks p m K ctx h
    obtain ⟨s1, f1⟩ := ihr ks p m K ctx h
    exact ⟨s1, Fresh.cons rfl f1⟩
  | blk keys body its r ihi ihr =>
    intro ks p m K ctx h
    simp only [upd]
    obtain ⟨s1, f1⟩ := ihi (keys m.sig).eraseDups p m keys ctx (fun k hk => List.mem_eraseDups.mp hk)
    generalize upd dl its (keys m.sig).eraseDups p m = q at s1 f1 ⊢
    obtain ⟨s2, f2⟩ := buildItems_keys (b := fun k m => build dl false (body k) p m)
      (fun k m K ctx => build_keys dl false (body k) p m K ctx)
      ((keys m.sig).eraseDups.filter fun k => !its.itemKeys.contains k) q.1 keys ctx
      (fun k hk => by rw [s1]; exact List.mem_eraseDups.mp (List.mem_filter.mp hk).1)
    have happ := flat_app (b := fun k m => build dl false (body k) p m) keys ctx q.2.1
      ((keys m.sig).eraseDups.filter fun k => !its.itemKeys.contains k) q.1
    generalize buildItems (fun k m => build dl false (body k) p m)
      ((keys m.sig).eraseDups.filter fun k => !its.itemKeys.contains k) q.1 = n at s2 f2 happ ⊢
    rw [s1] at s2 f2
    by_cases hok : n.2.2 = .ok
    · simp only [hok, ite_true]
      obtain ⟨s3, f3⟩ := ihr ks p n.1 K ctx (by rw [s2]; exact h)
      rw [s2] at s3 f3
      refine ⟨s3, Fresh.append ?_ f3⟩
      rw [happ]; exact f2.append f1
    · simp only [hok, ite_false]
      have sd : (destroy n.2.1 n.1).sig = m.sig := (destroy_sig _ _).trans s2
      obtain ⟨s3, f3⟩ := ihr ks p (destroy n.2.1 n.1) K ctx (by rw [sd]; exact h)
      rw [sd] at s3 f3
      exact ⟨s3, f1.append f3⟩
  | item k b r ihb ihr =>
    intro ks p m K ctx h
    simp only [upd]
    split
    · rename_i hk
      obtain ⟨s1, f1⟩ := ihb [] p m K ((K, k) :: ctx) (fun k hk => by cases hk)
      obtain ⟨s2, f2⟩ := ihr ks p (upd dl b [] p m).1 K ctx (by rw [s1]; exact h)
      rw [s1] at s2 f2
      exact ⟨s2, (f1.item (h k (List.contains_iff_mem.mp hk))).append f2⟩
    · have sd := destroy_sig b m
      obtain ⟨s2, f2⟩ := ihr ks p (destroy b m) K ctx (by rw [sd]; exact h)
      rw [sd] at s2 f2
      exact ⟨s2, f2⟩

theorem updAll_keys {dl : String → Bool} : ∀ (ts : List Mt) (m : M),
    (updAll dl ts m).1.sig = m.sig ∧ Fresh m.sig [] (unitsOf (updAll dl ts m).2.1)
  | [], _ => ⟨rfl, Fresh.nil⟩
  | t :: ts, m => by
    obtain ⟨s1, f1⟩ := upd_keys dl t.live [] t.root m noKeys [] (fun k hk => by cases hk)
    obtain ⟨s2, f2⟩ := updAll_keys (dl := dl) ts (upd dl t.live [] t.root m).1
    rw [s1] at s2 f2
    exact ⟨s2, f1.append f2⟩

/-- **A round of a Flush** leaves only units in items whose keys the blocks have in the state in which the round
    began. -/
theorem round_keys {dl : String → Bool} {W : World} : ∀ i ∈ (round dl W).units, ∀ c ∈ i.ctx, c.2 ∈ c.1 W.m.sig := by
  have f := (updAll_keys (dl := dl) W.mounts (drain W.m)).2
  have e : (round dl W).units = unitsOf (updAll dl W.mounts (drain W.m)).2.1 := by
    unfold round World.units
    simp only
    split
    · exact units_ranAll _
    · rfl
  intro i hi c hc
  rw [e] at hi
  exact (f i hi c hc).elim (fun h => by cases h) id

end SvelteRender.Pkg12Events08
