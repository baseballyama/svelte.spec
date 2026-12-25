/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the destruction of finished and failed content keeps
  the invariant (sec-destroyeffect, sec-outros, sec-invokeerrorboundary).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03Create

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend tOfL tOfU truthy)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- A destruction: runs are aborted, the managers in `D` stop existing, and an element leaves the
    document only when none of its managers exists any more. -/
structure Dk (u u' : UState F) (D : Nat → Prop) : Prop where
  env : u'.env = u.env
  failed : u'.failed = u.failed
  info : u'.info = u.info
  mlen : u'.mgrs.length = u.mgrs.length
  mg : ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → ∃ y : UMgr, u.mgrs[m]? = some y ∧ y'.el = y.el ∧ y'.dir = y.dir ∧
    y'.cfg = y.cfg ∧ y'.introRun = y.introRun ∧ y'.outroRun = y.outroRun ∧ (y'.alive = y.alive ∨ D m ∧ y'.alive = false)
  rlen : u'.runs.length = u.runs.length
  rg : ∀ (r : Nat) (x' : URun F), u'.runs[r]? = some x' → ∃ x : URun F, u.runs[r]? = some x ∧ RKeep x x' ∧ x'.phase = x.phase
  els : ∀ e ∈ u.els, e ∈ u'.els ∨ ∀ (m : Nat) (y : UMgr), u'.mgrs[m]? = some y → y.el = e → y.alive = false

theorem Dk.of_eq {u u' : UState F} (h1 : u'.env = u.env) (h2 : u'.failed = u.failed) (h3 : u'.info = u.info)
    (h4 : u'.mgrs = u.mgrs) (h5 : u'.runs = u.runs) (h6 : u'.els = u.els) (D : Nat → Prop) : Dk u u' D :=
  ⟨h1, h2, h3, by rw [h4], fun m y h => ⟨y, by rw [← h4]; exact h, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, by rw [h5],
    fun r x h => ⟨x, by rw [← h5]; exact h, .rfl' x, rfl⟩, fun e h => .inl (by rw [h6]; exact h)⟩

theorem Dk.mono {u u' : UState F} {D D' : Nat → Prop} (h : Dk u u' D) (hd : ∀ m, D m → D' m) : Dk u u' D' :=
  ⟨h.env, h.failed, h.info, h.mlen, fun m y' hy => by
      obtain ⟨y, a, b, c, d, e, f, g⟩ := h.mg m y' hy
      exact ⟨y, a, b, c, d, e, f, g.imp id (fun g => ⟨hd m g.1, g.2⟩)⟩, h.rlen, h.rg, h.els⟩

theorem Dk.trans {u1 u2 u3 : UState F} {D : Nat → Prop} (h1 : Dk u1 u2 D) (h2 : Dk u2 u3 D) : Dk u1 u3 D := by
  refine ⟨h2.env.trans h1.env, h2.failed.trans h1.failed, h2.info.trans h1.info, h2.mlen.trans h1.mlen, fun m y3 h => ?_,
    h2.rlen.trans h1.rlen, fun r x3 h => ?_, fun e he => ?_⟩
  · obtain ⟨y2, e2, a, b, c, d, e, f⟩ := h2.mg m y3 h
    obtain ⟨y1, e1, a', b', c', d', e', f'⟩ := h1.mg m y2 e2
    refine ⟨y1, e1, a.trans a', b.trans b', c.trans c', d.trans d', e.trans e', ?_⟩
    rcases f with f | f
    · rw [f]; exact f'
    · exact .inr f
  · obtain ⟨x2, e2, a, b⟩ := h2.rg r x3 h
    obtain ⟨x1, e1, a', b'⟩ := h1.rg r x2 e2
    exact ⟨x1, e1, a'.trans a, b.trans b'⟩
  · rcases h1.els e he with h | h
    · exact h2.els e h
    · right
      intro m y3 hy he
      obtain ⟨y2, e2, a, b, c, d, e, f⟩ := h2.mg m y3 hy
      have := h m y2 e2 (a.symm.trans he)
      rcases f with f | f
      · rw [f]; exact this
      · exact f.2

theorem dk_abort (u : UState F) (r : Nat) (D : Nat → Prop) : Dk u (MotionU.abortRun u r) D := by
  refine ⟨rfl, rfl, rfl, rfl, fun m y h => ⟨y, h, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, by simp [MotionU.abortRun, UState.setRun],
    fun i x' h => ?_, fun e h => .inl h⟩
  obtain ⟨x, h1, rfl⟩ := setRun_get h
  refine ⟨x, h1, ?_⟩
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, id, fun h => (by cases h), id⟩, rfl⟩
  · exact ⟨.rfl' x, rfl⟩

theorem dk_abortOpt (u : UState F) (o : Option Nat) (D : Nat → Prop) : Dk u (MotionU.abortOpt u o) D := by
  cases o with
  | none => exact .of_eq rfl rfl rfl rfl rfl rfl D
  | some r => exact dk_abort u r D

theorem dk_dead (u : UState F) (m : Nat) : Dk u (u.setMgr m (fun x => { x with alive := false })) (· = m) ∧
    ∀ y : UMgr, (u.setMgr m (fun x => { x with alive := false })).mgrs[m]? = some y → y.alive = false := by
  constructor
  · refine ⟨rfl, rfl, rfl, by simp [UState.setMgr], fun m' y' h => ?_, rfl, fun i x h => ⟨x, h, .rfl' x, rfl⟩, fun e h => .inl h⟩
    simp only [UState.setMgr, List.getElem?_modify] at h
    cases hx : u.mgrs[m']? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
      refine ⟨x, rfl, ?_⟩
      rw [← h]
      by_cases e : m = m'
      · subst e; simp
      · simp [e]
  · intro y h
    simp only [UState.setMgr, List.getElem?_modify] at h
    cases hx : u.mgrs[m]? with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      simp only [Option.map_eq_map, Option.map_some, Option.some.injEq, ↓reduceIte] at h
      rw [← h]

/-- The managers of element `iid` that exist are among `ms`. -/
def Own (u : UState F) (iid : Nat) (ms : List Nat) : Prop :=
  ∀ (m : Nat) (y : UMgr), u.mgrs[m]? = some y → y.alive = true → y.el = iid → m ∈ ms

theorem Own.next {u u' : UState F} {D : Nat → Prop} (h : Dk u u' D) {iid : Nat} {ms : List Nat} (o : Own u iid ms) :
    Own u' iid ms := by
  intro m y' hy ha he
  obtain ⟨y, a, b, _, _, _, _, f⟩ := h.mg m y' hy
  refine o m y a ?_ (b.symm.trans he)
  rcases f with f | f
  · rw [← f]; exact ha
  · rw [f.2] at ha; cases ha

theorem dk_anim (u1 : UState F) (iid : Nat) (D : Nat → Prop) : Dk u1 (match u1.anims.lookup iid with
      | some r => { MotionU.abortRun u1 r with anims := u1.anims.filter (·.1 != iid) }
      | none => u1) D := by
  split
  · rename_i r _
    exact (dk_abort u1 r D).trans (.of_eq (u := MotionU.abortRun u1 r) (u' := { MotionU.abortRun u1 r with anims := u1.anims.filter (·.1 != iid) }) rfl rfl rfl rfl rfl rfl D)
  · exact .of_eq rfl rfl rfl rfl rfl rfl _

theorem dk_td (u2 : UState F) (view : List (Nat × Val)) (iid : Nat) (D : Nat → Prop) : Dk u2 (match (MotionU.infoOf u2 iid).2.2 with
      | some w => u2.addLog iid (.teardown (MotionU.seen u2 view w))
      | none => u2) D := by
  split
  · rename_i w _
    exact .of_eq (u := u2) (u' := u2.addLog iid (.teardown (MotionU.seen u2 view w))) rfl rfl rfl rfl rfl rfl D
  · exact .of_eq rfl rfl rfl rfl rfl rfl _

theorem dk_out (u3 : UState F) (iid : Nat) {ms : List Nat} (o : Own u3 iid ms)
    (hd : ∀ m ∈ ms, ∀ y : UMgr, u3.mgrs[m]? = some y → y.alive = false) (D : Nat → Prop) :
    Dk u3 { u3 with els := u3.els.filter (· != iid), inert := u3.inert.filter (· != iid), fixed := u3.fixed.filter (· != iid) } D := by
  refine ⟨rfl, rfl, rfl, rfl, fun m y h => ⟨y, h, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, rfl,
    fun r x h => ⟨x, h, .rfl' x, rfl⟩, fun e he => ?_⟩
  by_cases e' : e = iid
  · right
    subst e'
    intro m y hy hel
    cases ha : y.alive with
    | false => rfl
    | true => rw [← ha]; exact hd m (o m y hy ha hel) y hy
  · left
    exact List.mem_filter.mpr ⟨he, by simpa using e'⟩

theorem dk_el (u : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) (o : Own u iid ms) :
    Dk u (MotionU.destroyEl u view iid ms) (· ∈ ms) := by
  have loop : ∀ (l : List Nat) (u : UState F), Dk u (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u) (· ∈ l) ∧
      ∀ m ∈ l, ∀ y : UMgr, (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u).mgrs[m]? = some y → y.alive = false := by
    intro l
    induction l with
    | nil => intro u; exact ⟨.of_eq rfl rfl rfl rfl rfl rfl _, fun _ h => by cases h⟩
    | cons m l ih =>
      intro u
      rw [List.foldl_cons]
      dsimp only
      have h1 : Dk u (match u.mgr? m with
          | some x => MotionU.abortOpt (MotionU.abortOpt u x.introRun) x.outroRun
          | none => u) (· = m) := by
        split
        · exact (dk_abortOpt _ _ _).trans (dk_abortOpt _ _ _)
        · exact .of_eq rfl rfl rfl rfl rfl rfl _
      generalize (match u.mgr? m with
          | some x => MotionU.abortOpt (MotionU.abortOpt u x.introRun) x.outroRun
          | none => u) = u1 at h1
      obtain ⟨h2, d2⟩ := dk_dead u1 m
      obtain ⟨h3, d3⟩ := ih (u1.setMgr m (fun x => { x with alive := false }))
      refine ⟨((h1.trans h2).mono (fun m' e => by rw [e]; exact List.mem_cons_self ..)).trans (h3.mono (fun _ => List.mem_cons_of_mem _)), fun m' hm y hy => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨y', a, _, _, _, _, _, f⟩ := h3.mg _ y hy
        rcases f with f | f
        · rw [f]; exact d2 y' a
        · exact f.2
      · exact d3 m' hm y hy
  obtain ⟨h1, d1⟩ := loop ms u
  have key : ∀ u1 : UState F, Dk u u1 (· ∈ ms) → (∀ m ∈ ms, ∀ y : UMgr, u1.mgrs[m]? = some y → y.alive = false) →
      Dk u (let u2 := match u1.anims.lookup iid with
        | some r => { MotionU.abortRun u1 r with anims := u1.anims.filter (·.1 != iid) }
        | none => u1
      let u3 := match (MotionU.infoOf u2 iid).2.2 with
        | some w => u2.addLog iid (.teardown (MotionU.seen u2 view w))
        | none => u2
      { u3 with els := u3.els.filter (· != iid), inert := u3.inert.filter (· != iid), fixed := u3.fixed.filter (· != iid) }) (· ∈ ms) := by
    intro u1 h1 d1
    have h3 := (dk_anim u1 iid (· ∈ ms)).trans (dk_td _ view iid _)
    have h13 := h1.trans h3
    exact h13.trans (dk_out _ iid (o.next h13) (fun m hm y hy => by
      obtain ⟨y2, a, _, _, _, _, _, f⟩ := h3.mg m y hy
      rcases f with f | f
      · rw [f]; exact d1 m hm y2 a
      · exact f.2) _)
  exact key _ h1 d1

/-- Every element of the items has all its managers. -/
def Owns (u : UState F) (l : List It) : Prop := ∀ iid ms, .node iid ms ∈ l → Own u iid ms
theorem Owns.next {u u' : UState F} {D : Nat → Prop} (h : Dk u u' D) {l : List It} (o : Owns u l) : Owns u' l :=
  fun iid ms hi => (o iid ms hi).next h
theorem Owns.left {u : UState F} {a b : List It} (o : Owns u (a ++ b)) : Owns u a := fun i ms h => o i ms (List.mem_append_left _ h)
theorem Owns.right {u : UState F} {a b : List It} (o : Owns u (a ++ b)) : Owns u b := fun i ms h => o i ms (List.mem_append_right _ h)

/-- The pending removal of a unit is cancelled when an enclosing unit is destroyed. -/
def unlive (u : UState F) : USt → UState F
  | .leaving p => u.setPend p (fun x => { x with live := false })
  | .on => u

theorem dk_unlive (u : UState F) (st : USt) (D : Nat → Prop) : Dk u (unlive u st) D := by
  cases st with
  | on => exact .of_eq rfl rfl rfl rfl rfl rfl _
  | leaving p => exact .of_eq (u := u) (u' := u.setPend p (fun x => { x with live := false })) rfl rfl rfl rfl rfl rfl _

mutual
theorem dk_L (view : List (Nat × Val)) : ∀ (l : List INode) (u : UState F), Owns u (itsL l) →
    Dk u (MotionU.destroyL u view l) (· ∈ mansI (itsL l))
  | [], u, _ => by rw [MotionU.destroyL]; exact .of_eq rfl rfl rfl rfl rfl rfl _
  | .el iid ms kids :: rest, u, o => by
    rw [MotionU.destroyL]
    rw [itsL] at o ⊢
    have h1 := dk_el u view iid ms (o iid ms (by simp))
    have h2 := dk_L view kids _ (o.right.left.next h1)
    have h3 := dk_L view rest _ ((o.right.right.next h1).next h2)
    rw [mansI_append, mansI_append]
    refine ((h1.mono (fun m h => ?_)).trans (h2.mono (fun m h => ?_))).trans (h3.mono (fun m h => ?_))
    · exact List.mem_append_left _ (by simpa [mansI, It.ms] using h)
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  | .slot sc us :: rest, u, o => by
    rw [MotionU.destroyL]
    rw [itsL] at o ⊢
    have h1 := dk_U view us u o.left
    have h2 := dk_L view rest _ (o.right.next h1)
    rw [mansI_append]
    exact (h1.mono (fun m h => List.mem_append_left _ h)).trans (h2.mono (fun m h => List.mem_append_right _ h))
theorem dk_U (view : List (Nat × Val)) : ∀ (l : List IUnit) (u : UState F), Owns u (itsU l) →
    Dk u (MotionU.destroyU u view l) (· ∈ mansI (itsU l))
  | [], u, _ => by rw [MotionU.destroyU]; exact .of_eq rfl rfl rfl rfl rfl rfl _
  | .mk k st g kids :: rest, u, o => by
    have e : MotionU.destroyU u view (.mk k st g kids :: rest) =
        MotionU.destroyU (MotionU.destroyL (unlive u st) view kids) view rest := by
      cases st <;> simp [MotionU.destroyU, unlive]
    rw [e]
    rw [itsU] at o ⊢
    have h0 := dk_unlive u st (· ∈ mansI (lvI kids st ++ itsL kids ++ itsU rest))
    refine h0.trans ?_
    have o1 := o.next h0
    generalize unlive u st = u1 at o1
    have h1 := dk_L view kids u1 o1.left.right
    have h2 := dk_U view rest _ (o1.right.next h1)
    rw [mansI_append, mansI_append]
    exact (h1.mono (fun m h => List.mem_append_left _ (List.mem_append_right _ h))).trans
      (h2.mono (fun m h => List.mem_append_right _ h))
end

/-! ## Destroying the finished units -/

/-- The items that a destruction leaves. -/
structure Sw (u u' : UState F) (a a' : List It) : Prop where
  dk : ∃ D, Dk u u' D ∧ ∀ m, D m → m ∈ mansI a ∧ m ∉ mansI a'
  sub : (mansI a').Sublist (mansI a)
  node : ∀ iid ms, .node iid ms ∈ a' → .node iid ms ∈ a
  lv : ∀ k', .lv k' ∈ a' → ∃ k, .lv k ∈ a ∧ ∀ (w : UState F) d, tOfL w d k' = tOfL w d k

theorem Sw.refl (u : UState F) (a : List It) : Sw u u a a :=
  ⟨⟨fun _ => False, .of_eq rfl rfl rfl rfl rfl rfl _, fun _ h => h.elim⟩, List.Sublist.refl _, fun _ _ h => h, fun k h => ⟨k, h, fun _ _ => rfl⟩⟩

theorem Sw.seq {u1 u2 u3 : UState F} {a a' b b' : List It} (hn : (mansI (a ++ b)).Nodup) (h1 : Sw u1 u2 a a')
    (h2 : Sw u2 u3 b b') : Sw u1 u3 (a ++ b) (a' ++ b') := by
  obtain ⟨D1, k1, d1⟩ := h1.dk
  obtain ⟨D2, k2, d2⟩ := h2.dk
  rw [mansI_append] at hn
  have hdis := (List.nodup_append.mp hn).2.2
  refine ⟨⟨fun m => D1 m ∨ D2 m, (k1.mono (fun _ => .inl)).trans (k2.mono (fun _ => .inr)), fun m hm => ?_⟩, ?_, fun iid ms h => ?_, fun k' h => ?_⟩
  · rw [mansI_append, mansI_append, List.mem_append, List.mem_append, _root_.not_or]
    rcases hm with hm | hm
    · exact ⟨.inl (d1 m hm).1, (d1 m hm).2, fun h => hdis m (d1 m hm).1 m (h2.sub.subset h) rfl⟩
    · exact ⟨.inr (d2 m hm).1, fun h => hdis m (h1.sub.subset h) m (d2 m hm).1 rfl, (d2 m hm).2⟩
  · rw [mansI_append, mansI_append]; exact h1.sub.append h2.sub
  · exact List.mem_append.mpr ((List.mem_append.mp h).imp (h1.node iid ms) (h2.node iid ms))
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨k, a, b⟩ := h1.lv k' h; exact ⟨k, List.mem_append_left _ a, b⟩
    · obtain ⟨k, a, b⟩ := h2.lv k' h; exact ⟨k, List.mem_append_right _ a, b⟩

theorem nodup_l {a b : List It} (h : (mansI (a ++ b)).Nodup) : (mansI a).Nodup := by
  rw [mansI_append] at h; exact (List.nodup_append.mp h).1
theorem nodup_r {a b : List It} (h : (mansI (a ++ b)).Nodup) : (mansI b).Nodup := by
  rw [mansI_append] at h; exact (List.nodup_append.mp h).2.1

mutual
theorem sweepL_ok : ∀ (l : List INode) (u : UState F), (mansI (itsL l)).Nodup → Owns u (itsL l) →
    Sw u (MotionU.sweepL u l).1 (itsL l) (itsL (MotionU.sweepL u l).2) ∧
      ∀ (w : UState F) d, tOfL w d (MotionU.sweepL u l).2 = tOfL w d l
  | [], u, _, _ => by rw [MotionU.sweepL]; exact ⟨.refl _ _, fun _ _ => rfl⟩
  | .el iid ms kids :: rest, u, hn, o => by
    rw [MotionU.sweepL]
    dsimp only
    rw [itsL] at hn o
    obtain ⟨s1, t1⟩ := sweepL_ok kids u (nodup_l (nodup_r hn)) o.right.left
    obtain ⟨D, k1, _⟩ := s1.dk
    obtain ⟨s2, t2⟩ := sweepL_ok rest (MotionU.sweepL u kids).1 (nodup_r (nodup_r hn)) (o.right.right.next k1)
    refine ⟨?_, fun w d => ?_⟩
    · rw [itsL, itsL]
      exact (Sw.refl u _).seq hn (s1.seq (nodup_r hn) s2)
    · simp only [tOfL, t1, t2]
  | .slot sc us :: rest, u, hn, o => by
    rw [MotionU.sweepL]
    dsimp only
    rw [itsL] at hn o
    obtain ⟨s1, t1⟩ := sweepU_ok us us u (nodup_l hn) o.left
    obtain ⟨D, k1, _⟩ := s1.dk
    obtain ⟨s2, t2⟩ := sweepL_ok rest (MotionU.sweepU u us us).1 (nodup_r hn) (o.right.next k1)
    refine ⟨?_, fun w d => ?_⟩
    · rw [itsL, itsL]
      exact s1.seq hn s2
    · simp only [tOfL, t1, t2]
theorem sweepU_ok : ∀ (l all : List IUnit) (u : UState F), (mansI (itsU l)).Nodup → Owns u (itsU l) →
    Sw u (MotionU.sweepU u all l).1 (itsU l) (itsU (MotionU.sweepU u all l).2) ∧
      ∀ (w : UState F) d, tOfU w d (MotionU.sweepU u all l).2 = tOfU w d l
  | [], all, u, _, _ => by rw [MotionU.sweepU]; exact ⟨.refl _ _, fun _ _ => rfl⟩
  | .mk k st g kids :: rest, all, u, hn, o => by
    rw [MotionU.sweepU]
    rw [itsU] at hn o
    split
    · rename_i hr
      dsimp only
      have k1 := dk_L (MotionU.viewOf u (.mk k st g kids)) kids u o.left.right
      obtain ⟨s2, t2⟩ := sweepU_ok rest all _ (nodup_r hn) (o.right.next k1)
      refine ⟨?_, fun w d => ?_⟩
      · rw [itsU]
        have s1 : Sw u (MotionU.destroyL u (MotionU.viewOf u (.mk k st g kids)) kids) (lvI kids st ++ itsL kids) [] :=
          ⟨⟨_, k1, fun m hm => ⟨by rw [mansI_append]; exact List.mem_append_right _ hm, by simp [mansI]⟩⟩, by simp [mansI],
            fun _ _ h => by simp at h, fun _ h => by simp at h⟩
        exact s1.seq hn s2
      · have hst : st ≠ .on := by
          intro e; subst e
          simp [MotionU.removable, MotionU.unitDone, MotionU.IUnit.st] at hr
        simp only [tOfU, hst, ↓reduceIte, List.nil_append, t2]
    · dsimp only
      obtain ⟨s1, t1⟩ := sweepL_ok kids u (nodup_r (nodup_l hn)) o.left.right
      obtain ⟨D, k1, _⟩ := s1.dk
      obtain ⟨s2, t2⟩ := sweepU_ok rest all (MotionU.sweepL u kids).1 (nodup_r hn) (o.right.next k1)
      refine ⟨?_, fun w d => ?_⟩
      · rw [itsU, itsU]
        have s0 : Sw u u (lvI kids st) (lvI (MotionU.sweepL u kids).2 st) := by
          cases st with
          | on => exact .refl _ _
          | leaving p =>
            exact ⟨⟨fun _ => False, .of_eq rfl rfl rfl rfl rfl rfl _, fun _ h => h.elim⟩, by simp [lvI, mansI, It.ms],
              fun _ _ h => by simp [lvI] at h, fun k' h => ⟨kids, by simp [lvI], by simp only [lvI, List.mem_singleton, It.lv.injEq] at h; rw [h]; exact t1⟩⟩
        exact (s0.seq (nodup_l hn) s1).seq hn s2
      · simp only [tOfU, t1, t2]
end

end SvelteRender.Pkg13Transitions03
