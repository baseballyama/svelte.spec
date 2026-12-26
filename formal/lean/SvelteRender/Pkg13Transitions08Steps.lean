/-
  Annex D.6 (SvelteRender), package 13-transitions-08: every operation of the machine of
  `Pkg13Transitions08.lean` keeps the invariant of `Pkg13Transitions08Inv.lean`.
-/
import SvelteRender.Pkg13Transitions08Inv

namespace SvelteRender.Pkg13Transitions08

open MotionU (Val UDir truthy schedulesIntro)

/-! ## Creating content (sec-instantiatefragment) -/

/-- The events of the creation of content while IntrosEnabled is `ie`. -/
def Made (ie : Bool) (ev : Ev) : Prop := (∃ e, ev = .create e ie) ∨ ∃ b, ev = .ran b

/-- What `inst` gives: new elements that are not in the document, with their scheduled intros. -/
structure InstOK (o : Option Nat) (S : St) (r : St × N) : Prop where
  ext : Ext [] S r.1
  inv : SInv r.1
  new : ∀ e ∈ els r.2, S.nE ≤ e ∧ e < r.1.nE
  nodup : (els r.2).Nodup
  hid : ∀ x ∈ items o false r.2, Hid r.1.hist x
  blk : BOK r.1 r.2
  made : ∀ evs, r.1.hist = S.hist ++ evs → ∀ ev ∈ evs, Made S.ie ev

/-- The events of two steps are those of the first and those of the second. -/
theorem split_evs {A B : List Nat} {S S' S'' : St} (h : Ext A S S') (h' : Ext B S' S'') {evs : List Ev}
    (he : S''.hist = S.hist ++ evs) : ∃ l m, evs = l ++ m ∧ S'.hist = S.hist ++ l ∧ S''.hist = S'.hist ++ m ∧
      (∀ ev ∈ l, Loc A S.nE S'.nE ev) ∧ ∀ ev ∈ m, Loc B S'.nE S''.nE ev := by
  obtain ⟨l, hl, hl'⟩ := h.evs
  obtain ⟨m, hm, hm'⟩ := h'.evs
  refine ⟨l, m, ?_, hl, hm, hl', hm'⟩
  rw [hm, hl, List.append_assoc] at he
  exact (List.append_cancel_left he).symm

theorem Ext.new_only {S S' : St} (h : Ext [] S S') {l : List Ev} (hl : S'.hist = S.hist ++ l) :
    ∀ ev ∈ l, ev ≠ .op ∧ ∀ e, about ev e → S.nE ≤ e ∧ e < S'.nE := by
  obtain ⟨m, hm, hm'⟩ := h.evs
  rw [hl] at hm
  obtain rfl := List.append_cancel_left hm
  exact fun ev hev => ⟨(hm' ev hev).1, fun e he => ((hm' ev hev).2.1 e he).resolve_left (by simp)⟩

/-- Creating more content keeps what has been created. -/
theorem InstOK.keep {o : Option Nat} {S S' : St} {r : St × N} (h : InstOK o S r) (h' : Ext [] r.1 S') :
    (∀ e ∈ els r.2, S.nE ≤ e ∧ e < S'.nE) ∧ (∀ x ∈ items o false r.2, Hid S'.hist x) ∧ BOK S' r.2 := by
  refine ⟨fun e he => ⟨(h.new e he).1, Nat.lt_of_lt_of_le (h.new e he).2 h'.nE⟩, fun x hx => ?_,
    h.blk.mono h'.ran⟩
  obtain ⟨m, hm, _⟩ := h'.evs
  rw [hm]
  refine (h.hid x hx).ext (fun ev hev hme => ?_)
  have h1 := (h'.new_only hm ev hev).2 _ hme.about
  have h2 := h.new _ (mem_els_of_item hx)
  omega

theorem made_trans {A B : List Nat} {S S' S'' : St} (h : Ext A S S') (h' : Ext B S' S'')
    (hg : ∀ evs, S'.hist = S.hist ++ evs → ∀ ev ∈ evs, Made S.ie ev)
    (hg' : ∀ evs, S''.hist = S'.hist ++ evs → ∀ ev ∈ evs, Made S'.ie ev) :
    ∀ evs, S''.hist = S.hist ++ evs → ∀ ev ∈ evs, Made S.ie ev := by
  intro evs he e hm
  obtain ⟨l, m, rfl, hl, hm', _, _⟩ := split_evs h h' he
  exact (List.mem_append.1 hm).elim (hg l hl e) (fun hm => h.ie ▸ hg' m hm' e hm)

theorem nodup_app {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup) (h : ∀ e ∈ a, e ∉ b) :
    (a ++ b).Nodup :=
  List.nodup_append.2 ⟨ha, hb, fun x hx _ hy hxy => h x hx (hxy ▸ hy)⟩

theorem ext_nil_trans {S S' S'' : St} (h : Ext [] S S') (h' : Ext [] S' S'') : Ext [] S S'' :=
  h.trans h' (by simp) (by simp)

theorem ext_enter (S : St) (k : Kind) : Ext [] S (S.enter k) := by
  unfold St.enter
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_succ _, fun _ h => h, fun _ h => .inl h, [], by simp, by simp⟩
  · exact Ext.refl _ _

theorem inv_enter {S : St} (h : SInv S) (k : Kind) : SInv (S.enter k) := by
  unfold St.enter
  split
  · exact ⟨h.1, fun b hb => Nat.lt_succ_of_lt (h.2 b hb), h.3, h.4⟩
  · exact h

/-- The first run of a scoping block and its end. -/
theorem ext_leave {S S' : St} {k : Kind} (h : Ext [] (S.enter k) S') : Ext [] S (S'.leave k S.nB) := by
  have h0 := ext_nil_trans (ext_enter S k) h
  unfold St.leave
  split
  · obtain ⟨l, hl, hl'⟩ := h0.evs
    refine ⟨h0.env, h0.ie, h0.nE, h0.nB, fun b hb => List.mem_cons_of_mem _ (h0.ran b hb), fun b hb => ?_,
      l ++ [.ran S.nB], by simp [hl], fun ev hev => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr (Nat.le_refl _)
      · exact h0.new b hb
    · rcases List.mem_append.1 hev with hev | hev
      · exact hl' ev hev
      · obtain rfl := List.mem_singleton.1 hev
        exact ⟨by simp, by simp [about], by simp⟩
  · exact h0

theorem inv_leave {S S' : St} {k : Kind} (h : Ext [] (S.enter k) S') (hi : SInv S') :
    SInv (S'.leave k S.nB) := by
  unfold St.leave
  split
  · next hk =>
    refine ⟨fun b => ?_, fun b hb => ?_, fun ev hev e he => ?_, ?_⟩
    · simp [List.mem_cons, hi.ran b, or_comm]
    · rcases List.mem_cons.1 hb with rfl | hb
      · have := h.nB
        simp only [St.enter, hk, ite_true] at this
        exact this
      · exact hi.ranB b hb
    · rcases List.mem_append.1 hev with hev | hev
      · exact hi.bd ev hev e he
      · obtain rfl := List.mem_singleton.1 hev
        exact absurd he (by simp [about])
    · have : [Ev.ran S.nB].filterMap crOf = [] := rfl
      simp only [List.filterMap_append, this, List.append_nil]
      exact hi.once
  · exact hi

theorem leave_hist (S : St) (k : Kind) (b : Nat) :
    (S.leave k b).nE = S.nE ∧ (∀ x ∈ S.ran, x ∈ (S.leave k b).ran) ∧
      ∃ l, (S.leave k b).hist = S.hist ++ l ∧ ∀ ev ∈ l, ev = .ran b := by
  unfold St.leave
  split
  · exact ⟨rfl, fun x h => List.mem_cons_of_mem _ h, _, rfl, by simp⟩
  · exact ⟨rfl, fun x h => h, [], by simp, by simp⟩

theorem enter_eq (S : St) (k : Kind) : (S.enter k).nE = S.nE ∧ (S.enter k).hist = S.hist := by
  unfold St.enter
  split <;> exact ⟨rfl, rfl⟩

/-- The content of a construct after its first run. -/
theorem InstOK.leave {o : Option Nat} {S : St} {k : Kind} {r : St × N} (h : InstOK o (S.enter k) r) :
    InstOK o S (r.1.leave k S.nB, r.2) := by
  obtain ⟨h1, h2, l, hl, hl'⟩ := leave_hist r.1 k S.nB
  obtain ⟨h3, h4⟩ := enter_eq S k
  refine ⟨ext_leave h.ext, inv_leave h.ext h.inv, fun e he => ?_, h.nodup, fun x hx => ?_, h.blk.mono h2, ?_⟩
  · have := h.new e he
    rw [h3] at this
    exact ⟨this.1, h1.symm ▸ this.2⟩
  · show Hid (r.1.leave k S.nB).hist x
    rw [hl]
    exact (h.hid x hx).ext (fun ev hev => by rw [hl' ev hev]; simp [ment])
  · intro evs he e hm
    obtain ⟨m, hm', _⟩ := h.ext.evs
    rw [h4] at hm'
    rw [show (r.1.leave k S.nB, r.2).1.hist = _ from hl, hm', List.append_assoc] at he
    obtain rfl := List.append_cancel_left he
    rcases List.mem_append.1 hm with hm | hm
    · exact (ext_enter S k).ie ▸ h.made m (by rw [hm', h4]) e hm
    · exact .inr ⟨_, hl' _ hm⟩

theorem instKeys_ok {o : Option Nat} {f : St → Val → St × N} (hides : Val → Bool)
    (hf : ∀ S key, SInv S → InstOK o S (f S key)) : ∀ (ks : List Val) (S : St), SInv S →
      InstOK o S (instKeys f hides S ks) := by
  intro ks
  induction ks with
  | nil =>
    intro S hS
    exact ⟨Ext.refl _ _, hS, by simp [instKeys, els], by simp [instKeys, els], by simp [instKeys, items],
      trivial, fun evs h => by simp [instKeys] at h; simp [h]⟩
  | cons key ks ih =>
    intro S hS
    have hA := hf S key hS
    have hB := ih _ hA.inv
    obtain ⟨h1, h2, h3⟩ := hA.keep hB.ext
    refine ⟨ext_nil_trans hA.ext hB.ext, hB.inv, ?_, ?_, ?_, ⟨h3, hB.blk⟩,
      made_trans hA.ext hB.ext hA.made hB.made⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h1 e he
      · exact ⟨Nat.le_trans hA.ext.nE (hB.new e he).1, (hB.new e he).2⟩
    · exact nodup_app hA.nodup hB.nodup (fun e he he' => by
        have := hA.new e he; have := hB.new e he'; omega)
    · intro x hx
      simp only [instKeys, items, Bool.false_and, List.mem_append] at hx
      exact hx.elim (h2 x) (hB.hid x)

theorem inst_ok (P : T) : ∀ (S : St) (path : List Nat) (o : Option Nat), SInv S →
    InstOK o S (inst S path o P) := by
  induction P with
  | nil =>
    intro S path o hS
    exact ⟨Ext.refl _ _, hS, by simp [inst, els], by simp [inst, els], by simp [inst, items],
      trivial, fun evs h => by simp [inst] at h; simp [h]⟩
  | el id dirs kids next ihk ihn =>
    intro S path o hS
    let S0 : St := { S with nE := S.nE + 1, hist := S.hist ++ [.create S.nE S.ie] }
    have h0 : Ext [] S S0 := by
      refine ⟨rfl, rfl, Nat.le_succ _, Nat.le_refl _, fun _ h => h, fun _ h => .inl h, _, rfl, ?_⟩
      intro ev hev
      obtain rfl := List.mem_singleton.1 hev
      refine ⟨by simp, fun e he => .inr ?_, fun e ie he => ?_⟩
      · obtain rfl : S.nE = e := he
        exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · simp only [Ev.create.injEq] at he
        exact Nat.le_of_eq he.1
    have hS0 : SInv S0 := by
      refine ⟨fun b => ?_, hS.ranB, fun ev hev e he => ?_, ?_⟩
      · show b ∈ S.ran ↔ _
        simp [S0, hS.ran b]
      · rcases List.mem_append.1 hev with hev | hev
        · exact Nat.lt_succ_of_lt (hS.bd ev hev e he)
        · obtain rfl := List.mem_singleton.1 hev
          obtain rfl : S.nE = e := he
          exact Nat.lt_succ_self _
      · simp only [S0, List.filterMap_append]
        refine nodup_app hS.once (by simp [crOf]) (fun e he he' => ?_)
        simp only [crOf, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at he'
        subst he'
        obtain ⟨ev, hev, hc⟩ := List.mem_filterMap.1 he
        obtain ⟨ie, rfl⟩ := crOf_eq.1 hc
        exact absurd (hS.bd _ hev S.nE rfl) (Nat.lt_irrefl _)
    have hA := ihk S0 path o hS0
    have hB := ihn _ path o hA.inv
    obtain ⟨h1, h2, h3⟩ := hA.keep hB.ext
    have hAB := ext_nil_trans hA.ext hB.ext
    refine ⟨ext_nil_trans h0 hAB, hB.inv, ?_, ?_, ?_, ⟨h3, hB.blk⟩, ?_⟩
    · intro e he
      have hle : S.nE + 1 ≤ (inst (inst S0 path o kids).1 path o next).1.nE := hAB.nE
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨Nat.le_refl _, hle⟩
      rcases List.mem_append.1 he with he | he
      · have : S.nE + 1 ≤ e ∧ _ := h1 e he
        exact ⟨by omega, this.2⟩
      · have : _ ≤ e ∧ _ := hB.new e he
        have h5 : S.nE + 1 ≤ _ := hA.ext.nE
        exact ⟨by omega, this.2⟩
    · refine List.nodup_cons.2 ⟨fun he => ?_, nodup_app hA.nodup hB.nodup (fun e he he' => ?_)⟩
      · rcases List.mem_append.1 he with he | he
        · have : S.nE + 1 ≤ S.nE := (h1 _ he).1
          omega
        · have h4 : _ ≤ S.nE := (hB.new _ he).1
          have h5 : S.nE + 1 ≤ _ := hA.ext.nE
          omega
      · have := hA.new e he; have := hB.new e he'; omega
    · intro x hx
      simp only [inst, items, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · obtain ⟨l, hl, _⟩ := hAB.evs
        have hh : (inst (inst S0 path o kids).1 path o next).1.hist = S.hist ++ .create S.nE S.ie :: l := by
          rw [hl]; simp [S0]
        refine ⟨S.hist, S.ie, l, hh, waits_nodup _ _ _, mem_waits hS o dirs, fun ev hev hm => ?_⟩
        have hh' : (inst (inst S0 path o kids).1 path o next).1.hist = S.hist ++ (.create S.nE S.ie :: l) := hh
        rw [show (inst S path o (.el id dirs kids next)).1.hist = _ from hh'] at hev
        rcases List.mem_append.1 hev with hev | hev
        · exact absurd (hS.bd ev hev _ hm.about) (Nat.lt_irrefl _)
        rcases List.mem_cons.1 hev with rfl | hev
        · exact hm
        · have h4 : S.nE + 1 ≤ S.nE := ((hAB.new_only hl ev hev).2 _ hm.about).1
          omega
      · exact h2 x hx
      · exact hB.hid x hx
    · exact made_trans h0 hAB (fun evs h e he => by
        obtain rfl := List.append_cancel_left h
        exact .inl ⟨_, List.mem_singleton.1 he⟩) (made_trans hA.ext hB.ext hA.made hB.made)
  | slot k v body next ihb ihn =>
    intro S path o hS
    have hU := instKeys_ok (k.hides (valOf S.env v))
      (f := fun S' key => inst S' (ext k path key) (inner k (blockNo k S) o) (body key))
      (fun S' key h => ihb key S' _ _ h) (k.wants (valOf S.env v)) _ (inv_enter hS k)
    have hU := hU.leave
    have hB := ihn _ path o hU.inv
    obtain ⟨h1, h2, h3⟩ := hU.keep hB.ext
    refine ⟨ext_nil_trans hU.ext hB.ext, hB.inv, ?_, ?_, ?_, ⟨?_, h3, hB.blk⟩,
      made_trans hU.ext hB.ext hU.made hB.made⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h1 e he
      · exact ⟨Nat.le_trans hU.ext.nE (hB.new e he).1, (hB.new e he).2⟩
    · exact nodup_app hU.nodup hB.nodup (fun e he he' => by
        have := hU.new e he; have := hB.new e he'; omega)
    · intro x hx
      simp only [inst, items, List.mem_append] at hx
      exact hx.elim (h2 x) (hB.hid x)
    · by_cases hk : k.scoping = true
      · rw [ite_eq_left hk]
        refine ⟨S.nB, by simp [blockNo, hk], hB.ext.ran _ ?_⟩
        simp [St.leave, hk]
      · rw [ite_eq_right hk]
        by_cases hw : k = .wait
        · exact .inl hw
        · exact .inr (by simp [blockNo, hk, hw])

end SvelteRender.Pkg13Transitions08
