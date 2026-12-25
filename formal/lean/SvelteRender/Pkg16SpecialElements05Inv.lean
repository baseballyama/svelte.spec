/-
  Annex D.6 (SvelteRender), package 16-special-elements-05: the invariants of the bindings of
  `svelte:window` and `svelte:document`, in every state that a page reaches (`good_reach`).

  * `Lis`: the listeners of a binding are on its target exactly while its component instance exists
    and has run (step 5 of sec-instantiatewindowelement);
  * `Tim`: while a binding considers the window to be scrolling, its timer is pending, and it was
    started by the last activity: a `scroll` event, the initial read or a scroll of the binding;
  * `Rep`: the position of the window is what the history says, each read took the position at that
    time, and each call of `scrollTo` had the position at that time on the other axis and a value
    that is neither undefined nor null;
  * `Fst`: the effect of step 7 of sec-createwindowbinding has `first` set exactly before its first
    run; `Usr`: the effect of step 6 has no dependency, so nothing runs it again;
  * `Shown`: a text node shows the value that its effect read last.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg16SpecialElements05Moves

namespace SvelteRender.Pkg16SpecialElements05

open SvelteReactivity
open SvelteRender.BindEventsExt (HEv roEvents)

set_option linter.unusedSectionVars false

section
variable (A : App)

/-! ## The history of the window -/

/-- The coordinate that a scroll binding is about. -/
def axis (p : HProp) (pos : Val × Val) : Val := if p = .scrollX then pos.1 else pos.2

/-- The position of the window after an entry of the history: the host moved it, or left it where
    a call of `scrollTo` put it. -/
def nextPos (pos : Val × Val) : Act → Val × Val
  | .moved x y => (x, y)
  | .call _ _ x y => A.land pos (x, y)
  | _ => pos

/-- The position of the window after a history that starts at `p0`. -/
def posAt (p0 : Val × Val) (l : List Act) : Val × Val := l.foldl (nextPos A) p0

/-- What an entry says when the window is at `pos` (svelte-window.bind.scroll-initial,
    svelte-window.bind.scroll-write): the initial read of a binding takes the position on its axis;
    a call of `scrollTo` by a binding has a value `v`, neither undefined nor null, on its axis and
    the current position on the other. -/
def OkAct (pos : Val × Val) : Act → Prop
  | .read k _ v => k < A.nB ∧ v = axis (A.b k).p pos
  | .call k _ x y => k < A.nB ∧ ∃ v : Val, v.nullish = false ∧ (x, y) = scrollArgs (A.b k).p v pos.1 pos.2
  | _ => True

/-- The position of the window. -/
def posOf (st : St W) : Val × Val := ((cel st (.prop .scrollX)).v, (cel st (.prop .scrollY)).v)

/-- The time of an entry that is an activity of the binding `k`: a `scroll` event on the window,
    its initial read, or a scroll that it performed (svelte-window.bind.scroll-write). -/
def actTime (k : Nat) : Act → Option Nat
  | .ev t => some t
  | .read j t _ => if j = k then some t else none
  | .call j t _ _ => if j = k then some t else none
  | .moved _ _ => none

/-- The history of the page. -/
def hst (st : St W) : List Act := (cel st .hist).h

/-- The time. -/
def clock (st : St W) : Nat := (cel st .now).t

/-! ## The invariants -/

/-- The component instance of the binding `k` exists and has been instantiated. -/
def Alive (k : Nat) (st : St W) : Prop :=
  st.dead (A.b k).inst = false ∧ st.effRan (A.b k).inst = true

def Lis (st : St W) : Prop := ∀ k, k < A.nB →
  (cel st (.lis k) = flag true ↔ Alive A k st) ∧ ((st.td (A.b k).inst).isSome = true ↔ Alive A k st)

def Tim (st : St W) : Prop := ∀ k, k < A.nB → cel st (.scr k) = flag true →
  ∃ a ∈ hst st, ∃ t, actTime k a = some t ∧ (cel st (.tim k)).t = t + A.busy ∧ t ≤ clock st ∧
    clock st < (cel st (.tim k)).t

def Rep (st : St W) : Prop := ∃ p0, posAt A p0 (hst st) = posOf st ∧
  ∀ pre a post, hst st = pre ++ a :: post → OkAct A (posAt A p0 pre) a

def Fst (st : St W) : Prop := ∀ k, k < A.nB → (A.b k).p.isScroll = true → st.dead (A.b k).r = false →
  (st.effRan (A.b k).r = true → cel st (.first k) ≠ flag true) ∧
  (st.effRan (A.b k).r = false → cel st (.first k) = flag true)

def Usr (st : St W) : Prop := ∀ e k, A.role e = .usr k → st.effRan e = true →
  st.effStatus e = .clean ∧ st.effDeps e = []

def Shown (st : St W) : Prop := ∀ e, (∀ k, A.role e = .scr k → st.effRan e = true →
    ∃ d, st.effDeps e = [d] ∧ d.sig = .src (var (A.b k).x)) ∧
  ∀ j i, A.role e = .txt j i → st.effRan e = true →
    ∃ d, st.effDeps e = [d] ∧ d.sig = .src (var i) ∧ cel st (.txt j) = .val (.str d.val.v.text)

/-- The invariants of a page. -/
structure Good (st : St W) : Prop where
  lis : Lis A st
  tim : Tim A st
  rep : Rep A st
  fst : Fst A st
  usr : Usr A st
  shown : Shown A st
  fail : ∀ e, A.role e ≠ .prog → e ∉ st.failed
  susp : ∀ e, st.susp e = false
  td : Td A IsVar st

variable {A}

theorem posAt_snoc (p0 : Val × Val) (l : List Act) (a : Act) :
    posAt A p0 (l ++ [a]) = nextPos A (posAt A p0 l) a := by simp [posAt, List.foldl_append]

/-- A new entry that is right at the current position. -/
theorem Rep.snoc {a b : St W} (h : Rep A a) (x : Act) (hh : hst b = hst a ++ [x]) (hx : OkAct A (posOf a) x)
    (hp : posOf b = nextPos A (posOf a) x) : Rep A b := by
  obtain ⟨p0, h1, h2⟩ := h
  refine ⟨p0, by rw [hh, posAt_snoc, h1, hp], fun pre y post he => ?_⟩
  rw [hh] at he
  rcases List.eq_nil_or_concat post with hn | ⟨post', z, hz⟩
  · subst hn
    have he' : hst a ++ [x] = pre ++ [y] := he
    obtain ⟨e1, e2⟩ := List.append_inj' he' rfl
    cases e2; rw [← e1, h1]; exact hx
  · subst hz
    rw [List.concat_eq_append] at he
    have he' : hst a ++ [x] = (pre ++ y :: post') ++ [z] := by rw [he]; simp
    exact h2 pre y post' (List.append_inj' he' rfl).1

theorem Rep.same {a b : St W} (h : Rep A a) (hh : hst b = hst a) (hp : posOf b = posOf a) : Rep A b := by
  obtain ⟨p0, h1, h2⟩ := h
  exact ⟨p0, by rw [hh, h1, hp], by rw [hh]; exact h2⟩

/-- A step that keeps the history, the time, the marks and the timers. -/
theorem Tim.same {a b : St W} (h : Tim A a) (hh : hst b = hst a) (hn : cel b .now = cel a .now)
    (hs : ∀ k, k < A.nB → cel b (.scr k) = flag true → cel a (.scr k) = flag true)
    (ht : ∀ k, k < A.nB → cel b (.tim k) = cel a (.tim k)) : Tim A b := by
  intro k hk hb
  obtain ⟨x, hx, t, h1, h2, h3, h4⟩ := h k hk (hs k hk hb)
  exact ⟨x, by rw [hh]; exact hx, t, h1, by rw [ht k hk]; exact h2, by unfold clock at *; rw [hn]; exact h3,
    by unfold clock at *; rw [hn, ht k hk]; exact h4⟩

/-- An activity of the binding `k` starts its timer. -/
theorem Tim.start {a b : St W} (h : Tim A a) (hbusy : 0 < A.busy) (k : Nat) (x : Act)
    (hx : x ∈ hst b) (hxt : actTime k x = some (clock a)) (hh : ∀ y ∈ hst a, y ∈ hst b)
    (hn : cel b .now = cel a .now)
    (hs : ∀ j, j < A.nB → j ≠ k → cel b (.scr j) = cel a (.scr j))
    (ht : ∀ j, j < A.nB → j ≠ k → cel b (.tim j) = cel a (.tim j))
    (htk : cel b (.tim k) = .time (clock a + A.busy)) : Tim A b := by
  intro j hj hb
  by_cases hjk : j = k
  · subst hjk
    refine ⟨x, hx, clock a, hxt, by rw [htk]; rfl, by unfold clock; rw [hn]; exact Nat.le_refl _, ?_⟩
    rw [htk]; unfold clock; rw [hn]; show _ < _ + A.busy; omega
  · obtain ⟨y, hy, t, h1, h2, h3, h4⟩ := h j hj (by rw [← hs j hj hjk]; exact hb)
    exact ⟨y, hh y hy, t, h1, by rw [ht j hj hjk]; exact h2, by unfold clock at *; rw [hn]; exact h3,
      by unfold clock at *; rw [hn, ht j hj hjk]; exact h4⟩

/-! ## Every move keeps the invariants -/

theorem before_cell (e : Nat) (a : St W) (c : Cell) (h : ∀ k, c ≠ .lis k) : before A e a (ix c) = cel a c :=
  before_ne A e a _ (fun k _ _ h' => h k (ix_inj.mp h'))

theorem before_var (e : Nat) (a : St W) (i : Nat) : before A e a (var i) = vr a i :=
  before_ne A e a _ (fun _ _ _ h' => var_ne_ix _ _ h')

theorem before_lis_ne (e : Nat) (a : St W) (k : Nat) (h : (A.b k).inst ≠ e) :
    before A e a (ix (.lis k)) = cel a (.lis k) :=
  before_ne A e a _ (fun j _ hi h' => by have := ix_inj.mp h'; cases this; exact h hi)

variable (hw : A.WF)
include hw

/-- What a run of an effect with a role leaves in a cell, for the cells that it does not write. -/
theorem role_cell (e : Nat) (he : A.role e ≠ .prog) (a : St W) (c : Cell) (hl : ∀ k, c ≠ .lis k)
    (h1 : ∀ k, (A.role e = .elem ∧ k ∈ A.own e ∧ (A.b k).p.isScroll = true ∨ A.role e = .scr k) → c ≠ .first k ∧ c ≠ .scr k)
    (h2 : ∀ k, (A.role e = .scr k ∨ A.role e = .usr k) → c ≠ .scr k ∧ c ≠ .tim k ∧ c ≠ .hist)
    (h3 : ∀ k, A.role e = .scr k → c ≠ .prop .scrollX ∧ c ≠ .prop .scrollY)
    (h4 : ∀ j i, A.role e = .txt j i → c ≠ .txt j) :
    rv (A.graph.eff e) (before A e a) (ix c) = cel a c := by
  have hb := before_cell (A := A) e a c hl
  cases hr : A.role e with
  | prog => exact absurd hr he
  | elem =>
    simp only [App.graph, hr]
    rw [rv_setup_ne, hb]
    rintro ⟨k, hk, h' | ⟨hs, h' | h'⟩ | ⟨_, h'⟩⟩
    · exact hl k (ix_inj.mp h')
    · exact (h1 k (.inl ⟨hr, hk, hs⟩)).1 (ix_inj.mp h')
    · exact (h1 k (.inl ⟨hr, hk, hs⟩)).2 (ix_inj.mp h')
    · exact ix_ne_var _ _ h'
  | scr k =>
    obtain ⟨n1, n2⟩ := h1 k (.inr hr)
    obtain ⟨_, n3, n4⟩ := h2 k (.inl hr)
    obtain ⟨n5, n6⟩ := h3 k hr
    simp only [App.graph, hr, rv_scr]
    split
    · simp only [fset_apply, ix_inj, n1, ite_false]; exact hb
    · split
      · exact hb
      · simp only [scrolled, fset_apply, ix_inj, n2, n3, n4, n5, n6, ite_false]; exact hb
  | usr k =>
    obtain ⟨n2, n3, n4⟩ := h2 k (.inr hr)
    simp only [App.graph, hr, rv_usr]
    rw [fset_ne _ _ (ix_ne_var _ _)]
    simp only [fset_apply, ix_inj, n2, n3, n4, ite_false]; exact hb
  | txt j i =>
    simp only [App.graph, hr, rv_txt, fset_apply, ix_inj, h4 j i hr, ite_false]; exact hb

/-- The cells of a state after a move that is not a run of an effect with a role. -/
theorem mv_cell {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (c : Cell) (hl : ∀ k, c ≠ .lis k)
    (hr : ∀ e, A.role e ≠ .prog → b.src.val = rv (A.graph.eff e) (before A e a) → cel b c = cel a c) : cel b c = cel a c := by
  unfold cel at *
  cases m with
  | same hv => rw [hv]
  | uset i v hi _ hv => rw [hv, fset_ne _ _ (by have := ix_odd c; omega)]
  | kill e hv => rw [hv]; exact before_cell e a c hl
  | fresh e _ _ hv => rw [hv]
  | prun e _ hv => rw [hv]
  | role e he _ _ _ hv => exact hr e he hv

theorem lis_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : Lis A a) : Lis A b := by
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk
  obtain ⟨hinst, _⟩ := hw.inst k hk
  have keep : cel b (.lis k) = cel a (.lis k) → b.dead (A.b k).inst = a.dead (A.b k).inst →
      b.effRan (A.b k).inst = a.effRan (A.b k).inst → b.td (A.b k).inst = a.td (A.b k).inst →
      (cel b (.lis k) = flag true ↔ Alive A k b) ∧ ((b.td (A.b k).inst).isSome = true ↔ Alive A k b) := by
    intro e1 e2 e3 e4; unfold Alive; rw [e1, e2, e3, e4]; exact ⟨h1, h2⟩
  cases m with
  | same hv hd _ ho _ => exact keep (by unfold cel; rw [hv]) (by rw [hd]) (ho.ran _ (fun h => h)) (ho.td _ (fun h => h))
  | uset i v hi _ hv hd _ ho _ =>
    exact keep (by unfold cel; rw [hv, fset_ne _ _ (by have := ix_odd (.lis k); omega)]) (by rw [hd])
      (ho.ran _ (fun h => h)) (ho.td _ (fun h => h))
  | kill e hv hd _ ho _ _ _ ht _ =>
    by_cases he : (A.b k).inst = e
    · subst he
      have hna : ¬ Alive A k b := by unfold Alive; rw [hd]; simp
      refine ⟨⟨fun hl => ?_, fun h => absurd h hna⟩, ⟨(fun h => by rw [ht] at h; cases h), fun h => absurd h hna⟩⟩
      exfalso
      unfold cel at hl; rw [hv] at hl
      unfold before at hl
      split at hl
      · rw [rv_remove_lis k _ _ ((mem_own A).mpr ⟨hk, rfl⟩)] at hl; cases hl
      · rename_i hn
        have ha := h1.mp hl
        exact hn ⟨hinst, h2.mpr ha⟩
    · exact keep (by unfold cel; rw [hv]; exact before_lis_ne e a k he) (by rw [hd, fset_ne _ _ he])
        (ho.ran _ he) (ho.td _ he)
  | fresh e hda _ hv hd _ ho _ hr ht _ _ =>
    by_cases he : (A.b k).inst = e
    · subst he
      have hna : ¬ Alive A k b := by unfold Alive; rw [hr]; simp
      refine ⟨⟨fun hl => ?_, fun h => absurd h hna⟩, ⟨(fun h => by rw [ht] at h; cases h), fun h => absurd h hna⟩⟩
      exfalso
      have hl' : cel a (.lis k) = flag true := by unfold cel at *; rw [← hv]; exact hl
      have := (h1.mp hl').1; rw [hda] at this; cases this
    · exact keep (by unfold cel; rw [hv]) (by rw [hd, fset_ne _ _ he]) (ho.ran _ he) (ho.td _ he)
  | prun e he hv hd _ ho _ =>
    have hne : (A.b k).inst ≠ e := fun h => by rw [h] at hinst; rw [hinst] at he; cases he
    exact keep (by unfold cel; rw [hv]) (by rw [hd]) (ho.ran _ hne) (ho.td _ hne)
  | role e he hda _ _ hv hd _ ho _ hran htd _ _ _ =>
    by_cases hie : (A.b k).inst = e
    · subst hie
      have ha : Alive A k b := ⟨by rw [hd]; exact hda, hran⟩
      refine ⟨⟨fun _ => ha, fun _ => ?_⟩, ⟨fun _ => ha, fun _ => by rw [htd, ite_eq_left hinst]; rfl⟩⟩
      unfold cel; rw [hv]; simp only [App.graph, hinst]
      exact rv_setup_lis A k _ _ ((mem_own A).mpr ⟨hk, rfl⟩)
    · refine keep ?_ (by rw [hd]) (ho.ran _ hie) (ho.td _ hie)
      have hb := before_lis_ne (A := A) e a k hie
      unfold cel; rw [hv]
      cases hr : A.role e with
      | prog => exact absurd hr he
      | elem =>
        simp only [App.graph, hr]
        rw [rv_setup_ne]
        · exact hb
        · rintro ⟨j, hj, h' | ⟨_, h' | h'⟩ | ⟨_, h'⟩⟩
          · have := ix_inj.mp h'; cases this; exact hie ((mem_own A).mp hj).2
          · have := ix_inj.mp h'; cases this
          · have := ix_inj.mp h'; cases this
          · exact ix_ne_var _ _ h'
      | scr j =>
        simp only [App.graph, hr, rv_scr]
        split
        · simp only [fset_apply, ix_inj, reduceCtorEq, ite_false]; exact hb
        · split
          · exact hb
          · simp only [scrolled, fset_apply, ix_inj, reduceCtorEq, ite_false]; exact hb
      | usr j =>
        simp only [App.graph, hr, rv_usr]
        rw [fset_ne _ _ (ix_ne_var _ _)]
        simp only [fset_apply, ix_inj, reduceCtorEq, ite_false]; exact hb
      | txt j i =>
        simp only [App.graph, hr, rv_txt, fset_apply, ix_inj, reduceCtorEq, ite_false]; exact hb

/-- What a move does to the history, the position and the marks: nothing, a call of `scrollTo` or
    the initial read of a binding, in the run of one of its effects (`P`). -/
inductive Win (P : Nat → Prop) (a b : St W) : Prop
  | none : hst b = hst a → posOf b = posOf a →
      (∀ k, k < A.nB → cel b (.scr k) = flag true → cel a (.scr k) = flag true) →
      (∀ k, k < A.nB → cel b (.tim k) = cel a (.tim k)) → Win P a b
  | act (k : Nat) (x : Act) : k < A.nB → actTime k x = some (clock a) → hst b = hst a ++ [x] →
      OkAct A (posOf a) x → posOf b = nextPos A (posOf a) x →
      (∀ j, j < A.nB → j ≠ k → cel b (.scr j) = cel a (.scr j)) →
      (∀ j, j < A.nB → j ≠ k → cel b (.tim j) = cel a (.tim j)) →
      cel b (.scr k) = flag true → cel b (.tim k) = .time (clock a + A.busy) →
      ((∃ e, P e ∧ A.role e = .scr k ∧ a.dead e = false ∧ cel a (.first k) ≠ flag true ∧ cel a (.scr k) ≠ flag true ∧
          (vr a (A.b k).x).v.nullish = false ∧
          x = .call k (clock a) (scrollArgs (A.b k).p (vr a (A.b k).x).v (posOf a).1 (posOf a).2).1
            (scrollArgs (A.b k).p (vr a (A.b k).x).v (posOf a).1 (posOf a).2).2) ∨
        (∃ e, P e ∧ A.role e = .usr k ∧ x = .read k (clock a) (axis (A.b k).p (posOf a)))) → Win P a b

theorem now_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) : cel b .now = cel a .now :=
  mv_cell hw m .now (by simp) (fun e he hv => by
    unfold cel; rw [hv]; exact role_cell hw e he a .now (by simp) (by simp) (by simp) (by simp) (by simp))

/-- The window in the run of an effect with a role. -/
theorem win_role (e : Nat) (he : A.role e ≠ .prog) (a b : St W) (hda : a.dead e = false)
    (hv : b.src.val = rv (A.graph.eff e) (before A e a)) : Win (A := A) (· = e) a b := by
  have cell : ∀ c, cel b c = rv (A.graph.eff e) (before A e a) (ix c) := fun c => by unfold cel; rw [hv]
  cases hr : A.role e with
  | prog => exact absurd hr he
  | elem =>
    have hc : ∀ c, (∀ k, c ≠ .lis k) → (∀ k, c ≠ .first k ∧ c ≠ .scr k) → cel b c = cel a c := fun c h1 h2 => by
      rw [cell]; exact role_cell hw e he a c h1 (fun k _ => h2 k) (by simp [hr]) (by simp [hr]) (by simp [hr])
    refine .none (by unfold hst; rw [hc _ (by simp) (by simp)])
      (by unfold posOf; rw [hc _ (by simp) (by simp), hc _ (by simp) (by simp)]) (fun k _ h => ?_)
      (fun k _ => hc _ (by simp) (by simp))
    rw [cell] at h
    simp only [App.graph, hr] at h
    by_cases ho : k ∈ A.own e ∧ (A.b k).p.isScroll = true
    · rw [(rv_setup_scroll A k ho.2 _ _ ho.1).2] at h; cases h
    · rw [rv_setup_ne, before_cell e a _ (by simp)] at h
      · exact h
      · rintro ⟨j, hj, h' | ⟨hs, h' | h'⟩ | ⟨_, h'⟩⟩
        · have := ix_inj.mp h'; cases this
        · have := ix_inj.mp h'; cases this
        · have := ix_inj.mp h'; cases this; exact ho ⟨hj, hs⟩
        · exact ix_ne_var _ _ h'
  | txt j i =>
    have hc : ∀ c, (∀ k, c ≠ .lis k) → c ≠ .txt j → cel b c = cel a c := fun c h1 h2 => by
      rw [cell]; exact role_cell hw e he a c h1 (by simp [hr]) (by simp [hr]) (by simp [hr])
        (fun j' i' h => by rw [hr] at h; cases h; exact h2)
    exact .none (by unfold hst; rw [hc _ (by simp) (by simp)])
      (by unfold posOf; rw [hc _ (by simp) (by simp), hc _ (by simp) (by simp)])
      (fun k _ h => by rw [hc _ (by simp) (by simp)] at h; exact h)
      (fun k _ => hc _ (by simp) (by simp))
  | usr k =>
    obtain ⟨hk, hs, _⟩ := hw.usr e k hr
    have val : ∀ c, cel b c = fset (fset (fset (before A e a) (ix (.scr k)) (flag true)) (ix (.tim k))
        (.time (clock a + A.busy))) (ix .hist) (.hist (hst a ++ [.read k (clock a) (axis (A.b k).p (posOf a))])) (ix c) := by
      intro c
      rw [cell]; simp only [App.graph, hr, rv_usr]
      rw [fset_ne _ _ (ix_ne_var _ _)]
      have h1 : (before A e a (ix (.prop (A.b k).p))).v = axis (A.b k).p (posOf a) := by
        rw [before_cell e a _ (by simp)]
        unfold axis posOf
        cases hp : (A.b k).p <;> simp [hp, HProp.isScroll] at hs ⊢
      rw [h1, before_cell e a _ (by simp), before_cell e a _ (by simp)]
      rfl
    refine .act k (.read k (clock a) (axis (A.b k).p (posOf a))) hk (by simp [actTime]) ?_ ⟨hk, rfl⟩ ?_ ?_ ?_ ?_ ?_
      (.inr ⟨e, rfl, hr, rfl⟩)
    · unfold hst; rw [val]; simp [W.h, hst]
    · unfold posOf; rw [val, val]
      simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, before_cell e a (.prop _) (by simp)]; rfl
    · intro j _ hj; rw [val]
      simp only [fset_apply, ix_inj, reduceCtorEq, Cell.scr.injEq, hj, ite_false]
      exact before_cell e a _ (by simp)
    · intro j _ hj; rw [val]
      simp only [fset_apply, ix_inj, reduceCtorEq, Cell.tim.injEq, hj, ite_false]
      exact before_cell e a _ (by simp)
    · rw [val]; simp [fset_apply, ix_inj]
    · rw [val]; simp [fset_apply, ix_inj]
  | scr k =>
    obtain ⟨hk, hs, _⟩ := hw.scr e k hr
    have b1 : before A e a (ix (.first k)) = cel a (.first k) := before_cell e a _ (by simp)
    have b2 : before A e a (ix (.scr k)) = cel a (.scr k) := before_cell e a _ (by simp)
    have b3 : before A e a (var (A.b k).x) = vr a (A.b k).x := before_var e a _
    by_cases hf : cel a (.first k) = flag true
    · have val : ∀ c, cel b c = fset (before A e a) (ix (.first k)) (flag false) (ix c) := by
        intro c; rw [cell]; simp only [App.graph, hr, rv_scr, b1, hf, ite_true]
      have hc : ∀ c, (∀ j, c ≠ .lis j) → c ≠ .first k → cel b c = cel a c := fun c h1 h2 => by
        rw [val]; simp only [fset_apply, ix_inj, h2, ite_false]; exact before_cell e a _ h1
      exact .none (by unfold hst; rw [hc _ (by simp) (by simp)])
        (by unfold posOf; rw [hc _ (by simp) (by simp), hc _ (by simp) (by simp)])
        (fun k _ h => by rw [hc _ (by simp) (by simp)] at h; exact h)
        (fun k _ => hc _ (by simp) (by simp))
    · by_cases hn : cel a (.scr k) = flag true ∨ (vr a (A.b k).x).v.nullish = true
      · have val : ∀ c, cel b c = before A e a (ix c) := by
          intro c; rw [cell]; simp only [App.graph, hr, rv_scr, b1, b2, b3, hf, hn, ite_true, ite_false]
        have hc : ∀ c, (∀ j, c ≠ .lis j) → cel b c = cel a c := fun c h1 => by
          rw [val]; exact before_cell e a _ h1
        exact .none (by unfold hst; rw [hc _ (by simp)])
          (by unfold posOf; rw [hc _ (by simp), hc _ (by simp)])
          (fun k _ h => by rw [hc _ (by simp)] at h; exact h) (fun k _ => hc _ (by simp))
      · have val : ∀ c, cel b c = scrolled A k (before A e a) (ix c) := by
          intro c; rw [cell]; simp only [App.graph, hr, rv_scr, b1, b2, b3, hf, hn, ite_false]
        rw [not_or] at hn
        have hnn : (vr a (A.b k).x).v.nullish = false := by simpa using hn.2
        simp only [scrolled, b3, before_cell e a (.prop _) (by simp), before_cell e a .now (by simp),
          before_cell e a .hist (by simp)] at val
        refine .act k (.call k (clock a) (scrollArgs (A.b k).p (vr a (A.b k).x).v (posOf a).1 (posOf a).2).1
          (scrollArgs (A.b k).p (vr a (A.b k).x).v (posOf a).1 (posOf a).2).2) hk (by simp [actTime]) ?_
          ⟨hk, _, hnn, rfl⟩ ?_ ?_ ?_ ?_ ?_ (.inl ⟨e, rfl, hr, hda, hf, hn.1, hnn, rfl⟩)
        · unfold hst; rw [val]
          simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, ite_true]; rfl
        · unfold posOf; rw [val, val]
          simp only [fset_apply, ix_inj, reduceCtorEq, Cell.prop.injEq, ite_false, ite_true]; rfl
        · intro j _ hj; rw [val]
          simp only [fset_apply, ix_inj, reduceCtorEq, Cell.scr.injEq, hj, ite_false]
          exact before_cell e a _ (by simp)
        · intro j _ hj; rw [val]
          simp only [fset_apply, ix_inj, reduceCtorEq, Cell.tim.injEq, hj, ite_false]
          exact before_cell e a _ (by simp)
        · rw [val]; simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, ite_true]
        · rw [val]; simp only [fset_apply, ix_inj, reduceCtorEq, ite_false, ite_true]; rfl

theorem win_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) : Win (A := A) (fun _ => True) a b := by
  have keep : (∀ c, (∀ k, c ≠ .lis k) → cel b c = cel a c) → Win (A := A) (fun _ => True) a b := fun hc =>
    .none (by unfold hst; rw [hc _ (by simp)]) (by unfold posOf; rw [hc _ (by simp), hc _ (by simp)])
      (fun k _ h => by rw [hc _ (by simp)] at h; exact h) (fun k _ => hc _ (by simp))
  cases m with
  | same hv => exact keep fun c _ => by unfold cel; rw [hv]
  | uset i v hi _ hv => exact keep fun c _ => by unfold cel; rw [hv, fset_ne _ _ (by have := ix_odd c; omega)]
  | kill e hv => exact keep fun c h => by unfold cel; rw [hv]; exact before_cell e a c h
  | fresh e _ _ hv => exact keep fun c _ => by unfold cel; rw [hv]
  | prun e _ hv => exact keep fun c _ => by unfold cel; rw [hv]
  | role e he hda _ _ hv =>
    cases win_role hw e he a b hda hv with
    | none h1 h2 h3 h4 => exact .none h1 h2 h3 h4
    | act k x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact .act k x h1 h2 h3 h4 h5 h6 h7 h8 h9
        (h10.imp (fun ⟨e, _, h⟩ => ⟨e, trivial, h⟩) (fun ⟨e, _, h⟩ => ⟨e, trivial, h⟩))

theorem rep_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : Rep A a) : Rep A b := by
  cases win_mv hw m with
  | none h1 h2 _ _ => exact h.same h1 h2
  | act k x _ _ h1 h2 h3 _ _ _ _ _ => exact h.snoc x h1 h2 h3

theorem tim_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : Tim A a) : Tim A b := by
  cases win_mv hw m with
  | none h1 _ h3 h4 => exact h.same h1 (now_mv hw m) h3 h4
  | act k x _ hx h1 _ _ h3 h4 _ h5 _ =>
    exact h.start hw.busy k x (by rw [h1]; simp) hx (fun y hy => by rw [h1]; simp [hy]) (now_mv hw m) h3 h4 h5

theorem fst_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : Fst A a) : Fst A b := by
  intro k hk hs hdb
  obtain ⟨hrole, hpar, _, _⟩ := hw.r k hk hs
  have keep : b.dead (A.b k).r = a.dead (A.b k).r → b.effRan (A.b k).r = a.effRan (A.b k).r →
      cel b (.first k) = cel a (.first k) →
      (b.effRan (A.b k).r = true → cel b (.first k) ≠ flag true) ∧
        (b.effRan (A.b k).r = false → cel b (.first k) = flag true) := by
    intro h1 h2 h3; rw [h2, h3]; exact h k hk hs (by rw [← h1]; exact hdb)
  cases m with
  | same hv hd _ ho _ => exact keep (by rw [hd]) (ho.ran _ (fun h => h)) (by unfold cel; rw [hv])
  | uset i v hi _ hv hd _ ho _ =>
    exact keep (by rw [hd]) (ho.ran _ (fun h => h))
      (by unfold cel; rw [hv, fset_ne _ _ (by have := ix_odd (.first k); omega)])
  | kill e hv hd _ ho _ _ _ _ _ =>
    by_cases he : (A.b k).r = e
    · rw [hd, he, fset_same] at hdb; cases hdb
    · exact keep (by rw [hd, fset_ne _ _ he]) (ho.ran _ he)
        (by unfold cel; rw [hv]; exact before_cell e a _ (by simp))
  | fresh e _ hf hv hd _ ho _ hr _ _ _ =>
    by_cases he : (A.b k).r = e
    · subst he
      exact ⟨(fun h => by rw [hr] at h; cases h), fun _ => by unfold cel; rw [hv]; exact hf k hk hs rfl⟩
    · exact keep (by rw [hd, fset_ne _ _ he]) (ho.ran _ he) (by unfold cel; rw [hv])
  | prun e he hv hd _ ho _ =>
    have hne : (A.b k).r ≠ e := fun h => by rw [h] at hrole; rw [hrole] at he; cases he
    exact keep (by rw [hd]) (ho.ran _ hne) (by unfold cel; rw [hv])
  | role e he hda _ hkids hv hd _ ho _ hran _ _ _ _ =>
    by_cases hre : (A.b k).r = e
    · subst hre
      refine ⟨fun _ => ?_, fun h => by rw [hran] at h; cases h⟩
      unfold cel; rw [hv]; simp only [App.graph, hrole, rv_scr]
      split
      · simp
      · rename_i hf
        split
        · exact hf
        · simp only [scrolled, fset_apply, ix_inj, reduceCtorEq, ite_false]; exact hf
    · refine keep (by rw [hd]) (ho.ran _ hre) ?_
      unfold cel; rw [hv]
      refine role_cell hw e he a _ (by simp) (fun j hj => ⟨?_, by simp⟩) (by simp) (by simp) (by simp)
      intro hc; cases hc
      rcases hj with ⟨_, ho', _⟩ | hj
      · have := (hkids k hk hs ((mem_own A).mp ho').2).1
        rw [hd, this] at hdb; cases hdb
      · exact hre (hw.scr e k hj).2.2.symm

theorem usr_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : Usr A a) : Usr A b := by
  intro e' k hrole hran'
  have keep : b.effRan e' = a.effRan e' → b.effDeps e' = a.effDeps e' →
      (a.effStatus e' = .clean → a.effDeps e' = [] → b.effStatus e' = .clean) →
      b.effStatus e' = .clean ∧ b.effDeps e' = [] := by
    intro h1 h2 h3
    obtain ⟨h4, h5⟩ := h e' k hrole (by rw [← h1]; exact hran')
    exact ⟨h3 h4 h5, by rw [h2]; exact h5⟩
  have off : ∀ (Z : Nat → Prop), a.effDeps e' = [] → Off a e' Z := fun Z h d hd => by rw [h] at hd; cases hd
  cases m with
  | same hv hd _ ho hc => exact keep (ho.ran _ (fun h => h)) (ho.deps _ (fun h => h)) (fun h _ => hc _ h)
  | uset i v hi _ hv hd _ ho hc =>
    exact keep (ho.ran _ (fun h => h)) (ho.deps _ (fun h => h)) (fun h h' => hc _ h (off _ h'))
  | kill e hv hd _ ho hdp hrn _ _ hc =>
    by_cases he : e' = e
    · subst he; exact keep hrn hdp (fun h h' => hc _ h (off _ h'))
    · exact keep (ho.ran _ he) (ho.deps _ he) (fun h h' => hc _ h (off _ h'))
  | fresh e _ hf hv hd _ ho _ hr _ _ hc =>
    by_cases he : e' = e
    · subst he; rw [hr] at hran'; cases hran'
    · exact keep (ho.ran _ he) (ho.deps _ he) (fun h _ => hc _ he h)
  | prun e he hv hd _ ho hc =>
    have hne : e' ≠ e := fun h => by rw [h] at hrole; rw [hrole] at he; cases he
    exact keep (ho.ran _ hne) (ho.deps _ hne) (fun h _ => hc _ hne h)
  | role e he hda _ hkids hv hd _ ho hdeps hran _ _ hcl hc =>
    by_cases hre : e' = e
    · subst hre
      refine ⟨hcl, ?_⟩
      simp only [tracked, hrole] at hdeps
      exact List.map_eq_nil_iff.mp hdeps
    · exact keep (ho.ran _ hre) (ho.deps _ hre) (fun h h' => hc _ hre h (off _ h'))

theorem shown_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : Shown A a) : Shown A b := by
  intro e'
  -- an effect whose record and text node are kept
  have keep : (A.role e' ≠ .prog → b.effRan e' = a.effRan e' ∧ b.effDeps e' = a.effDeps e') →
      (∀ j i, A.role e' = .txt j i → cel b (.txt j) = cel a (.txt j)) →
      (∀ k, A.role e' = .scr k → b.effRan e' = true →
        ∃ d, b.effDeps e' = [d] ∧ d.sig = .src (var (A.b k).x)) ∧
      ∀ j i, A.role e' = .txt j i → b.effRan e' = true →
        ∃ d, b.effDeps e' = [d] ∧ d.sig = .src (var i) ∧ cel b (.txt j) = .val (.str d.val.v.text) := by
    intro h1 h2
    refine ⟨fun k hr hran => ?_, fun j i hr hran => ?_⟩
    · obtain ⟨e1, e2⟩ := h1 (by rw [hr]; simp)
      rw [e2]; exact (h e').1 k hr (by rw [← e1]; exact hran)
    · obtain ⟨e1, e2⟩ := h1 (by rw [hr]; simp)
      rw [e2, h2 j i hr]; exact (h e').2 j i hr (by rw [← e1]; exact hran)
  cases m with
  | same hv hd _ ho _ =>
    exact keep (fun _ => ⟨ho.ran _ (fun h => h), ho.deps _ (fun h => h)⟩) (fun j i _ => by unfold cel; rw [hv])
  | uset i v hi _ hv hd _ ho _ =>
    exact keep (fun _ => ⟨ho.ran _ (fun h => h), ho.deps _ (fun h => h)⟩)
      (fun j _ _ => by unfold cel; rw [hv, fset_ne _ _ (by have := ix_odd (.txt j); omega)])
  | kill e hv hd _ ho hdp hrn _ _ _ =>
    refine keep (fun _ => ?_) (fun j _ _ => by unfold cel; rw [hv]; exact before_cell e a _ (by simp))
    by_cases he : e' = e
    · subst he; exact ⟨hrn, hdp⟩
    · exact ⟨ho.ran _ he, ho.deps _ he⟩
  | fresh e _ hf hv hd _ ho _ hr _ _ _ =>
    by_cases he : e' = e
    · subst he
      exact ⟨(fun _ _ h => by rw [hr] at h; cases h), fun _ _ _ h => by rw [hr] at h; cases h⟩
    · exact keep (fun _ => ⟨ho.ran _ he, ho.deps _ he⟩) (fun j i _ => by unfold cel; rw [hv])
  | prun e he hv hd _ ho _ =>
    refine keep (fun hne => ?_) (fun j i _ => by unfold cel; rw [hv])
    have hne : e' ≠ e := fun h => by rw [h] at hne; exact hne he
    exact ⟨ho.ran _ hne, ho.deps _ hne⟩
  | role e he hda _ hkids hv hd _ ho hdeps hran _ _ _ _ =>
    by_cases hre : e' = e
    · subst hre
      refine ⟨fun k hr _ => ?_, fun j i hr _ => ?_⟩
      · simp only [tracked, hr] at hdeps
        obtain ⟨d, l, h1, h2, h3⟩ := List.map_eq_cons_iff.mp hdeps
        rw [List.map_eq_nil_iff] at h3; subst h3
        exact ⟨d, h1, (Prod.mk.inj h2).1⟩
      · simp only [tracked, hr] at hdeps
        obtain ⟨d, l, h1, h2, h3⟩ := List.map_eq_cons_iff.mp hdeps
        rw [List.map_eq_nil_iff] at h3; subst h3
        refine ⟨d, h1, (Prod.mk.inj h2).1, ?_⟩
        unfold cel; rw [hv]; simp only [App.graph, hr, rv_txt, fset_same]
        rw [(Prod.mk.inj h2).2]
    · refine keep (fun _ => ⟨ho.ran _ hre, ho.deps _ hre⟩) (fun j i hr => ?_)
      unfold cel; rw [hv]
      refine role_cell hw e he a _ (by simp) (by simp) (by simp) (by simp) (fun j' i' hj => ?_)
      intro hc; cases hc; exact hre (hw.txt _ _ _ _ _ hr hj)

theorem fail_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : ∀ e, A.role e ≠ .prog → e ∉ a.failed) :
    ∀ e, A.role e ≠ .prog → e ∉ b.failed := by
  intro e' hr hf
  cases m with
  | same _ _ _ ho _ => exact h e' hr (ho.fail _ (fun h => h) hf)
  | uset i v _ _ _ _ _ ho _ => exact h e' hr (ho.fail _ (fun h => h) hf)
  | kill e _ _ _ ho _ _ hff _ _ =>
    by_cases he : e' = e
    · subst he; exact h e' hr (hff hf)
    · exact h e' hr (ho.fail _ he hf)
  | fresh e _ _ _ _ _ ho _ _ _ hff _ =>
    by_cases he : e' = e
    · subst he; exact hff hf
    · exact h e' hr (ho.fail _ he hf)
  | prun e he _ _ _ ho _ =>
    exact h e' hr (ho.fail _ (fun h => by rw [h] at hr; exact hr he) hf)
  | role e _ _ _ _ _ _ _ ho _ _ _ hff _ _ =>
    by_cases he : e' = e
    · subst he; exact hff hf
    · exact h e' hr (ho.fail _ he hf)

omit hw in
theorem susp_mv {Q : Nat → W → Prop} {a b : St W} (m : Mv A Q a b) (h : ∀ e, a.susp e = false) :
    ∀ e, b.susp e = false := by
  have key : ∀ X, Oth a b X → ∀ e, b.susp e = false := fun X ho e => by
    cases hb : b.susp e with
    | false => rfl
    | true => have := ho.susp e hb; rw [h e] at this; cases this
  cases m with
  | same _ _ _ ho _ => exact key _ ho
  | uset i v _ _ _ _ _ ho _ => exact key _ ho
  | kill e _ _ _ ho _ _ _ _ _ => exact key _ ho
  | fresh e _ _ _ _ _ ho _ _ _ _ _ => exact key _ ho
  | prun e _ _ _ _ ho _ => exact key _ ho
  | role e _ _ _ _ _ _ _ ho _ _ _ _ _ _ => exact key _ ho

theorem good_steps {a b : St W} (s : Steps A IsVar a b) (t : Td A IsVar b) (h : Good A a) : Good A b := by
  have h' := s.keep (I := fun st => Lis A st ∧ Tim A st ∧ Rep A st ∧ Fst A st ∧ Usr A st ∧ Shown A st ∧
      (∀ e, A.role e ≠ .prog → e ∉ st.failed) ∧ ∀ e, st.susp e = false)
    (fun a b m ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨lis_mv hw m h1, tim_mv hw m h2, rep_mv hw m h3,
      fst_mv hw m h4, usr_mv hw m h5, shown_mv hw m h6, fail_mv hw m h7, susp_mv m h8⟩)
    ⟨h.lis, h.tim, h.rep, h.fst, h.usr, h.shown, h.fail, h.susp⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, t⟩

theorem good_go {a b : St W} (g : Go A IsVar a b) (h : Good A a) : Good A b :=
  let ⟨s, t⟩ := g h.td; good_steps hw s t h

/-! ## The steps of the host and the assignments keep the invariants -/

/-- A step outside the effects: the records of the effects are the same, and an effect without
    dependencies stays clean. -/
structure Hf (a b : St W) : Prop where
  life : b.life = a.life
  deps : b.effDeps = a.effDeps
  ran : b.effRan = a.effRan
  fail : b.failed = a.failed
  clean : ∀ y, a.effStatus y = .clean → a.effDeps y = [] → b.effStatus y = .clean

omit hw in
theorem Hf.refl (a : St W) : Hf a a := ⟨rfl, rfl, rfl, rfl, fun _ h _ => h⟩

omit hw in
theorem Hf.trans {a b c : St W} (h : Hf a b) (k : Hf b c) : Hf a c :=
  ⟨k.life.trans h.life, k.deps.trans h.deps, k.ran.trans h.ran, k.fail.trans h.fail,
    fun y h1 h2 => k.clean y (h.clean y h1 h2) (by rw [h.deps]; exact h2)⟩

omit hw in
theorem set_hf (st : St W) (i : Nat) (v : W) : Hf st (SvelteReactivity.set A.graph st i v) := by
  have f := set_frm A.graph (R := fun _ _ => True) st i v trivial
  exact ⟨f.life, f.deps, f.ran, f.fail, fun y h1 h2 => f.clean y h1 (by rw [h2]; intro d hd; cases hd)⟩

omit hw in
theorem put_hf (c : Cell) (v : W) (st : St W) : Hf st (put A c v st) := set_hf st _ v

theorem put_cel (c d : Cell) (v : W) (st : St W) : cel (put A c v st) d = if d = c then v else cel st d := by
  unfold cel put; rw [set_val _ (eqOk hw), fset_apply]; simp only [ix_inj]

theorem put_vr (c : Cell) (v : W) (st : St W) (i : Nat) : vr (put A c v st) i = vr st i := by
  unfold vr put; rw [set_val _ (eqOk hw), fset_ne _ _ (var_ne_ix _ _)]

theorem setv_cel (i : Nat) (v : W) (st : St W) (c : Cell) :
    cel (SvelteReactivity.set A.graph st (var i) v) c = cel st c := by
  unfold cel; rw [set_val _ (eqOk hw), fset_ne _ _ (ix_ne_var _ _)]

theorem setv_vr (i j : Nat) (v : W) (st : St W) :
    vr (SvelteReactivity.set A.graph st (var i) v) j = if j = i then v else vr st j := by
  unfold vr; rw [set_val _ (eqOk hw), fset_apply]; simp only [var_inj]

theorem Good.host {a b : St W} (h : Good A a) (f : Hf a b) (h1 : ∀ k, cel b (.lis k) = cel a (.lis k))
    (h2 : ∀ k, cel b (.first k) = cel a (.first k)) (h3 : ∀ j, cel b (.txt j) = cel a (.txt j))
    (t : Tim A b) (r : Rep A b) : Good A b := by
  have hd := St.life_dead f.life
  have ht := td_of_life f.life
  refine ⟨fun k hk => ?_, t, r, fun k hk hs => ?_, fun e k hr hran => ?_, fun e => ?_, ?_, ?_, ?_⟩
  · unfold Alive; rw [h1, hd, f.ran, ht]; exact h.lis k hk
  · rw [hd, f.ran, h2]; exact h.fst k hk hs
  · rw [f.ran] at hran; rw [f.deps]
    obtain ⟨a1, a2⟩ := h.usr e k hr hran
    exact ⟨f.clean _ a1 a2, a2⟩
  · rw [f.ran, f.deps]; simp only [h3]; exact h.shown e
  · rw [f.fail]; exact h.fail
  · intro e; rw [St.life_susp f.life]; exact h.susp e
  · unfold Td; rw [ht]; exact h.td

/-- A step outside the effects that keeps the cells of the invariants. -/
theorem Good.quiet {a b : St W} (h : Good A a) (f : Hf a b)
    (hc : ∀ c, (∀ p : HProp, p.isScroll = false → c ≠ .prop p) → cel b c = cel a c) : Good A b := by
  have nx : ∀ c, (∀ p, c ≠ .prop p) → cel b c = cel a c := fun c h => hc c (fun p _ => h p)
  have ns : ∀ q : HProp, q.isScroll = true → cel b (.prop q) = cel a (.prop q) := fun q hq =>
    hc _ (fun p hp h => by cases h; rw [hq] at hp; cases hp)
  refine h.host hw f (fun _ => nx _ (by simp)) (fun _ => nx _ (by simp)) (fun _ => nx _ (by simp)) ?_ ?_
  · exact h.tim.same (by unfold hst; rw [nx _ (by simp)]) (nx _ (by simp))
      (fun _ _ h => by rw [nx _ (by simp)] at h; exact h) (fun _ _ => nx _ (by simp))
  · exact h.rep.same (by unfold hst; rw [nx _ (by simp)]) (by unfold posOf; rw [ns _ rfl, ns _ rfl])

theorem handler_cel (k : Nat) (st : St W) (c : Cell) : cel (handler A k st) c =
    if (A.b k).p.isScroll = true ∧ c = .scr k then flag true
    else if (A.b k).p.isScroll = true ∧ c = .tim k then .time (clock st + A.busy) else cel st c := by
  unfold handler
  dsimp only
  rw [setv_cel hw]
  split
  · rename_i hs
    simp only [put_cel hw, hs, true_and]
    by_cases h1 : c = .scr k
    · subst h1; simp
    · by_cases h2 : c = .tim k
      · subst h2; simp [clock]
      · simp [h1, h2]
  · rename_i hs; simp [hs]

theorem handler_vr (k : Nat) (st : St W) (i : Nat) : vr (handler A k st) i =
    if i = (A.b k).x then cel st (.prop (A.b k).p) else vr st i := by
  unfold handler
  dsimp only
  rw [setv_vr hw]
  split
  · split <;> simp [put_cel hw]
  · split <;> simp [put_vr hw]

omit hw in
theorem handler_hf (k : Nat) (st : St W) : Hf st (handler A k st) := by
  unfold handler
  dsimp only
  refine Hf.trans ?_ (set_hf _ _ _)
  split
  · exact (put_hf _ _ _).trans (put_hf _ _ _)
  · exact Hf.refl _

/-- The state in which the listeners of an event run: a `scroll` event is an entry of the history. -/
def fired (t : Target) (e : HEv) (st : St W) : St W :=
  if t = .window ∧ e.type = "scroll" then
    put A .hist (.hist ((cel st .hist).h ++ [.ev (cel st .now).t])) st else st

omit hw in
theorem listens_scroll {p : HProp} {t : Target} {e : HEv} (hs : p.isScroll = true) (h : p.listens t e = true) :
    t = .window ∧ e.type = "scroll" := by
  cases p <;> simp [HProp.isScroll] at hs <;> 
    (simp only [HProp.listens, HProp.target, HProp.isScroll, ite_true, Bool.and_eq_true, beq_iff_eq] at h
     exact ⟨of_decide_eq_true h.1, h.2⟩)

theorem fired_good (t : Target) (e : HEv) {st : St W} (h : Good A st) : Good A (fired (A := A) t e st) := by
  unfold fired
  split
  · have nx : ∀ c, c ≠ .hist → cel (put A .hist (.hist ((cel st .hist).h ++ [.ev (cel st .now).t])) st) c = cel st c :=
      fun c hc => by rw [put_cel hw, ite_eq_right hc]
    have hh : hst (put A .hist (.hist ((cel st .hist).h ++ [.ev (cel st .now).t])) st) = hst st ++ [.ev (clock st)] := by
      unfold hst; rw [put_cel hw]; simp [W.h, clock]
    refine h.host hw (put_hf _ _ _) (fun _ => nx _ (by simp)) (fun _ => nx _ (by simp)) (fun _ => nx _ (by simp)) ?_ ?_
    · intro k hk hs
      rw [nx _ (by simp)] at hs
      obtain ⟨x, hx, u, h1, h2, h3, h4⟩ := h.tim k hk hs
      refine ⟨x, by rw [hh]; simp [hx], u, h1, ?_⟩
      unfold clock at *
      rw [nx _ (by simp), nx _ (by simp)]; exact ⟨h2, h3, h4⟩
    · exact h.rep.snoc _ hh trivial (by unfold posOf; rw [nx _ (by simp), nx _ (by simp)]; rfl)
  · exact h

theorem fire_good (t : Target) (e : HEv) {st : St W} (h : Good A st) : Good A (fire A t e st) := by
  have h0 := fired_good hw t e h
  have hin : t = .window ∧ e.type = "scroll" → .ev (clock st) ∈ hst (fired (A := A) t e st) ∧
      clock (fired (A := A) t e st) = clock st := by
    intro hs; unfold fired; rw [ite_eq_left hs]
    exact ⟨by unfold hst; rw [put_cel hw]; simp [W.h, clock], by unfold clock; rw [put_cel hw]; simp⟩
  refine (foldl_induct (I := fun s => Good A s ∧ hst s = hst (fired (A := A) t e st) ∧
    clock s = clock (fired (A := A) t e st)) (List.range A.nB) (fired (A := A) t e st) ⟨h0, rfl, rfl⟩
    (fun s k _ ⟨g, e1, e2⟩ => ?_)).1
  split
  · rename_i hl
    have hh : hst (handler A k s) = hst s := by unfold hst; rw [handler_cel hw]; simp
    have hc : cel (handler A k s) .now = cel s .now := by rw [handler_cel hw]; simp
    refine ⟨?_, hh.trans e1, by unfold clock at *; rw [hc]; exact e2⟩
    by_cases hs : (A.b k).p.isScroll = true
    · have hwin := listens_scroll hs hl.2
      refine g.host hw (handler_hf k s) (fun _ => by rw [handler_cel hw]; simp) (fun _ => by rw [handler_cel hw]; simp)
        (fun _ => by rw [handler_cel hw]; simp) ?_ ?_
      · refine g.tim.start hw.busy k (.ev (clock s)) ?_ rfl (fun y hy => by rw [hh]; exact hy) hc
          (fun j _ hj => by rw [handler_cel hw]; simp [hj]) (fun j _ hj => by rw [handler_cel hw]; simp [hj])
          (by rw [handler_cel hw]; simp [hs])
        rw [hh, e1, e2, (hin hwin).2]; exact (hin hwin).1
      · exact g.rep.same hh (by unfold posOf; rw [handler_cel hw, handler_cel hw]; simp)
    · refine g.quiet hw (handler_hf k s) (fun c _ => ?_)
      rw [handler_cel hw]; simp [hs]
  · exact ⟨g, e1, e2⟩

/-- What `advance` does: only the time and the marks change, and a mark stays only while its timer
    is pending. -/
theorem advance_facts (t : Nat) (st : St W) : Hf st (advance A t st) ∧
    (∀ c, c ≠ .now → (∀ k, c ≠ .scr k) → cel (advance A t st) c = cel st c) ∧
    clock (advance A t st) = max t (clock st) ∧
    (∀ i, vr (advance A t st) i = vr st i) ∧
    (∀ k, cel (advance A t st) (.scr k) = flag true → cel st (.scr k) = flag true) ∧
    ∀ k, k < A.nB → cel (advance A t st) (.scr k) = flag true →
      max t (clock st) < (cel st (.tim k)).t := by
  unfold advance
  generalize hs0 : put A .now (.time (max t (cel st .now).t)) st = s0
  have h0 : Hf st s0 := by rw [← hs0]; exact put_hf _ _ _
  have hc0 : ∀ c, c ≠ .now → cel s0 c = cel st c := fun c hc => by rw [← hs0, put_cel hw, ite_eq_right hc]
  have hn0 : clock s0 = max t (clock st) := by unfold clock; rw [← hs0, put_cel hw]; simp [W.t]
  have hv0 : ∀ i, vr s0 i = vr st i := fun i => by rw [← hs0, put_vr hw]
  have key := foldl_facts
    (f := fun s k => if (cel s (.tim k)).t ≤ (cel s .now).t then put A (.scr k) (flag false) s else s)
    (I := fun s => Hf st s ∧ (∀ c, c ≠ .now → (∀ k, c ≠ .scr k) → cel s c = cel st c) ∧
      clock s = max t (clock st) ∧ (∀ i, vr s i = vr st i) ∧ (∀ k, cel s (.scr k) = flag true → cel st (.scr k) = flag true))
    (F := fun s k => cel s (.scr k) = flag true → max t (clock st) < (cel st (.tim k)).t)
    (fun s j k _ hF hs => by
      split at hs
      · rw [put_cel hw] at hs
        split at hs
        · cases hs
        · exact hF hs
      · exact hF hs)
    (List.range A.nB) s0
    ⟨h0, fun c h _ => hc0 c h, hn0, hv0, fun k h => by rw [hc0 _ (by simp)] at h; exact h⟩
    (fun s k _ ⟨i1, i2, i3, i4, i5⟩ => by
      split
      · refine ⟨⟨i1.trans (put_hf _ _ _), fun c h1 h2 => ?_, ?_, fun i => by rw [put_vr hw]; exact i4 i, fun j h => ?_⟩, fun h => ?_⟩
        · rw [put_cel hw, ite_eq_right (h2 k)]; exact i2 c h1 h2
        · unfold clock at *; rw [put_cel hw]; simpa using i3
        · rw [put_cel hw] at h
          split at h
          · cases h
          · exact i5 j h
        · rw [put_cel hw] at h; simp at h
      · rename_i hn
        refine ⟨⟨i1, i2, i3, i4, i5⟩, fun _ => ?_⟩
        rw [← i3, ← i2 (.tim k) (by simp) (by simp)]; unfold clock; omega)
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, i6⟩ := key
  exact ⟨i1, i2, i3, i4, i5, fun k hk => i6 k (List.mem_range.mpr hk)⟩

theorem advance_good (t : Nat) {st : St W} (h : Good A st) : Good A (advance A t st) := by
  obtain ⟨i1, i2, i3, _, i5, i6⟩ := advance_facts hw t st
  refine h.host hw i1 (fun _ => i2 _ (by simp) (by simp)) (fun _ => i2 _ (by simp) (by simp))
    (fun _ => i2 _ (by simp) (by simp)) ?_ ?_
  · intro k hk hs
    obtain ⟨x, hx, u, h1, h2, h3, _⟩ := h.tim k hk (i5 k hs)
    refine ⟨x, by unfold hst; rw [i2 _ (by simp) (by simp)]; exact hx, u, h1, ?_⟩
    rw [i2 (.tim k) (by simp) (by simp), i3]
    exact ⟨h2, by omega, i6 k hk hs⟩
  · exact h.rep.same (by unfold hst; rw [i2 _ (by simp) (by simp)])
      (by unfold posOf; rw [i2 _ (by simp) (by simp), i2 _ (by simp) (by simp)])

theorem move_cel (x y : Val) (st : St W) (c : Cell) : cel (step A st (.move x y)) c =
    if c = .hist then .hist (hst st ++ [.moved x y]) else if c = .prop .scrollY then .val y
    else if c = .prop .scrollX then .val x else cel st c := by
  simp only [step, put_cel hw]; rfl

/-- **Every step keeps the invariants.** -/
theorem good_step (s : Step) {st : St W} (h : Good A st) : Good A (step A st s) := by
  cases s with
  | assign i v => exact h.quiet hw (set_hf _ _ _) (fun c _ => setv_cel hw i _ st c)
  | change p v =>
    simp only [step]; split
    · exact h
    · rename_i hp
      refine h.quiet hw (put_hf _ _ _) (fun c hc => ?_)
      rw [put_cel hw, ite_eq_right (hc p (by simpa using hp))]
  | move x y =>
    have nx : ∀ c, c ≠ .hist → c ≠ .prop .scrollY → c ≠ .prop .scrollX → cel (step A st (.move x y)) c = cel st c :=
      fun c h1 h2 h3 => by rw [move_cel hw]; simp [h1, h2, h3]
    have hh : hst (step A st (.move x y)) = hst st ++ [.moved x y] := by
      unfold hst; rw [move_cel hw]; simp [W.h, hst]
    refine h.host hw ((put_hf _ _ _).trans ((put_hf _ _ _).trans (put_hf _ _ _)))
      (fun _ => nx _ (by simp) (by simp) (by simp)) (fun _ => nx _ (by simp) (by simp) (by simp))
      (fun _ => nx _ (by simp) (by simp) (by simp)) ?_ ?_
    · intro k hk hs
      rw [nx _ (by simp) (by simp) (by simp)] at hs
      obtain ⟨z, hz, u, h1, h2, h3, h4⟩ := h.tim k hk hs
      refine ⟨z, by rw [hh]; simp [hz], u, h1, ?_⟩
      unfold clock at *
      rw [nx _ (by simp) (by simp) (by simp), nx _ (by simp) (by simp) (by simp)]; exact ⟨h2, h3, h4⟩
    · refine h.rep.snoc _ hh trivial ?_
      unfold posOf; rw [move_cel hw, move_cel hw]; simp [nextPos, W.v]
  | fire t e => exact fire_good hw t e h
  | advance t => exact advance_good hw t h
  | flush n => exact good_go hw (flushed_go hw hw.user n st) h
  | destroy e => exact good_go hw (destroyTop_go hw hw.user e st) h
  | create e => exact good_go hw (createTop_go hw e st) h
  | pause e => exact good_go hw (pause_go e st) h
  | resume e => exact good_go hw (resume_go e st) h
  | get s =>
    exact h.quiet hw ⟨rfl, rfl, rfl, rfl, fun _ h _ => h⟩ (fun _ _ => rfl)

/-- **The invariants hold in every state that a page reaches.** -/
theorem good_reach {st : St W} (h : Reach A st) : Good A st := by
  induction h with
  | init vals hs =>
    refine ⟨fun k hk => ?_, fun k _ h => ?_, ?_, fun k hk hs' hd => ?_, fun _ _ _ h => ?_,
      fun _ => ⟨fun _ _ h => ?_, fun _ _ _ h => ?_⟩, fun _ _ h => ?_, fun _ => rfl, fun _ _ h => ?_⟩
    · have hl : cel (init A.graph vals) (.lis k) = flag false := hs.lis k
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [hl] at h; cases h
      · have h2 := h.2; cases h2
      · cases h
      · have h2 := h.2; cases h2
    · have hl : cel (init A.graph vals) (.scr k) = flag false := hs.scr k
      rw [hl] at h; cases h
    · have hh : hst (init A.graph vals) = [] := by
        show (vals (ix .hist)).h = []; rw [hs.hist]; rfl
      exact ⟨_, by rw [hh]; rfl, fun pre a post he => by rw [hh] at he; simp at he⟩
    · exfalso
      have hp := (hw.r k hk hs').2.1
      have hd' : (!(decide ((A.b k).r < A.graph.nEff ∧ A.graph.parent (A.b k).r = none))) = false := hd
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hd'
      have : some (A.b k).inst = none := hp.symm.trans hd'.2
      cases this
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
  | step s _ ih => exact good_step hw s ih

/-- The states of a page are states of the machine of Annex D.1. -/
theorem reach_machine {st : St W} (h : Reach A st) : Reachable A.graph st := by
  have hset : ∀ (c : Cell) (v : W) (s : St W), Reachable A.graph s → Reachable A.graph (put A c v s) :=
    fun c v s h => .set _ _ h
  induction h with
  | init vals _ => exact .init vals
  | step s _ ih =>
    rename_i st _
    cases s with
    | assign i v => exact .set _ _ ih
    | change p v => simp only [step]; split
                    · exact ih
                    · exact hset _ _ _ ih
    | move x y => exact hset _ _ _ (hset _ _ _ (hset _ _ _ ih))
    | fire t e =>
      refine foldl_induct (I := Reachable A.graph) _ _ ?_ (fun s k _ hs => ?_)
      · split
        · exact hset _ _ _ ih
        · exact ih
      · split
        · unfold handler; dsimp only; refine .set _ _ ?_
          split
          · exact hset _ _ _ (hset _ _ _ hs)
          · exact hs
        · exact hs
    | advance t =>
      refine foldl_induct (I := Reachable A.graph) _ _ (hset _ _ _ ih) (fun s k _ hs => ?_)
      split
      · exact hset _ _ _ hs
      · exact hs
    | flush n =>
      simp only [step, flushed]
      cases hf : flush A.graph n st with
      | ok st' => exact .flushOk n ih hf
      | depthExceeded st' => exact .flushDepth n ih hf
      | error st' => exact .flushError n ih hf
    | destroy e => exact .destroy _ ih
    | create e => exact .createTop _ ih
    | pause e => exact .pause _ ih
    | resume e => exact .resume _ ih
    | get s => exact .get _ ih

end

end SvelteRender.Pkg16SpecialElements05
