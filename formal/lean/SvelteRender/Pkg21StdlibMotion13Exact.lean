/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: what `on_called` and `on_order`
  (`Pkg21StdlibMotion13Reqs.lean`) leave open:

  * `on_called_exact` (lib.events.on.listener): a listener is called, whatever the functions called before it
    do, when they add listeners, dispatch events or throw too, unless propagation is stopped, a delegated
    handler throws, or the listener is removed;
  * `on_order_called` (lib.events.on.order): the delegated handlers of the nodes inside have been called when
    the listener is.
-/
import SvelteRender.Pkg12Events02Values
import SvelteRender.Pkg21StdlibMotion13Reqs

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (ddel_stoppedAt stopsB throwsB)

/-! ## Properties of the world in a dispatch -/

/-- One listener keeps a property of the world that every run of user code keeps. -/
theorem closed_invoke {P : Prog} {I : W → Prop} (hI : Closed P Grow I) {n : Nat} {X : Env1}
    (hX : X.D = disp P n) (hP : X.P = P) (j b : Nat) (cap : Bool) (l : Lis Hd) {s : DS} (h : I s.w) :
    I (winvoke X j b cap s l).w := by
  have hC : KeepsCtx X.D := by rw [hX]; exact disp_ctx P n
  have ha : ∀ as w, I w → I (acts X.D as w) := by rw [hX]; exact fun as w h => actsN_ind hI n as w h
  refine winvoke_ind (Q := fun s => I s.w) ⟨fun s a e h => hI.ctx _ a e h, fun _ _ _ _ _ h => h⟩ hC
    (rel_grow hX) j cap l ⟨fun s x g _ hn hq => ?_, fun s hp hq => hI.once _ b l hp hq,
      fun s0 s c hp h0 _ ht hq hk hn hat hph => ?_⟩ s h
  · exact ha _ _ (hI.pushDel s.w _ _ _ g x b hn hq)
  · have := hI.pushOwn s0.w s.w X.ev X.E.type c b l hp h0 ht hq hk hn hat hph
    rw [← hP] at this
    exact ha _ _ this

/-- Two properties at once; the relation of the first may be a weaker one. -/
theorem Closed.and {P : Prog} {T T' : W → W → Prop} {I I' : W → Prop} (h : Closed P T I)
    (h' : Closed P T' I') (ht : ∀ w w', T w w' → T' w w') : Closed P T fun w => I w ∧ I' w where
  get w s k := ⟨h.get w s k.1, h'.get w s k.2⟩
  on w x t f o k := ⟨h.on w x t f o k.1, h'.on w x t f o k.2⟩
  listen w x t f o k := ⟨h.listen w x t f o k.1, h'.listen w x t f o k.2⟩
  off w i k := ⟨h.off w i k.1, h'.off w i k.2⟩
  abort w a k := ⟨h.abort w a k.1, h'.abort w a k.2⟩
  ctx w a e k := ⟨h.ctx w a e k.1, h'.ctx w a e k.2⟩
  once w b l p k := ⟨h.once w b l p k.1, h'.once w b l p k.2⟩
  pushDel w ev t p g x b hn k := ⟨h.pushDel w ev t p g x b hn k.1, h'.pushDel w ev t p g x b hn k.2⟩
  pushOwn w0 w ev t c b l hp k0 hT k hk hn hat hph :=
    ⟨h.pushOwn w0 w ev t c b l hp k0.1 hT k.1 hk hn hat hph,
      h'.pushOwn w0 w ev t c b l hp k0.2 (ht _ _ hT) k.2 hk hn hat hph⟩
  start w k := ⟨h.start w k.1, h'.start w k.2⟩
  done w0 w r k0 k hg := ⟨h.done w0 w r k0.1 k.1 hg, h'.done w0 w r k0.2 k.2 hg⟩
  oof w k := ⟨h.oof w k.1, h'.oof w k.2⟩

/-- The target `x` has the listener `L` with the identity `i`, or the listener was removed. -/
def Here (i x : Nat) (L : Lis Hd) (w : W) : Prop := L ∈ own w.doc x ∨ Gone i w

/-- Listeners are removed. -/
theorem Here.drop {i x : Nat} {L : Lis Hd} (hu : uidOf L = some i) {w : W} (hi : LInv w) (h : Here i x L w)
    (p : Nat → Lis Hd → Bool) {w' : W} (hd : w'.doc = dropLis w.doc p) (hn : w'.next = w.next) :
    Here i x L w' := by
  have hs : ∀ y, ∀ l ∈ own w'.doc y, l ∈ own w.doc y := fun y l hl => by
    rw [hd, own_drop] at hl; exact (List.mem_filter.mp hl).1
  rcases h with h | h
  · by_cases hL : L ∈ own w'.doc x
    · exact .inl hL
    · refine .inr (gone_iff.mpr ⟨by rw [hn]; exact hi.next x L h i hu, fun y l hl hl' => hL ?_⟩)
      obtain ⟨rfl, rfl⟩ := hi.uniq y x l L (hs y l hl) h (hl'.trans hu.symm)
      exact hl
  · exact .inr (gone_iff.mpr ⟨by rw [hn]; exact h.1, fun y l hl => (gone_iff.mp h).2 y l (hs y l hl)⟩)

/-- Listeners are added, or stay. -/
theorem Here.grow {i x : Nat} {L : Lis Hd} {w w' : W} (h : Here i x L w) (hg : Grow w w')
    (hs : ∀ y, ∀ l ∈ own w.doc y, l ∈ own w'.doc y) : Here i x L w' :=
  h.imp (hs x L) fun h => (hg.gone i h).1

theorem addEventListener_own (w : W) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    ∀ y, ∀ l ∈ own w.doc y, l ∈ own (addEventListener w m x t f o).doc y := by
  intro y l hl
  rcases addEventListener_cases w m x t f o with ⟨e, _⟩ | ⟨_, e⟩ <;> rw [e]
  · exact hl
  · simp only [own_add]; split
    · exact List.mem_append_left _ hl
    · exact hl

/-- **The invariant, and that the listener is at its target or was removed, are kept by every run of user
    code.** -/
theorem here_closed (P : Prog) {i x : Nat} {L : Lis Hd} (hu : uidOf L = some i) :
    Closed P Grow fun w => Inv P w ∧ Here i x L w where
  get w s k := ⟨(inv_closed P).get w s k.1, k.2⟩
  on w y t f o k := ⟨(inv_closed P).on w y t f o k.1, k.2.grow (on_grow w y t f o)
    (addEventListener_own w true y t f o)⟩
  listen w y t f o k := ⟨(inv_closed P).listen w y t f o k.1, k.2.grow (addEventListener_grow w false y t f o)
    (addEventListener_own w false y t f o)⟩
  off w a k := ⟨(inv_closed P).off w a k.1, by
    unfold off; split
    · exact k.2.drop hu k.1.lis _ rfl rfl
    · exact k.2⟩
  abort w a k := ⟨(inv_closed P).abort w a k.1, k.2.drop hu k.1.lis _ rfl rfl⟩
  ctx w a e k := ⟨(inv_closed P).ctx w a e k.1, k.2⟩
  once w b l p k := ⟨(inv_closed P).once w b l p k.1, by
    unfold dropOnce; split
    · exact k.2.drop hu k.1.lis _ rfl rfl
    · exact k.2⟩
  pushDel w ev t p g y b hn k := ⟨(inv_closed P).pushDel w ev t p g y b hn k.1, k.2⟩
  pushOwn w0 w ev t c b l hp k0 hT k hk hn hat hph :=
    ⟨(inv_closed P).pushOwn w0 w ev t c b l hp k0.1 hT k.1 hk hn hat hph, k.2⟩
  start w k := ⟨(inv_closed P).start w k.1, k.2⟩
  done w0 w r k0 k hg := ⟨(inv_closed P).done w0 w r k0.1 k.1 hg, k.2⟩
  oof w k := ⟨(inv_closed P).oof w k.1, k.2⟩

/-! ## The calls of one listener -/

/-- A call of a delegated handler that throws. -/
def delThrows (P : Prog) (o : Obs) : Bool := o.call.kind == .delegated && (P.fx o.call.h.fn).throws

/-- A function stopped propagation in the dispatch, or a delegated handler threw. -/
def Blocked (P : Prog) (os : List Obs) : Prop := ∃ o ∈ os, stops P o = true ∨ delThrows P o = true

theorem Blocked.append {P : Prog} {a : List Obs} (h : Blocked P a) (b : List Obs) : Blocked P (a ++ b) := by
  obtain ⟨o, ho, h⟩ := h; exact ⟨o, List.mem_append_left _ ho, h⟩

/-- The dispatch is blocked, or propagation is not stopped, the calls of the listener `i` are `C`, and, if
    `t`, no delegated handler has thrown for the listener that runs. -/
def Track (P : Prog) (i : Nat) (C : List Obs) (t : Bool) (s : DS) : Prop :=
  Blocked P s.own ∨ s.base.stop = false ∧ s.base.imm = false ∧ callsOf i s.own = C ∧
    (t = true → s.base.threw = false)

theorem track_slack {P : Prog} {i : Nat} {C : List Obs} {t : Bool} : Slack (Track P i C t) where
  ctx _ _ _ h := h
  slot s _ _ u hu h := h.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, fun ht => by
    cases u with
    | false => rfl
    | true => have := h.2.2.2 ht; rw [hu rfl] at this; cases this⟩

section

variable {P : Prog} {i : Nat} {C : List Obs} {X : Env1} (hX : X.P = P) (hfx : X.E.fx = fxOf P)
include hfx

omit hX in
/-- A call. The record of a throw is only kept for delegated handlers. -/
theorem track_call {t : Bool} {p : Bool} {a : Nat} {args : List Nat} {c : Call Hd} {s : DS}
    (h : Track P i C t s) (ht : t = true → c.kind = .delegated) :
    Track P i (C ++ callsOf i [⟨X.ev, X.E.type, c, a, args, s.w.act.isSome, s.w.aeff, p⟩]) t
      (userCall X p a args c s) := by
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact .inl (h.append _)
  · cases hs : stops P ⟨X.ev, X.E.type, c, a, args, s.w.act.isSome, s.w.aeff, p⟩ with
    | true => exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), .inl hs⟩
    | false =>
      have hs' : (P.fx c.h.fn).stop = false ∧ (P.fx c.h.fn).imm = false := by
        simpa [stops, stopsB, fxOf] using hs
      cases hd : delThrows P ⟨X.ev, X.E.type, c, a, args, s.w.act.isSome, s.w.aeff, p⟩ with
      | true => exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), .inr hd⟩
      | false =>
        refine .inr ⟨by simp [userCall, call, h1, hfx, fxOf, hs'], by simp [userCall, call, h2, hfx, fxOf, hs'],
          ?_, fun k => ?_⟩
        · rw [← h3]; simp [callsOf, userCall]
        · have : (P.fx c.h.fn).throws = false := by simpa [delThrows, ht k] using hd
          simp [userCall, call, h4 k, hfx, fxOf, this]

variable (hC : KeepsCtx X.D)
include hC

/-- DispatchDelegated calls no listener. -/
theorem track_ddel {t : Bool} (p : Bool) (j b : Nat) {s : DS} (h : Track P i C t s) :
    Track P i C t (wddel X p j b s) :=
  wddel_ind track_slack hC (fun s x g _ _ hq => by
    have := track_call (X := X) (p := p) (a := x) (args := [X.ev]) (c := ⟨g, x, b, .delegated, false⟩) hfx hq
      (fun _ => rfl)
    simpa [callsOf] using this) j s h

/-- Another listener, or one for the other phase. -/
theorem track_other (j b : Nat) (cap : Bool) (k : Lis Hd) {s : DS} (h : Track P i C false s)
    (hk : uidOf k ≠ some i ∨ forPhase X.E.type cap k = false) : Track P i C false (winvoke X j b cap s k) := by
  rcases hk with hk | hk
  · refine winvoke_ind (T := fun _ _ => True) track_slack hC (rel_true X) j cap k ⟨?_, ?_, ?_⟩ s h
    · intro s x g _ _ hq
      have := track_call (X := X) (p := passiveOf X.P b X.E.type k) (a := x) (args := [X.ev])
        (c := ⟨g, x, b, .delegated, false⟩) hfx hq (fun _ => rfl)
      simpa [callsOf] using this
    · exact fun _ _ hq => hq
    · intro _ s c _ _ _ _ hq hok _ _ _
      have hne : c.h.uid ≠ i := fun e => hk (by rw [(ownKind_uid hok).1, e])
      have := track_call (X := X) (p := passiveOf X.P b X.E.type k) (a := b) (args := [X.ev]) (c := c) hfx hq
        (by simp)
      simpa [callsOf, hne] using this
  · unfold winvoke
    rw [hk]; simpa using h

/-- The call that the listener makes. -/
def selfObs (X : Env1) (x : Nat) (c : Bool) (h : Hd) (p : Bool) : Obs :=
  ⟨X.ev, X.E.type, ⟨h, x, x, .managed, c⟩, x, [X.ev], false, false, p⟩

/-- The listener itself, at its turn, when it was not removed: it is called. -/
theorem track_self {t : String} {c : Bool} {h : Hd} (hh : h.uid = i) (ht : X.E.type = t) (j x : Nat)
    {s : DS} (hz : Track P i [] false s) (hp : .managed t c h ∈ (s.w.doc.nd x).listeners) :
    ∃ p, Track P i [selfObs X x c h p] false (winvoke X j x c s (.managed t c h)) := by
  have hph : forPhase X.E.type c (.managed t c h) = true := by simp [forPhase, ht]
  have hown : ∀ (s : DS) (p : Bool), Track P i [] false s → Track P i [selfObs X x c h p] false
      (untracked (userCall X p x [X.ev] ⟨h, x, x, .managed, c⟩) s) := fun s p hq => by
    have := track_call (X := X) (p := p) (a := x) (args := [X.ev]) (c := ⟨h, x, x, .managed, c⟩) hfx
      (track_slack.ctx s none false hq) (by simp)
    have e : [] ++ callsOf i [selfObs X x c h p] = [selfObs X x c h p] := by simp [callsOf, selfObs, hh]
    exact track_slack.ctx _ s.w.act s.w.aeff (e ▸ this)
  refine ⟨passiveOf X.P x X.E.type (.managed t c h), ?_⟩
  generalize hpv : passiveOf X.P x X.E.type (.managed t c h) = p
  rcases hz with hz | hz
  · -- a blocked dispatch stays blocked
    have hcall : ∀ (p : Bool) a args c s, Blocked P s.own → Blocked P (userCall X p a args c s).own :=
      fun _ _ _ _ _ h => h.append _
    exact .inl (winvoke_ind (Q := fun s => Blocked P s.own) (T := fun _ _ => True) ⟨fun _ _ _ h => h,
      fun _ _ _ _ _ h => h⟩ hC (rel_true X) j c _ ⟨fun _ _ _ _ _ hq => hcall _ _ _ _ _ hq, fun _ _ hq => hq,
        fun _ _ _ _ _ _ _ hq _ _ _ _ => hcall _ _ _ _ _ hq⟩ s hz)
  rcases winvoke_cases X j x c s (.managed t c h) with ⟨_, h1 | h1 | h1⟩ | ⟨_, _, _, e⟩
  · rw [hz.2.1] at h1; cases h1
  · rw [hph] at h1; cases h1
  · rw [present_iff.mpr hp] at h1; cases h1
  rw [e]
  have hd : Track P i [] false { s with w := dropOnce s.w x (.managed t c h) } := .inr hz
  have hst : ({ s with w := dropOnce s.w x (.managed t c h) } : DS).base.stop = false := hz.1
  generalize ({ s with w := dropOnce s.w x (.managed t c h) } : DS) = s1 at hd hst
  simp only [wcallback, hpv]
  cases c with
  | true => exact hown s1 _ hd
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have h1 : Track P i [] true { s1 with base := { s1.base with threw := false } } :=
      hd.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, fun _ => rfl⟩
    have h2 := track_ddel hfx hC p j x h1
    rcases h2 with h2 | h2
    · split
      · exact .inl h2
      · exact hown _ p (.inl h2)
    · have h3 : (wddel X p j x { s1 with base := { s1.base with threw := false } }).base.stoppedAt = none := by
        have h3 := h2.1
        rw [wddel_base] at h3 ⊢
        rw [ddel_stoppedAt, h3]
        simp [hst]
      rw [ite_eq_right (by rw [h2.2.2.2 rfl, h3]; simp)]
      exact hown _ p (.inr ⟨h2.1, h2.2.1, h2.2.2.1, by simp⟩)

end

/-! ## The whole dispatch -/

section

variable {P : Prog} {n i x : Nat} {L : Lis Hd} {X : Env1}

/-- The state of a dispatch: the world, the calls `C` of the listener, and, if `g`, that it was removed. -/
structure TS (P : Prog) (i x : Nat) (L : Lis Hd) (C : List Obs) (g : Prop) (s : DS) : Prop where
  inv : Inv P s.w
  here : Here i x L s.w
  track : Track P i C false s
  gone : g → Gone i s.w

variable (hX : X.D = disp P n) (hP : X.P = P) (hfx : X.E.fx = fxOf P) (hu : uidOf L = some i)
include hX hP hfx hu

theorem ts_other {C : List Obs} {g : Prop} (j b : Nat) (cap : Bool) (k : Lis Hd) {s : DS}
    (h : TS P i x L C g s) (hk : uidOf k ≠ some i ∨ forPhase X.E.type cap k = false) :
    TS P i x L C g (winvoke X j b cap s k) := by
  have hC : KeepsCtx X.D := by rw [hX]; exact disp_ctx P n
  obtain ⟨h1, h2⟩ := closed_invoke (here_closed P (x := x) hu) hX hP j b cap k ⟨h.inv, h.here⟩
  exact ⟨h1, h2, track_other hfx hC j b cap k h.track hk, fun hg =>
    ((closed_invoke ((inv_closed P).and (grow_closed P s.w) (fun _ _ _ => trivial)) hX hP j b cap k
      ⟨h.inv, Grow.refl _⟩).2.gone i (h.gone hg)).1⟩

theorem ts_others {C : List Obs} {g : Prop} (j b : Nat) (cap : Bool) : ∀ (ks : List (Lis Hd)) {s : DS},
    TS P i x L C g s → (∀ k ∈ ks, uidOf k ≠ some i ∨ forPhase X.E.type cap k = false) →
      TS P i x L C g (ks.foldl (winvoke X j b cap) s)
  | [], _, h, _ => h
  | k :: ks, _, h, hk => ts_others j b cap ks (ts_other hX hP hfx hu j b cap k h (hk k (by simp)))
      (fun k' h' => hk k' (List.mem_cons_of_mem _ h'))

omit hX hP hfx in
/-- A listener with the identity of `L` is `L`, at its target. -/
theorem ts_uniq {C : List Obs} {g : Prop} {s : DS} (h : TS P i x L C g s) {y : Nat} {k : Lis Hd}
    (hk : k ∈ (s.w.doc.nd y).listeners) (hku : uidOf k = some i) : y = x ∧ k = L := by
  rcases h.here with hl | hl
  · exact h.inv.lis.uniq y x k L (mem_own.mpr ⟨hk, uid_notRoot.mpr ⟨i, hku⟩⟩) hl (hku.trans hu.symm)
  · exact absurd hku (hl.2 y k hk)

/-- Entries of the path that are not that of `L` in its phase. -/
theorem ts_nodes_other {C : List Obs} {g : Prop} (cap : Bool) : ∀ (js : List Nat) {s : DS},
    TS P i x L C g s → (forPhase X.E.type cap L = false ∨ ∀ j ∈ js, (nodesOf X.E.path)[j]? ≠ some x) →
      TS P i x L C g (js.foldl (wnode X cap) s)
  | [], _, h, _ => h
  | j :: js, s, h, hne => by
    refine ts_nodes_other cap js (s := wnode X cap s j) ?_ (hne.imp id fun h k hk => h k (List.mem_cons_of_mem _ hk))
    unfold wnode
    split
    · exact h
    · split
      · rename_i e he
        refine ts_others hX hP hfx hu j e.node cap _ h fun k hk => ?_
        by_cases hku : uidOf k = some i
        · obtain ⟨e1, e2⟩ := ts_uniq hu h hk hku
          rcases hne with hne | hne
          · exact .inr (e2 ▸ hne)
          · exact absurd (e1 ▸ node_at he) (hne j (by simp))
        · exact .inl hku
      · exact h

/-- What the dispatch has done with the listener after its turn: it called it once, or it was removed. -/
def Turned (P : Prog) (i x : Nat) (L : Lis Hd) (X : Env1) (c : Bool) (h : Hd) (s : DS) : Prop :=
  (∃ p, TS P i x L [selfObs X x c h p] False s) ∨ TS P i x L [] True s

/-- The entry of `L`, in its phase. -/
theorem ts_node_self {t : String} {c : Bool} {h : Hd} (hl : L = .managed t c h) (ht : X.E.type = t) {j : Nat}
    (hj : (nodesOf X.E.path)[j]? = some x) {s : DS} (hz : TS P i x L [] False s) :
    Turned P i x L X c h (wnode X c s j) := by
  have hC : KeepsCtx X.D := by rw [hX]; exact disp_ctx P n
  have hii : h.uid = i := by rw [hl] at hu; simpa [uidOf] using hu
  obtain ⟨en, he, rfl⟩ : ∃ e, X.E.path[j]? = some e ∧ e.node = x := by simpa [nodesOf] using hj
  unfold wnode
  rw [he]
  split
  · rename_i hs
    refine .inl ⟨false, hz.inv, hz.here, ?_, False.elim⟩
    rcases hz.track with k | k
    · exact .inl k
    · rw [k.1] at hs; cases hs
  · simp only
    have hgone : ∀ {s : DS}, TS P i en.node L [] False s → Gone i s.w → TS P i en.node L [] True s :=
      fun h g => ⟨h.inv, h.here, h.track, fun _ => g⟩
    rcases hz.here with hhere | hg
    · obtain ⟨l1, l2, hs⟩ := List.append_of_mem (mem_own.mp hhere).1
      have hnd := hz.inv.lis.nodup en.node
      have hrL : isRootAny L = false := uid_notRoot.mpr ⟨i, hu⟩
      unfold own at hnd
      rw [hs, List.filter_append, List.filter_cons, hrL] at hnd
      simp only [Bool.not_false, ite_true, List.map_append, List.map_cons] at hnd
      rw [List.nodup_append, List.nodup_cons] at hnd
      obtain ⟨_, ⟨n2, _⟩, n1⟩ := hnd
      have hmem : ∀ (l : List (Lis Hd)) k, k ∈ l → uidOf k = some i →
          some i ∈ (l.filter fun l => !isRootAny l).map uidOf := fun l k hk hku =>
        List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk, by simp [uid_notRoot.mpr ⟨i, hku⟩]⟩, hku⟩
      have h1 : ∀ k ∈ l1, uidOf k ≠ some i := fun k hk hku =>
        n1 _ (hmem l1 k hk hku) _ (List.mem_cons_self ..) hu.symm
      have h2 : ∀ k ∈ l2, uidOf k ≠ some i := fun k hk hku => n2 (hu ▸ hmem l2 k hk hku)
      rw [hs, List.foldl_append, List.foldl_cons]
      have hb := ts_others hX hP hfx hu j en.node c l1 hz (fun k hk => .inl (h1 k hk))
      generalize l1.foldl (winvoke X j en.node c) s = s1 at hb
      rcases hb.here with hh | hg
      · -- it is still there at its turn
        obtain ⟨k1, k2⟩ := closed_invoke (here_closed P (x := en.node) hu) hX hP j en.node c L ⟨hb.inv, hb.here⟩
        subst hl
        obtain ⟨p, hp⟩ := track_self hfx hC hii ht j en.node hb.track (mem_own.mp hh).1
        exact .inl ⟨p, ts_others hX hP hfx hu j en.node c l2 ⟨k1, k2, hp, False.elim⟩
          (fun k hk => .inl (h2 k hk))⟩
      · -- an earlier listener removed it
        have he : winvoke X j en.node c s1 L = s1 := by
          rcases winvoke_cases X j en.node c s1 L with ⟨e, _⟩ | ⟨_, _, hpr, _⟩
          · exact e
          · exact absurd hu (hg.2 _ _ (present_iff.mp hpr))
        rw [he]
        exact .inr (ts_others hX hP hfx hu j en.node c l2 (hgone hb hg) (fun k hk => .inl (h2 k hk)))
    · exact .inr (ts_others hX hP hfx hu j en.node c _ (hgone hz hg) (fun k hk => .inl (hg.2 _ k hk)))

theorem turned_other {c : Bool} {h : Hd} (cap : Bool) (js : List Nat) {s : DS} (hs : Turned P i x L X c h s)
    (hne : forPhase X.E.type cap L = false ∨ ∀ j ∈ js, (nodesOf X.E.path)[j]? ≠ some x) :
    Turned P i x L X c h (js.foldl (wnode X cap) s) :=
  hs.imp (fun ⟨p, h⟩ => ⟨p, ts_nodes_other hX hP hfx hu cap js h hne⟩)
    fun h => ts_nodes_other hX hP hfx hu cap js h hne

theorem ts_nodes_self {t : String} {c : Bool} {h : Hd} (hl : L = .managed t c h) (ht : X.E.type = t) {j : Nat}
    (hp : PathOK X.E.path) (hj : (nodesOf X.E.path)[j]? = some x) {js : List Nat} (hjs : j ∈ js)
    (hn : js.Nodup) {s : DS} (hz : TS P i x L [] False s) :
    Turned P i x L X c h (js.foldl (wnode X c) s) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hjs
  rw [List.nodup_append, List.nodup_cons] at hn
  obtain ⟨_, ⟨n2, _⟩, n1⟩ := hn
  have hne : ∀ k, k ≠ j → (nodesOf X.E.path)[k]? ≠ some x := fun k hk e => hk (inj_of hp.nodup e hj)
  rw [List.foldl_append, List.foldl_cons]
  refine turned_other hX hP hfx hu c b ?_ (.inr fun k hk => hne k fun e => n2 (e ▸ hk))
  refine ts_node_self hX hP hfx hu hl ht hj ?_
  exact ts_nodes_other hX hP hfx hu c a hz (.inr fun k hk => hne k (n1 k hk j (by simp)))

end

/-- **A handler added with `on` is called when an event of its type is dispatched, whatever the functions
    that are called before it do** (lib.events.on.listener). As `on_called`, but the functions may also add
    listeners, remove other ones, abort signals, dispatch events, and throw. One of three things holds of
    the dispatch `r`:

    * a function that it called stops propagation, or a delegated handler that it called throws
      (`Blocked`; `on_stop`, `on_stop_only` and `on_stop_excepted` are about these dispatches);
    * the listener was removed, and is not called: no target has it after the dispatch;
    * the handler is called exactly once, with the target as the this value, the event as its only argument,
      and no active reaction and no active effect. -/
theorem on_called_exact {P : Prog} {w : W} (h : WReach P w) (n : Nat) (e : Ev) {x : Nat} {c : Bool} {hd : Hd}
    (hL : .managed e.type c hd ∈ (w.doc.nd x).listeners) {j : Nat}
    (hj : (nodesOf (Pkg12Events01.eventPath w.doc e.composed e.target))[j]? = some x)
    (hp : c = true ∨ j ∈ bubbleEntries (Pkg12Events01.eventPath w.doc e.composed e.target) e.bubbles) :
    ∃ r, (disp P (n + 1) e w).done.getLast? = some r ∧ r.ev = w.evs ∧ r.e = e ∧
      (Blocked P r.own ∨
        (callsOf hd.uid r.own = [] ∧ Gone hd.uid (disp P (n + 1) e w)) ∨
        ∃ o, callsOf hd.uid r.own = [o] ∧ o.call.h = hd ∧ o.this = x ∧ o.args = [r.ev] ∧
          o.reaction = false ∧ o.effect = false) := by
  have hinv := reach_inv h
  have hi := hinv.lis
  obtain ⟨h1, _, _⟩ := disp_done hinv n e
  refine ⟨_, by rw [h1, List.getLast?_append]; rfl, rfl, rfl, ?_⟩
  let X := envOf (disp P n) P e w
  let L : Lis Hd := .managed e.type c hd
  have hpath : PathOK X.E.path := eventPath_ok hi.doc e.composed e.target
  have hLo : L ∈ own w.doc x := mem_own.mpr ⟨hL, rfl⟩
  have h0 : TS P hd.uid x L [] False (startOf w) :=
    ⟨(inv_closed P).start w hinv, .inl hLo, .inr ⟨rfl, rfl, rfl, by simp⟩, False.elim⟩
  have hcn : (List.range X.E.path.length).reverse.Nodup := (List.reverse_perm _).nodup_iff.mpr List.nodup_range
  have hbn : (bubbleEntries X.E.path e.bubbles).Nodup := List.nodup_range.sublist List.filter_sublist
  have key : Turned P hd.uid x L X c hd (wrun X e.bubbles w) := by
    unfold wrun wcapture
    cases c with
    | true =>
      refine turned_other (X := X) rfl rfl rfl rfl false _ ?_ (.inl (by simp [forPhase, L]))
      refine ts_nodes_self (X := X) rfl rfl rfl rfl rfl rfl hpath hj ?_ hcn h0
      have : j < (nodesOf X.E.path).length := (List.getElem?_eq_some_iff.mp hj).1
      simpa [nodesOf] using this
    | false =>
      refine ts_nodes_self (X := X) rfl rfl rfl rfl rfl rfl hpath hj (hp.resolve_left (by simp)) hbn ?_
      exact ts_nodes_other (X := X) rfl rfl rfl rfl true _ h0 (.inl (by simp [forPhase]))
  rcases key with ⟨p, hk⟩ | hk
  · rcases hk.track with k | k
    · exact .inl k
    · exact .inr (.inr ⟨_, k.2.2.1, rfl, rfl, rfl, rfl, rfl⟩)
  · rcases hk.track with k | k
    · exact .inl k
    · exact .inr (.inl ⟨k.2.2.1, hk.gone trivial⟩)

/-! ## lib.events.on.order: the delegated handlers are called -/

/-- **When a bubble-phase managed listener `c` of a node N is called and propagation was not stopped before,
    the delegated handler of every node between the event target and N that N sees was called**
    (event.delegate.managed-boundary), for a new event. N is not the global document or the Window. -/
theorem managed_after_inner {V : Type} (E : Env V) (h : PathOK E.path) (bubbles : Bool) {p q : List (Call V)}
    {c : Call V} (hlog : (Pkg12Events01.dispatch E bubbles {}).log = p ++ c :: q) (hm : isMan c)
    (hb : isGlobal c.at_ = false) (hns : p.any (stopsB E.fx) = false) {i k x : Nat}
    (hi : (nodesOf E.path)[i]? = some c.at_) (hck : cstart E.path i ≤ k) (hki : k < i)
    (hk : (nodesOf E.path)[k]? = some x) (hx : Runs E x) : Called p x := by
  obtain ⟨j, l1, l2, R, hinv, hp, _, _, _, _⟩ := Pkg12Events02.managed_call E h hlog hm.1 hm.2
  obtain rfl := inj_of h.nodup hi hinv.entry
  have hfl := (Pkg12Events02.reached_stopper E h bubbles {} hinv.entry l1).1.1
  have hst : (Pkg12Events02.reached E bubbles {} i c.at_ l1).stop = false := by
    rw [hp, List.any_append, Bool.or_eq_false_iff] at hns
    rw [hfl]; exact hns.1
  by_cases hf : ∃ l ∈ l1, isBoundary E.type l
  · rw [hp]
    exact (Pkg12Events02.managed_later_done E h hinv hf hb hst k x hck hki hk hx).append R
  · obtain ⟨k0, post, _, _, hd, _, hdone, _⟩ := Pkg12Events02.managed_first E h hinv
      (fun l hl hb => hf ⟨l, hl, hb⟩)
    rcases Nat.lt_or_ge k k0 with hlt | hge
    · rw [hp]; exact (hdone hb k x hck hlt hk hx).append R
    · simp only [hst] at hd
      rw [hlog, hp, List.append_assoc, List.append_assoc] at hd
      have hd := List.append_cancel_left hd
      rw [List.append_assoc] at hd
      have hdel : ∀ d ∈ Pkg12Events02.walkCalls E (tgtAt E.path i) c.at_ false (seg E.path k0 i),
          d.kind = .delegated := fun d hd => (Pkg12Events02.mem_walkCalls hd).2.1
      -- the delegated calls of the listener are among those before `c`
      have hsub : ∃ a, R = Pkg12Events02.walkCalls E (tgtAt E.path i) c.at_ false (seg E.path k0 i) ++ a := by
        rcases List.append_eq_append_iff.mp hd with ⟨a, e1, e2⟩ | ⟨a, e1, _⟩
        · cases a with
          | nil => exact ⟨[], by simpa using e1.symm⟩
          | cons y a =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at e2
            have := hdel c (by rw [e1, e2.1]; simp)
            rw [hm.1] at this; cases this
        · exact ⟨a, e1⟩
      obtain ⟨a, ha⟩ := hsub
      have hstop : (Pkg12Events02.walkCalls E (tgtAt E.path i) c.at_ false (seg E.path k0 i)).any (stopsB E.fx) =
          false := by
        rw [hp, ha, List.any_append, List.any_append] at hns
        simp only [Bool.or_eq_false_iff] at hns
        exact hns.2.1
      -- so they are all of them
      have hall : ∀ (l : List (Call V)), (Pkg12Events02.upTo (stopsB E.fx) l).any (stopsB E.fx) = false →
          Pkg12Events02.upTo (stopsB E.fx) l = l := by
        intro l
        induction l with
        | nil => exact fun _ => rfl
        | cons y l ih =>
          intro hl
          unfold Pkg12Events02.upTo at hl ⊢
          split at hl
          · rename_i hy; simp [hy] at hl
          · rename_i hy
            simp only [List.any_cons, Bool.or_eq_false_iff] at hl
            rw [ite_eq_right hy, ih hl.2]
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hx.1
      have hmem : (⟨g, x, c.at_, .delegated, false⟩ : Call V) ∈
          Pkg12Events02.walkCalls E (tgtAt E.path i) c.at_ false (seg E.path k0 i) := by
        unfold Pkg12Events02.walkCalls at hstop ⊢
        simp only [Bool.false_eq_true, ite_false] at hstop ⊢
        rw [hall _ hstop]
        refine List.mem_flatMap.mpr ⟨x, mem_seg.mpr ⟨k, hge, hki, hk⟩, ?_⟩
        unfold Pkg12Events02.delCall
        rw [hg]
        have : (some x == tgtAt E.path i || !(E.nd x).disabled) = true := by
          rcases hx.2 with h1 | h1
          · simp [h1]
          · have hil : i < E.path.length := by simpa [nodesOf] using (List.getElem?_eq_some_iff.mp hi).1
            simp [h1 i hil]
        simp [this]
      unfold Called dn dcalls
      refine List.mem_map.mpr ⟨⟨g, x, c.at_, .delegated, false⟩, List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [hp, ha]; exact List.mem_append_right _ (List.mem_append_left _ hmem)

/-- **The delegated handlers of the nodes between the event target and the target of a bubble-phase listener
    added with `on` have been called when it is called** (lib.events.on.order); `on_order` says that none of
    them is called later. `r` is the dispatch of `e`, `m` the call of the listener, of a node at the position
    `i` of the path, and `x` a node at a position `k` before it that has a delegated handler for the type and
    is not disabled, or is the event target (`Runs`); a listener of the node sees `x`
    (`cstart`: no closed shadow root is between them). Propagation was not stopped before `m`; the
    global document and the Window are excepted (event.delegate.nested-roots). -/
theorem on_order_called {P : Prog} {w : W} (h : WReach P w) (n : Nat) (e : Ev) {r : Disp}
    (hr : (disp P (n + 1) e w).done.getLast? = some r) {p q : List Obs} {m : Obs} (hown : r.own = p ++ m :: q)
    (hm : m.call.kind = .managed) (hc : m.call.h.opts.capture = false) (hb : isGlobal m.this = false)
    (hns : ∀ o ∈ p, stops P o = false) {i k x : Nat} (hi : r.nodes[i]? = some m.this)
    (hck : cstart r.path i ≤ k) (hki : k < i) (hk : r.nodes[k]? = some x)
    (hx : Runs (w.doc.env (fxOf P) e.type e.composed e.target) x) :
    ∃ d ∈ p, d.call.kind = .delegated ∧ d.this = x := by
  have hinv := reach_inv h
  obtain ⟨h1, _, h3⟩ := disp_done hinv n e
  rw [h1, List.getLast?_append] at hr
  simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hr
  subst hr
  simp only at hown h3 hi hk hck
  have hom := h3 m (by simp only [hown]; simp)
  have hmt : m.this = m.call.at_ := by rw [hom.this, hom.own (by rw [hm]; simp)]
  let X := envOf (disp P n) P e w
  have hpath : PathOK X.E.path := eventPath_ok hinv.lis.doc e.composed e.target
  obtain ⟨ls, hl⟩ := run_static X hpath e.bubbles w
  have hok := wrun_ownOK (X := X) (disp_ctx P n) (fun e w => (disp_grow P n e w).trace) e.bubbles w
  have hlog : (Pkg12Events01.dispatch (withLis X.E ls) e.bubbles {}).log =
      p.map (·.call) ++ m.call :: q.map (·.call) := by
    rw [← hl, ← hok.log]
    show List.map _ (wrun (envOf (disp P n) P e w) e.bubbles w).own = _
    rw [hown, List.map_append, List.map_cons]
  have := managed_after_inner (withLis X.E ls) hpath e.bubbles hlog
    ⟨hm, by rw [(hom.reg hm).2]; exact hc⟩ (by rw [← hmt]; exact hb) ?_ (i := i) (k := k) (x := x)
    (by rw [← hmt]; exact hi) hck hki hk hx
  · unfold Called dn dcalls at this
    obtain ⟨d, hd, hdx⟩ := List.mem_map.mp this
    obtain ⟨hd, hdk⟩ := List.mem_filter.mp hd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hd
    exact ⟨o, ho, by simpa using hdk, by
      rw [(h3 o (by simp only [hown]; simp [ho])).this]; exact hdx⟩
  · rw [List.any_eq_false]
    intro d hd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hd
    have := hns o ho
    simp only [Bool.not_eq_true]
    exact this

end SvelteRender.Pkg21StdlibMotion13
