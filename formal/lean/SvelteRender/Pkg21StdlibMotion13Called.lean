/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: a listener that a target has when an event is
  dispatched is called once (`listener_called`, lib.events.on.listener), unless a function that was called
  earlier in the dispatch prevents it: one that stops propagation or throws, or that runs other code than
  reading signals (`disturbs`).
-/
import SvelteRender.Pkg21StdlibMotion13Inv

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01
open SvelteRender.Pkg12Events02 (ddel_stoppedAt)

/-- Whether a statement only reads a signal. -/
def isGet : Act → Bool
  | .get _ => true
  | _ => false

/-- Whether a function of user code can prevent that a later listener is called: it stops propagation or
    throws, or it contains a statement that is not a read. (Statements that add listeners are counted too,
    although they remove none.) -/
def disturbs (P : Prog) (u : Nat) : Bool :=
  (P.fx u).stop || (P.fx u).imm || (P.fx u).throws || (P.body u).any fun a => !isGet a

theorem acts_gets {D : Ev → W → W} : ∀ (as : List Act) (w : W), (as.any fun a => !isGet a) = false →
    (acts D as w).doc = w.doc
  | [], _, _ => rfl
  | a :: as, w, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    cases a <;> simp [isGet] at h
    exact acts_gets as (getSig w _) (by simpa [isGet] using h)

/-- A function that disturbs was called in the dispatch. -/
def Disturbed (P : Prog) (s : DS) : Prop := ∃ o ∈ s.own, disturbs P o.call.h.fn = true

/-- A dispatch in which no function disturbs: the flags are not set, the calls of the listener `i` are
    `cs`, the targets have no listeners that they did not have in `w0`, and, if `live`, `x` still has the
    listener `L`. -/
structure Calm (w0 : W) (i x : Nat) (L : Lis Hd) (cs : Obs → Prop) (n : Nat) (live : Bool) (s : DS) : Prop where
  stop : s.base.stop = false
  imm : s.base.imm = false
  threw : s.base.threw = false
  count : (callsOf i s.own).length = n
  calls : ∀ o ∈ callsOf i s.own, cs o
  sub : ∀ y, (own s.w.doc y).Sublist (own w0.doc y)
  live : live = true → L ∈ own s.w.doc x

/-- The state is disturbed or calm. -/
def Z (P : Prog) (w0 : W) (i x : Nat) (L : Lis Hd) (cs : Obs → Prop) (n : Nat) (live : Bool) (s : DS) : Prop :=
  Disturbed P s ∨ Calm w0 i x L cs n live s

section

variable {P : Prog} {w0 : W} {i x : Nat} {L : Lis Hd} {cs : Obs → Prop} {n : Nat} {live : Bool}

theorem z_slack : Slack (Z P w0 i x L cs n live) where
  ctx s a e h := h.imp id fun h => ⟨h.stop, h.imm, h.threw, h.count, h.calls, h.sub, h.live⟩
  slot s a st t ht h := h.imp id fun h => by
    refine ⟨h.stop, h.imm, ?_, h.count, h.calls, h.sub, h.live⟩
    cases t with
    | false => rfl
    | true => exact absurd (ht rfl) (by rw [h.threw]; simp)

/-- A call of a function that is not a call of the listener `i`, or that is an expected one. -/
theorem z_call {X : Env1} (hX : X.P = P) (hfx : X.E.fx = fxOf P) {p : Bool} {t : Nat} {a : List Nat}
    {c : Call Hd} {s : DS} {m : Nat} (h : Z P w0 i x L cs n live s)
    (hc : (c.kind = .delegated ∨ c.h.uid ≠ i) ∧ m = n ∨ (c.kind ≠ .delegated ∧ c.h.uid = i ∧ m = n + 1 ∧
      cs ⟨X.ev, X.E.type, c, t, a, s.w.act.isSome, s.w.aeff, p⟩)) :
    Z P w0 i x L cs m live (userCall X p t a c s) := by
  rcases h with h | h
  · obtain ⟨o, ho, hd⟩ := h
    exact .inl ⟨o, List.mem_append_left _ ho, hd⟩
  · cases hd : disturbs P c.h.fn with
    | true => exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), hd⟩
    | false =>
      simp only [disturbs, Bool.or_eq_false_iff] at hd
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
      have hdoc : (userCall X p t a c s).w.doc = s.w.doc := by
        simp only [userCall, hX]; exact acts_gets _ _ h4
      have hown : ∀ q, q ∈ callsOf i (userCall X p t a c s).own ↔ q ∈ callsOf i s.own ∨
          (q = ⟨X.ev, X.E.type, c, t, a, s.w.act.isSome, s.w.aeff, p⟩ ∧ c.kind ≠ .delegated ∧ c.h.uid = i) := by
        intro q
        simp only [mem_callsOf, userCall, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h | rfl, b⟩
          · exact .inl ⟨h, b⟩
          · exact .inr ⟨rfl, b⟩
        · rintro (⟨h, b⟩ | ⟨rfl, b⟩)
          · exact ⟨.inl h, b⟩
          · exact ⟨.inr rfl, b⟩
      refine .inr ⟨by simp [userCall, call, h.stop, hfx, fxOf, h1, h2], by simp [userCall, call, h.imm, hfx, fxOf, h2],
        by simp [userCall, call, h.threw, hfx, fxOf, h3], ?_, fun q hq => ?_, by rw [hdoc]; exact h.sub,
        by rw [hdoc]; exact h.live⟩
      · have hc' := h.count
        simp only [callsOf] at hc'
        simp only [callsOf, userCall, List.filter_append, List.length_append, hc']
        rcases hc with ⟨hk | hk, rfl⟩ | ⟨hk, hu, rfl, _⟩
        · simp [hk]
        · simp [hk]
        · simp [hk, hu]
      · rcases (hown q).mp hq with hq | ⟨rfl, hk, hu⟩
        · exact h.calls q hq
        · rcases hc with ⟨hc | hc, _⟩ | ⟨_, _, _, hc⟩
          · exact absurd hc hk
          · exact absurd hu hc
          · exact hc

variable {X : Env1} (hX : X.P = P) (hfx : X.E.fx = fxOf P) (hC : KeepsCtx X.D)
include hX hfx hC

/-- DispatchDelegated calls no listener. -/
theorem z_ddel (p : Bool) (j b : Nat) {s : DS} (h : Z P w0 i x L cs n live s) :
    Z P w0 i x L cs n live (wddel X p j b s) :=
  wddel_ind z_slack hC (fun _ _ _ _ _ hq => z_call hX hfx hq (.inl ⟨.inl rfl, rfl⟩)) j s h

omit hX hfx in
/-- A dispatch stays disturbed. -/
theorem disturbed_invoke (j b : Nat) (cap : Bool) (k : Lis Hd) {s : DS} (h : Disturbed P s) :
    Disturbed P (winvoke X j b cap s k) := by
  have hc : ∀ (p : Bool) t a c s, Disturbed P s → Disturbed P (userCall X p t a c s) :=
    fun _ _ _ _ _ ⟨o, ho, hd⟩ => ⟨o, List.mem_append_left _ ho, hd⟩
  exact winvoke_ind (T := fun _ _ => True) ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩ hC (rel_true X) j cap k
    ⟨fun _ _ _ _ _ hq => hc _ _ _ _ _ hq, fun _ _ hq => hq, fun _ _ _ _ _ _ _ hq _ _ _ _ => hc _ _ _ _ _ hq⟩ s h

omit hX hfx in
theorem disturbed_fold (j b : Nat) (cap : Bool) : ∀ (ks : List (Lis Hd)) {s : DS}, Disturbed P s →
    Disturbed P (ks.foldl (winvoke X j b cap) s)
  | [], _, h => h
  | k :: ks, _, h => disturbed_fold j b cap ks (disturbed_invoke hC j b cap k h)

variable (hu : uidOf L = some i)
include hu

/-- Another listener, or a listener in the other phase. -/
theorem z_other (j b : Nat) (cap : Bool) (k : Lis Hd) {s : DS} (h : Z P w0 i x L cs n live s)
    (hk : uidOf k ≠ some i ∨ forPhase X.E.type cap k = false) :
    Z P w0 i x L cs n live (winvoke X j b cap s k) := by
  rcases hk with hk | hk
  · refine winvoke_ind (T := fun _ _ => True) z_slack hC (rel_true X) j cap k ⟨?_, ?_, ?_⟩ s h
    · exact fun _ _ _ _ _ hq => z_call hX hfx hq (.inl ⟨.inl rfl, rfl⟩)
    · intro s _ hq
      refine hq.imp id fun hq => ?_
      unfold dropOnce
      split
      · refine ⟨hq.stop, hq.imm, hq.threw, hq.count, hq.calls, fun y => ?_, fun hv => ?_⟩
        · simp only [own_drop]; exact List.filter_sublist.trans (hq.sub y)
        · simp only [own_drop, List.mem_filter]
          refine ⟨hq.live hv, ?_⟩
          rw [hu]; simp [Ne.symm hk]
      · exact hq
    · intro _ s c _ _ _ _ hq hok _ _ _
      refine z_call hX hfx hq (.inl ⟨.inr fun e => hk ?_, rfl⟩)
      rw [(ownKind_uid hok).1, e]
  · unfold winvoke
    rw [hk]; simpa using h

/-- The listener itself, at its turn. -/
theorem z_self {t : String} {c : Bool} {h : Hd} (hl : L = .managed t c h) (ht : X.E.type = t) (j : Nat)
    {s : DS} (hz : Z P w0 i x L cs 0 true s)
    (hcs : ∀ r e p, cs ⟨X.ev, X.E.type, ⟨h, x, x, .managed, c⟩, x, [X.ev], r, e, p⟩) :
    Z P w0 i x L cs 1 false (winvoke X j x c s L) := by
  have hii : h.uid = i := by rw [hl] at hu; simpa [uidOf] using hu
  have hdrop : ∀ {s : DS}, Z P w0 i x L cs 0 true s →
      Z P w0 i x L cs 0 false { s with w := dropOnce s.w x L } := fun hq => hq.imp id fun hq => by
    refine ⟨hq.stop, hq.imm, hq.threw, hq.count, hq.calls, fun y => ?_, by simp⟩
    unfold dropOnce
    split
    · simp only [own_drop]; exact List.filter_sublist.trans (hq.sub y)
    · exact hq.sub y
  have hown : ∀ (s : DS) (p : Bool), Z P w0 i x L cs 0 false s →
      Z P w0 i x L cs 1 false (untracked (userCall X p x [X.ev] ⟨h, x, x, .managed, c⟩) s) := fun s p hq =>
    z_slack.ctx _ s.w.act s.w.aeff (z_call hX hfx (z_slack.ctx s none false hq)
      (.inr ⟨by simp, hii, rfl, hcs _ _ _⟩))
  rcases hz with hz | hz
  · exact .inl (disturbed_invoke hC j x c L hz)
  have hph : forPhase X.E.type c L = true := by rw [hl]; simp [forPhase, ht]
  rcases winvoke_cases X j x c s L with ⟨_, h1 | h1 | h1⟩ | ⟨_, _, _, e⟩
  · rw [hz.imm] at h1; cases h1
  · rw [hph] at h1; cases h1
  · rw [present_iff.mpr (mem_own.mp (hz.live rfl)).1] at h1; cases h1
  rw [e]
  have hd := hdrop (.inr hz)
  have hst : ({ s with w := dropOnce s.w x L } : DS).base.stop = false := hz.stop
  generalize ({ s with w := dropOnce s.w x L } : DS) = s1 at hd hst
  subst hl
  simp only [wcallback]
  cases c with
  | true => exact hown s1 _ hd
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    generalize passiveOf X.P x X.E.type (.managed t false h) = p
    have h2 := z_ddel hX hfx hC p j x (z_slack.slot s1 s1.base.handledAt s1.base.stoppedAt false (by simp) hd)
    have hsa : Calm w0 i x (.managed t false h) cs 0 false
        (wddel X p j x { s1 with base := { s1.base with threw := false } }) →
        (wddel X p j x { s1 with base := { s1.base with threw := false } }).base.stoppedAt = none := by
      intro hq
      have h3 := hq.stop
      rw [wddel_base] at h3 ⊢
      rw [ddel_stoppedAt, h3]
      simp [hst]
    rcases h2 with h2 | h2
    · split
      · exact .inl h2
      · exact hown _ p (.inl h2)
    · have h3 := hsa h2
      rw [ite_eq_right (by rw [h2.threw, h3]; simp)]
      exact hown _ p (.inr h2)

/-- The listeners of one target: all but the listener itself keep the state. -/
theorem z_others (j b : Nat) (cap : Bool) : ∀ (ks : List (Lis Hd)) {s : DS}, Z P w0 i x L cs n live s →
    (∀ k ∈ ks, uidOf k ≠ some i ∨ forPhase X.E.type cap k = false) →
    Z P w0 i x L cs n live (ks.foldl (winvoke X j b cap) s)
  | [], _, h, _ => h
  | k :: ks, _, h, hk => z_others j b cap ks (z_other hX hfx hC hu j b cap k h (hk k (by simp)))
      (fun k' h' => hk k' (List.mem_cons_of_mem _ h'))

end

section

variable {P : Prog} {w0 : W} {i x : Nat} {L : Lis Hd} {cs : Obs → Prop} {n : Nat} {live : Bool}
  {X : Env1} (hX : X.P = P) (hfx : X.E.fx = fxOf P) (hC : KeepsCtx X.D) (hu : uidOf L = some i)
  (hi : LInv w0) (hL : L ∈ own w0.doc x)
include hX hfx hC hu hi hL

omit hX hfx hC in
/-- In a calm state a listener of `y` with the identity of `L` is `L`, and `y` is `x`. -/
theorem calm_uniq {s : DS} (h : Calm w0 i x L cs n live s) {y : Nat} {k : Lis Hd}
    (hk : k ∈ (s.w.doc.nd y).listeners) (hku : uidOf k = some i) : y = x ∧ k = L :=
  hi.uniq y x k L ((h.sub y).subset (mem_own.mpr ⟨hk, uid_notRoot.mpr ⟨i, hku⟩⟩)) hL (hku.trans hu.symm)

/-- An entry of the path that is not that of `L` in its phase. -/
theorem z_node_other (cap : Bool) (j : Nat) {s : DS} (h : Z P w0 i x L cs n live s)
    (hne : forPhase X.E.type cap L = false ∨ (nodesOf X.E.path)[j]? ≠ some x) :
    Z P w0 i x L cs n live (wnode X cap s j) := by
  unfold wnode
  split
  · exact h
  · split
    · rename_i e he
      rcases h with h | h
      · exact .inl (disturbed_fold hC j e.node cap _ h)
      · refine z_others hX hfx hC hu j e.node cap _ (.inr h) (fun k hk => ?_)
        by_cases hku : uidOf k = some i
        · obtain ⟨e1, e2⟩ := calm_uniq hu hi hL h hk hku
          rcases hne with hne | hne
          · exact .inr (e2 ▸ hne)
          · exact absurd (e1 ▸ node_at he) hne
        · exact .inl hku
    · exact h

theorem z_nodes_other (cap : Bool) : ∀ (js : List Nat) {s : DS}, Z P w0 i x L cs n live s →
    (forPhase X.E.type cap L = false ∨ ∀ j ∈ js, (nodesOf X.E.path)[j]? ≠ some x) →
    Z P w0 i x L cs n live (js.foldl (wnode X cap) s)
  | [], _, h, _ => h
  | j :: js, _, h, hne => z_nodes_other cap js
      (z_node_other hX hfx hC hu hi hL cap j h (hne.imp id fun h => h j (by simp)))
      (hne.imp id fun h k hk => h k (List.mem_cons_of_mem _ hk))

/-- The entry of the path of `L`, in its phase. -/
theorem z_node_self {t : String} {c : Bool} {h : Hd} (hl : L = .managed t c h) (ht : X.E.type = t) {j : Nat}
    (hj : (nodesOf X.E.path)[j]? = some x) {s : DS} (hz : Z P w0 i x L cs 0 true s)
    (hcs : ∀ r e p, cs ⟨X.ev, X.E.type, ⟨h, x, x, .managed, c⟩, x, [X.ev], r, e, p⟩) :
    Z P w0 i x L cs 1 false (wnode X c s j) := by
  obtain ⟨en, he, rfl⟩ : ∃ e, X.E.path[j]? = some e ∧ e.node = x := by simpa [nodesOf] using hj
  unfold wnode
  rw [he]
  rcases hz with hz | hz
  · split
    · exact .inl hz
    · exact .inl (disturbed_fold hC j en.node c _ hz)
  · rw [hz.stop]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨l1, l2, hs⟩ := List.append_of_mem (mem_own.mp (hz.live rfl)).1
    have hnd := (hi.nodup en.node).sublist ((hz.sub en.node).map uidOf)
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
    refine z_others hX hfx hC hu j en.node c l2 ?_ (fun k hk => .inl (h2 k hk))
    refine z_self hX hfx hC hu hl ht j ?_ hcs
    exact z_others hX hfx hC hu j en.node c l1 (.inr hz) (fun k hk => .inl (h1 k hk))

/-- A phase that contains the entry of `L`. -/
theorem z_nodes_self {t : String} {c : Bool} {h : Hd} (hl : L = .managed t c h) (ht : X.E.type = t) {j : Nat}
    (hp : PathOK X.E.path) (hj : (nodesOf X.E.path)[j]? = some x) {js : List Nat} (hjs : j ∈ js)
    (hn : js.Nodup) {s : DS} (hz : Z P w0 i x L cs 0 true s)
    (hcs : ∀ r e p, cs ⟨X.ev, X.E.type, ⟨h, x, x, .managed, c⟩, x, [X.ev], r, e, p⟩) :
    Z P w0 i x L cs 1 false (js.foldl (wnode X c) s) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hjs
  rw [List.nodup_append, List.nodup_cons] at hn
  obtain ⟨_, ⟨n2, _⟩, n1⟩ := hn
  have hne : ∀ k, k ≠ j → (nodesOf X.E.path)[k]? ≠ some x := fun k hk e => hk (inj_of hp.nodup e hj)
  rw [List.foldl_append, List.foldl_cons]
  refine z_nodes_other hX hfx hC hu hi hL c b ?_ (.inr fun k hk => hne k fun e => n2 (e ▸ hk))
  refine z_node_self hX hfx hC hu hi hL hl ht hj ?_ hcs
  exact z_nodes_other hX hfx hC hu hi hL c a hz (.inr fun k hk => hne k (n1 k hk j (by simp)))

end

/-- **A listener that was added with `on` is called once by a dispatch that comes to its target in its
    phase** (lib.events.on.listener): `L` is a listener of `x` when the event is dispatched, for its type and
    the phase `c`; `x` is on the event path, at `j`, and for a bubble-phase listener the event bubbles or
    `x` is its target (`bubbleEntries`). The handler is called with `x` as the this value and the event as
    its only argument, exactly once; or a function that was called in the dispatch disturbs it. -/
theorem listener_called {P : Prog} {w : W} (hi : LInv w) (n : Nat) (e : Ev) {x : Nat} {c : Bool} {h : Hd}
    (hL : .managed e.type c h ∈ (w.doc.nd x).listeners) {j : Nat}
    (hj : (nodesOf (Pkg12Events01.eventPath w.doc e.composed e.target))[j]? = some x)
    (hp : c = true ∨ j ∈ bubbleEntries (Pkg12Events01.eventPath w.doc e.composed e.target) e.bubbles) :
    let s := wrun (envOf (disp P n) P e w) e.bubbles w
    Disturbed P s ∨ ∃ o, callsOf h.uid s.own = [o] ∧ o.ev = w.evs ∧ o.type = e.type ∧
      o.call = ⟨h, x, x, .managed, c⟩ ∧ o.this = x ∧ o.args = [w.evs] := by
  intro s
  let X := envOf (disp P n) P e w
  let cs : Obs → Prop := fun o => o.ev = w.evs ∧ o.type = e.type ∧ o.call = ⟨h, x, x, .managed, c⟩ ∧
    o.this = x ∧ o.args = [w.evs]
  have hC : KeepsCtx X.D := disp_ctx P n
  have hpath : PathOK X.E.path := eventPath_ok hi.doc e.composed e.target
  have hLo : (.managed e.type c h : Lis Hd) ∈ own w.doc x := mem_own.mpr ⟨hL, rfl⟩
  have h0 : Z P w h.uid x (.managed e.type c h) cs 0 true (startOf w) :=
    .inr ⟨rfl, rfl, rfl, rfl, by simp [startOf, callsOf], fun _ => List.Sublist.refl _, fun _ => hLo⟩
  have hcs : ∀ r e' p, cs ⟨X.ev, X.E.type, ⟨h, x, x, .managed, c⟩, x, [X.ev], r, e', p⟩ :=
    fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hcn : (List.range X.E.path.length).reverse.Nodup := (List.reverse_perm _).nodup_iff.mpr List.nodup_range
  have hbn : (bubbleEntries X.E.path e.bubbles).Nodup := List.nodup_range.sublist List.filter_sublist
  have key : Z P w h.uid x (.managed e.type c h) cs 1 false s := by
    show Z P w h.uid x _ cs 1 false (wrun X e.bubbles w)
    unfold wrun wcapture
    cases c with
    | true =>
      refine z_nodes_other (X := X) rfl rfl hC rfl hi hLo false _ ?_ (.inl (by simp [forPhase]))
      refine z_nodes_self (X := X) rfl rfl hC rfl hi hLo rfl rfl hpath hj ?_ hcn h0 hcs
      have : j < (nodesOf X.E.path).length := (List.getElem?_eq_some_iff.mp hj).1
      simpa [nodesOf] using this
    | false =>
      refine z_nodes_self (X := X) rfl rfl hC rfl hi hLo rfl rfl hpath hj (hp.resolve_left (by simp)) hbn ?_ hcs
      exact z_nodes_other (X := X) rfl rfl hC rfl hi hLo true _ h0 (.inl (by simp [forPhase]))
  refine key.imp id fun hc => ?_
  obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp hc.count
  exact ⟨o, ho, hc.calls o (by rw [ho]; simp)⟩

end SvelteRender.Pkg21StdlibMotion13
