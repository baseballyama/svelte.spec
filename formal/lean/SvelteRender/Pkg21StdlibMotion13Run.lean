/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-13: how the parts of a dispatch change the
  world. `wrun_ind` and `disp_ind` are the induction principles of a dispatch and of nested dispatches;
  `disp_ctx` says that a dispatch keeps ActiveReaction null and ActiveEffect; `Grow` is what every piece
  of user code keeps: a listener that was removed is never called and never comes back.
-/
import SvelteRender.Pkg21StdlibMotion13Static

namespace SvelteRender.Pkg21StdlibMotion13

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

/-! ## ActiveReaction and ActiveEffect -/

/-- `D` keeps ActiveReaction null and does not change ActiveEffect (sec-addmanagedlistener). -/
def KeepsCtx (D : Ev → W → W) : Prop :=
  ∀ e w, (w.act = none → (D e w).act = none) ∧ (D e w).aeff = w.aeff

theorem addEventListener_ctx (w : W) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    (addEventListener w m x t f o).act = w.act ∧ (addEventListener w m x t f o).aeff = w.aeff := by
  unfold addEventListener; simp only; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem on_ctx (w : W) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    (on w x t f o).act = w.act ∧ (on w x t f o).aeff = w.aeff := addEventListener_ctx w true x t f o

theorem off_ctx (w : W) (i : Nat) : (off w i).act = w.act ∧ (off w i).aeff = w.aeff := by
  unfold off; split <;> exact ⟨rfl, rfl⟩

/-- Induction over the statements of user code, for a property that each statement keeps. -/
theorem acts_ind {I : W → Prop} {D : Ev → W → W} (hget : ∀ w s, I w → I (getSig w s))
    (hon : ∀ w x t f o, I w → I (on w x t f o))
    (hlisten : ∀ w x t f o, I w → I (addEventListener w false x t f o))
    (hoff : ∀ w i, I w → I (off w i)) (habort : ∀ w a, I w → I (abort w a))
    (hD : ∀ e w, I w → I (D e w)) : ∀ (as : List Act) (w : W), I w → I (acts D as w)
  | [], _, h => h
  | a :: as, w, h => by
    have ih := acts_ind hget hon hlisten hoff habort hD as
    cases a with
    | get s => exact ih _ (hget w s h)
    | on x t f o => exact ih _ (hon w x t f o h)
    | listen x t f o => exact ih _ (hlisten w x t f o h)
    | off i => exact ih _ (hoff w i h)
    | abort a => exact ih _ (habort w a h)
    | dispatch e => exact ih _ (hD e w h)

theorem acts_ctx {D : Ev → W → W} (hD : KeepsCtx D) (as : List Act) (w : W) :
    (w.act = none → (acts D as w).act = none) ∧ (acts D as w).aeff = w.aeff := by
  refine acts_ind (I := fun w' => (w.act = none → w'.act = none) ∧ w'.aeff = w.aeff)
    (fun w' s h => ⟨fun k => by simp [getSig, h.1 k], h.2⟩)
    (fun w' x t f o h => ⟨fun k => (on_ctx w' x t f o).1.trans (h.1 k), (on_ctx w' x t f o).2.trans h.2⟩)
    (fun w' x t f o h => ⟨fun k => (addEventListener_ctx w' false x t f o).1.trans (h.1 k),
      (addEventListener_ctx w' false x t f o).2.trans h.2⟩)
    (fun w' i h => ⟨fun k => (off_ctx w' i).1.trans (h.1 k), (off_ctx w' i).2.trans h.2⟩)
    (fun w' a h => h)
    (fun e w' h => ⟨fun k => (hD e w').1 (h.1 k), (hD e w').2.trans h.2⟩) as w ⟨id, rfl⟩

/-- There is no active reaction and no active effect. -/
def NoCtx (w : W) : Prop := w.act = none ∧ w.aeff = false

theorem userCall_ctx {X : Env1} (hD : KeepsCtx X.D) (p : Bool) (t : Nat) (a : List Nat) (c : Call Hd)
    (s : DS) : (s.w.act = none → (userCall X p t a c s).w.act = none) ∧
      (userCall X p t a c s).w.aeff = s.w.aeff :=
  acts_ctx hD (X.P.body c.h.fn)
    { s.w with trace := s.w.trace ++ [⟨X.ev, X.E.type, c, t, a, s.w.act.isSome, s.w.aeff, p⟩] }

theorem userCall_noctx {X : Env1} (hD : KeepsCtx X.D) {p : Bool} {t : Nat} {a : List Nat} {c : Call Hd}
    {s : DS} (h : NoCtx s.w) : NoCtx (userCall X p t a c s).w :=
  ⟨(userCall_ctx hD p t a c s).1 h.1, (userCall_ctx hD p t a c s).2.trans h.2⟩

/-! ## Induction over a dispatch -/

/-- What a property `Q` of the state of a dispatch needs to be kept by everything but the listeners:
    changes of ActiveReaction and ActiveEffect, and of the slots of the event, after which the record of a
    throw may be empty (sec-dispatchdelegated). -/
structure Slack (Q : DS → Prop) : Prop where
  ctx : ∀ s a e, Q s → Q { s with w := { s.w with act := a, aeff := e } }
  slot : ∀ (s : DS) (h st : Option Nat) (t : Bool), (t = true → s.base.threw = true) → Q s →
    Q { s with base := { s.base with handledAt := h, stoppedAt := st, threw := t } }

theorem untracked_ind {Q : DS → Prop} (hs : Slack Q) {f : DS → DS} {s : DS}
    (hf : ∀ s, NoCtx s.w → Q s → Q (f s)) (h : Q s) : Q (untracked f s) :=
  hs.ctx _ _ _ (hf _ ⟨rfl, rfl⟩ (hs.ctx _ _ _ h))

/-- A property is kept by the calls of delegated handlers that a listener of the target `b`, passive or not
    (`p`), makes (sec-dispatchdelegated step 13.b): without an active reaction and an active effect. -/
def DelStep (X : Env1) (p : Bool) (b : Nat) (Q : DS → Prop) : Prop :=
  ∀ s x h, X.E.deleg x = some h → NoCtx s.w → Q s →
    Q (userCall X p x [X.ev] ⟨h, x, b, .delegated, false⟩ s)

theorem wwalk_ind {Q : DS → Prop} {X : Env1} (hD : KeepsCtx X.D) {p : Bool} {b : Nat} (tgt : Option Nat)
    (hd : DelStep X p b Q) : ∀ (xs : List Nat) (s : DS), NoCtx s.w → Q s → Q (wwalk X p tgt b xs s)
  | [], _, _, h => h
  | x :: xs, s, hn, h => by
    have key : NoCtx (wdstep X p tgt b x s).w ∧ Q (wdstep X p tgt b x s) := by
      unfold wdstep
      cases hx : X.E.deleg x with
      | none => exact ⟨hn, h⟩
      | some g =>
        simp only
        split
        · exact ⟨userCall_noctx hD hn, hd s x g hx hn h⟩
        · exact ⟨hn, h⟩
    unfold wwalk
    split
    · exact h
    · split
      · exact key.2
      · exact wwalk_ind hD tgt hd xs _ key.1 key.2

theorem wddel_ind {Q : DS → Prop} (hs : Slack Q) {X : Env1} (hD : KeepsCtx X.D) {p : Bool} {b : Nat}
    (hd : DelStep X p b Q) (j : Nat) (s : DS) (h : Q s) : Q (wddel X p j b s) := by
  have hgo : ∀ tgt cp was s i, Q s → Q (wdgo X p tgt cp b was s i) := by
    intro tgt cp was s i h
    unfold wdgo
    split
    · exact h
    · exact hs.slot _ _ _ _ id (untracked_ind hs (fun s hn hq => wwalk_ind hD tgt hd _ s hn hq) h)
  have h0 : Q (if s.base.stop then s else { s with base := { s.base with stoppedAt := none } }) := by
    split
    · exact h
    · exact hs.slot s s.base.handledAt none s.base.threw id h
  unfold wddel
  split
  · exact h
  · cases hh : s.base.handledAt with
    | none => simp only; exact hgo _ _ _ _ _ h0
    | some a =>
      simp only
      split
      · exact hs.slot _ (some b) _ _ id h0
      · split
        · exact h0
        · exact hgo _ _ _ _ _ h0

/-- The kind of the call that a listener's own handler makes. -/
def OwnKind (w : W) (l : Lis Hd) (c : Call Hd) : Prop :=
  (c.kind = .native ∧ ∃ t, l = .native t c.capture c.h) ∨
    (c.kind = .managed ∧ (∃ t, l = .managed t c.capture c.h) ∧ NoCtx w)

/-- What a property `Q` of the state of a dispatch needs to be kept by the listener `l` of the target `b`:
    by its delegated calls, by its removal when it has the option `once`, and by the call of its own
    handler. Between its removal and that call the world changed by `T`. -/
structure LisStep (X : Env1) (b : Nat) (l : Lis Hd) (T : W → W → Prop) (Q : DS → Prop) : Prop where
  del : DelStep X (passiveOf X.P b X.E.type l) b Q
  once : ∀ s, present s.w b l = true → Q s → Q { s with w := dropOnce s.w b l }
  own : ∀ s0 s c, present s0.w b l = true → Q s0 → s0.base.imm = false → T (dropOnce s0.w b l) s.w → Q s →
    OwnKind s.w l c → c.node = b → c.at_ = b → forPhase X.E.type c.capture l = true →
    Q (userCall X (passiveOf X.P b X.E.type l) b [X.ev] c s)

/-- A relation of worlds that DispatchDelegated satisfies. -/
structure Rel (X : Env1) (T : W → W → Prop) : Prop where
  refl : ∀ w, T w w
  ctx : ∀ w w1 a e, T w w1 → T w { w1 with act := a, aeff := e }
  del : ∀ p j b s, T s.w (wddel X p j b s).w

theorem winvoke_ind {Q : DS → Prop} (hs : Slack Q) {X : Env1} (hD : KeepsCtx X.D) {T : W → W → Prop}
    (hT : Rel X T) {b : Nat} (j : Nat) (cap : Bool) (l : Lis Hd) (hl : LisStep X b l T Q) (s : DS)
    (h : Q s) : Q (winvoke X j b cap s l) := by
  rcases winvoke_cases X j b cap s l with ⟨e, _⟩ | ⟨hi, hp, hpr, e⟩
  · rw [e]; exact h
  · rw [e]
    have h1 := hl.once s hpr h
    generalize hs1 : ({ s with w := dropOnce s.w b l } : DS) = s1 at h1
    have hw1 : s1.w = dropOnce s.w b l := by rw [← hs1]
    cases l with
    | root t => exact wddel_ind hs hD hl.del j s1 h1
    | native t c g =>
      have hc : c = cap := by simp only [forPhase, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.2
      subst hc
      exact hl.own s s1 ⟨g, b, b, .native, c⟩ hpr h hi (by rw [hw1]; exact hT.refl _) h1
        (.inl ⟨rfl, t, rfl⟩) rfl rfl hp
    | managed t c g =>
      have hc : c = cap := by simp only [forPhase, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.2
      subst hc
      have hown : ∀ s2, T s1.w s2.w → Q s2 →
          Q (untracked (userCall X (passiveOf X.P b X.E.type (.managed t c g)) b [X.ev]
            ⟨g, b, b, .managed, c⟩) s2) := by
        intro s2 ht hq
        refine hs.ctx _ _ _ (hl.own s _ ⟨g, b, b, .managed, c⟩ hpr h hi ?_ (hs.ctx _ _ _ hq)
          (.inr ⟨rfl, ⟨t, rfl⟩, rfl, rfl⟩) rfl rfl hp)
        rw [← hw1]; exact hT.ctx _ _ _ _ ht
      simp only [wcallback]
      split
      · exact hown s1 (hT.refl _) h1
      · have h2 : Q (wddel X (passiveOf X.P b X.E.type (.managed t c g)) j b
            { s1 with base := { s1.base with threw := false } }) :=
          wddel_ind hs hD hl.del j _ (hs.slot s1 _ _ false (by simp) h1)
        split
        · exact h2
        · exact hown _ (hT.del _ j b { s1 with base := { s1.base with threw := false } }) h2

theorem foldInvoke_ind {Q : DS → Prop} (hs : Slack Q) {X : Env1} (hD : KeepsCtx X.D) {T : W → W → Prop}
    (hT : Rel X T) {b : Nat} (j : Nat) (cap : Bool) : ∀ (ls : List (Lis Hd)),
      (∀ l ∈ ls, LisStep X b l T Q) → ∀ (s : DS), Q s → Q (ls.foldl (winvoke X j b cap) s)
  | [], _, _, h => h
  | l :: ls, hl, s, h => foldInvoke_ind hs hD hT j cap ls (fun k hk => hl k (List.mem_cons_of_mem _ hk)) _
      (winvoke_ind hs hD hT j cap l (hl l (by simp)) s h)

theorem wnode_ind {Q : DS → Prop} (hs : Slack Q) {X : Env1} (hD : KeepsCtx X.D) {T : W → W → Prop}
    (hT : Rel X T) (hl : ∀ b l, LisStep X b l T Q) (cap : Bool) (s : DS) (j : Nat) (h : Q s) :
    Q (wnode X cap s j) := by
  unfold wnode
  split
  · exact h
  · split
    · exact foldInvoke_ind hs hD hT j cap _ (fun l _ => hl _ l) s h
    · exact h

theorem wnodes_ind {Q : DS → Prop} (hs : Slack Q) {X : Env1} (hD : KeepsCtx X.D) {T : W → W → Prop}
    (hT : Rel X T) (hl : ∀ b l, LisStep X b l T Q) (cap : Bool) : ∀ (js : List Nat) (s : DS), Q s →
      Q (js.foldl (wnode X cap) s)
  | [], _, h => h
  | j :: js, s, h => wnodes_ind hs hD hT hl cap js _ (wnode_ind hs hD hT hl cap s j h)

/-- **Induction over a dispatch** (`wrun`). -/
theorem wrun_ind {Q : DS → Prop} (hs : Slack Q) {X : Env1} (hD : KeepsCtx X.D) {T : W → W → Prop}
    (hT : Rel X T) (hl : ∀ b l, LisStep X b l T Q) (bubbles : Bool) (w : W) (h : Q (startOf w)) :
    Q (wrun X bubbles w) :=
  wnodes_ind hs hD hT hl false _ _ (wnodes_ind hs hD hT hl true _ _ h)

/-! ## A dispatch and ActiveReaction -/

theorem rel_true (X : Env1) : Rel X fun _ _ => True := ⟨fun _ => trivial, fun _ _ _ _ _ => trivial,
  fun _ _ _ _ => trivial⟩

theorem dropOnce_ctx (w : W) (b : Nat) (l : Lis Hd) :
    (dropOnce w b l).act = w.act ∧ (dropOnce w b l).aeff = w.aeff := by
  unfold dropOnce; split <;> exact ⟨rfl, rfl⟩

theorem wdgo_ctx (X : Env1) (p : Bool) (tgt : Option Nat) (cp : List Nat) (b : Nat) (was : Bool) (s : DS)
    (i : Nat) : (wdgo X p tgt cp b was s i).w.act = s.w.act ∧ (wdgo X p tgt cp b was s i).w.aeff = s.w.aeff := by
  unfold wdgo; split <;> exact ⟨rfl, rfl⟩

/-- DispatchDelegated restores ActiveReaction, with the reads that it had recorded, and ActiveEffect
    (sec-dispatchdelegated step 14). -/
theorem wddel_ctx (X : Env1) (p : Bool) (j b : Nat) (s : DS) :
    (wddel X p j b s).w.act = s.w.act ∧ (wddel X p j b s).w.aeff = s.w.aeff := by
  have h0 : (if s.base.stop then s else { s with base := { s.base with stoppedAt := none } }).w = s.w := by
    split <;> rfl
  unfold wddel
  split
  · exact ⟨rfl, rfl⟩
  · cases s.base.handledAt with
    | none => simp only; have := wdgo_ctx X p (tgtAt X.E.path j) (composedPath X.E.path j) b s.base.stop
                (if s.base.stop then s else { s with base := { s.base with stoppedAt := none } }) 0
              rw [h0] at this; exact this
    | some a =>
      simp only
      split
      · exact ⟨by rw [h0], by rw [h0]⟩
      · split
        · exact ⟨by rw [h0], by rw [h0]⟩
        · have := wdgo_ctx X p (tgtAt X.E.path j) (composedPath X.E.path j) b s.base.stop
                (if s.base.stop then s else { s with base := { s.base with stoppedAt := none } })
                (startIndex (composedPath X.E.path j) b a)
          rw [h0] at this; exact this

/-- **A managed or delegation listener leaves ActiveReaction, with exactly the reads that it had recorded,
    and ActiveEffect as they were** (lib.events.on.untracked), whatever its handler and the delegated
    handlers that it runs do. -/
theorem wcallback_ctx (X : Env1) (j b : Nat) (l : Lis Hd) (a : Nat) (args : List Nat) (s : DS)
    (hl : ∀ t c h, l ≠ .native t c h) :
    (wcallback X j b l a args s).w.act = s.w.act ∧ (wcallback X j b l a args s).w.aeff = s.w.aeff := by
  cases l with
  | native t c h => exact absurd rfl (hl t c h)
  | root t => exact wddel_ctx ..
  | managed t c h =>
    simp only [wcallback]
    split
    · exact ⟨rfl, rfl⟩
    · have := wddel_ctx X (passiveOf X.P b X.E.type (.managed t c h)) j b
        { s with base := { s.base with threw := false } }
      split
      · exact this
      · exact this

theorem winvoke_ctx {X : Env1} (hD : KeepsCtx X.D) (j b : Nat) (cap : Bool) (s : DS) (l : Lis Hd) :
    (s.w.act = none → (winvoke X j b cap s l).w.act = none) ∧ (winvoke X j b cap s l).w.aeff = s.w.aeff := by
  rcases winvoke_cases X j b cap s l with ⟨e, _⟩ | ⟨_, _, _, e⟩ <;> rw [e]
  · exact ⟨id, rfl⟩
  · obtain ⟨d1, d2⟩ := dropOnce_ctx s.w b l
    cases l with
    | native t c h =>
      have := userCall_ctx hD (passiveOf X.P b X.E.type (.native t c h)) b [X.ev] ⟨h, b, b, .native, c⟩
        { s with w := dropOnce s.w b (.native t c h) }
      exact ⟨fun k => this.1 (d1.trans k), this.2.trans d2⟩
    | root t =>
      obtain ⟨h1, h2⟩ := wcallback_ctx X j b (.root t) b [X.ev] { s with w := dropOnce s.w b (.root t) }
        (by simp)
      exact ⟨fun k => h1.trans (d1.trans k), h2.trans d2⟩
    | managed t c h =>
      obtain ⟨h1, h2⟩ := wcallback_ctx X j b (.managed t c h) b [X.ev]
        { s with w := dropOnce s.w b (.managed t c h) } (by simp)
      exact ⟨fun k => h1.trans (d1.trans k), h2.trans d2⟩

theorem wnodes_ctx {X : Env1} (hD : KeepsCtx X.D) (cap : Bool) (js : List Nat) (s : DS) :
    (s.w.act = none → (js.foldl (wnode X cap) s).w.act = none) ∧
      (js.foldl (wnode X cap) s).w.aeff = s.w.aeff := by
  have h1 : ∀ (j b : Nat) (ls : List (Lis Hd)) (s : DS),
      (s.w.act = none → (ls.foldl (winvoke X j b cap) s).w.act = none) ∧
        (ls.foldl (winvoke X j b cap) s).w.aeff = s.w.aeff := by
    intro j b ls
    induction ls with
    | nil => exact fun _ => ⟨id, rfl⟩
    | cons l ls ih =>
      intro s
      obtain ⟨a1, a2⟩ := winvoke_ctx hD j b cap s l
      obtain ⟨b1, b2⟩ := ih (winvoke X j b cap s l)
      exact ⟨fun k => b1 (a1 k), b2.trans a2⟩
  induction js generalizing s with
  | nil => exact ⟨id, rfl⟩
  | cons j js ih =>
    have h2 : (s.w.act = none → (wnode X cap s j).w.act = none) ∧ (wnode X cap s j).w.aeff = s.w.aeff := by
      unfold wnode; split
      · exact ⟨id, rfl⟩
      · split
        · exact h1 ..
        · exact ⟨id, rfl⟩
    obtain ⟨b1, b2⟩ := ih (wnode X cap s j)
    exact ⟨fun k => b1 (h2.1 k), b2.trans h2.2⟩

theorem wdispatch_ctx {D : Ev → W → W} (hD : KeepsCtx D) (P : Prog) : KeepsCtx (wdispatch D P) := by
  intro e w
  obtain ⟨a1, a2⟩ := wnodes_ctx (X := envOf D P e w) hD true
    (List.range (envOf D P e w).E.path.length).reverse (startOf w)
  obtain ⟨b1, b2⟩ := wnodes_ctx (X := envOf D P e w) hD false
    (bubbleEntries (envOf D P e w).E.path e.bubbles) (wcapture (envOf D P e w) w)
  exact ⟨fun k => b1 (a1 k), b2.trans a2⟩

theorem disp_ctx (P : Prog) : ∀ n, KeepsCtx (disp P n)
  | 0 => fun _ _ => ⟨id, rfl⟩
  | n + 1 => wdispatch_ctx (disp_ctx P n) P

/-! ## Induction over nested dispatches -/

/-- What an ended dispatch says about itself (`Disp`): its calls are those of `Pkg12Events01.dispatch` for
    its event path, some listeners and some delegated handlers; they are in the trace, with its event; and
    `event.defaultPrevented` is true if the event is cancelable and a function that calls
    `preventDefault()` was called by a listener that is not passive. -/
def Good (P : Prog) (w : W) (r : Disp) : Prop :=
  (∃ E : Env Hd, PathOK E.path ∧ E.path = r.path ∧ E.type = r.e.type ∧ E.fx = fxOf P ∧
    r.own.map (·.call) = (Pkg12Events01.dispatch E r.e.bubbles {}).log) ∧
  (∀ o ∈ r.own, o ∈ w.trace ∧ o.ev = r.ev ∧ o.type = r.e.type) ∧
  r.canceled = (r.e.cancelable && r.own.any fun o => P.prevents o.call.h.fn && !o.passive)

/-- What a property `I` of the world needs to be kept by every run of user code (`disp_ind`). `T` relates
    the world after the removal of a `once` listener to that in which its handler is called. -/
structure Closed (P : Prog) (T : W → W → Prop) (I : W → Prop) : Prop where
  get : ∀ w s, I w → I (getSig w s)
  on : ∀ w x t f o, I w → I (on w x t f o)
  listen : ∀ w x t f o, I w → I (addEventListener w false x t f o)
  off : ∀ w i, I w → I (off w i)
  abort : ∀ w a, I w → I (abort w a)
  ctx : ∀ w a e, I w → I { w with act := a, aeff := e }
  once : ∀ w b l, present w b l = true → I w → I (dropOnce w b l)
  pushDel : ∀ (w : W) ev t p (h : Hd) x b, NoCtx w → I w →
    I { w with trace := w.trace ++ [⟨ev, t, ⟨h, x, b, .delegated, false⟩, x, [ev], w.act.isSome, w.aeff, p⟩] }
  pushOwn : ∀ w0 (w : W) ev t c b l, present w0 b l = true → I w0 → T (dropOnce w0 b l) w → I w →
    OwnKind w l c → c.node = b → c.at_ = b → forPhase t c.capture l = true →
    I { w with trace := w.trace ++ [⟨ev, t, c, b, [ev], w.act.isSome, w.aeff, passiveOf P b t l⟩] }
  start : ∀ w, I w → I { w with evs := w.evs + 1 }
  done : ∀ w0 w r, I w0 → I w → (DInv w0.doc → Good P w r) → I { w with done := w.done ++ [r] }
  oof : ∀ w, I w → I { w with oof := true }

/-- The calls of a dispatch and its trace: what `Good` says about the state of a running dispatch. -/
structure OwnOK (X : Env1) (s : DS) : Prop where
  log : s.own.map (·.call) = s.base.log
  mem : ∀ o ∈ s.own, o ∈ s.w.trace ∧ o.ev = X.ev ∧ o.type = X.E.type
  canceled : s.canceled = (X.cancelable && s.own.any fun o => X.P.prevents o.call.h.fn && !o.passive)

/-- `D` only appends to the trace. -/
def KeepsTrace (D : Ev → W → W) : Prop := ∀ e w o, o ∈ w.trace → o ∈ (D e w).trace

theorem acts_trace {D : Ev → W → W} (hD : KeepsTrace D) (as : List Act) (w : W) (o : Obs)
    (h : o ∈ w.trace) : o ∈ (acts D as w).trace := by
  refine acts_ind (I := fun w => o ∈ w.trace) (fun _ _ h => h) (fun w x t f o' h => ?_)
    (fun w x t f o' h => ?_) (fun w i h => ?_) (fun _ _ h => h) (fun e w h => hD e w o h) as w h
  · unfold on addEventListener; simp only; repeat' split
    all_goals exact h
  · unfold addEventListener; simp only; repeat' split
    all_goals exact h
  · unfold off; split <;> exact h

theorem userCall_ownOK {X : Env1} (hD : KeepsTrace X.D) {p : Bool} {t : Nat} {a : List Nat} {c : Call Hd}
    {s : DS} (h : OwnOK X s) : OwnOK X (userCall X p t a c s) where
  log := by simp [userCall, call, h.log]
  mem := by
    intro o ho
    simp only [userCall, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact ⟨acts_trace hD _ _ _ (List.mem_append_left _ (h.mem o ho).1), (h.mem o ho).2⟩
    · exact ⟨acts_trace hD _ _ _ (by simp), rfl, rfl⟩
  canceled := by
    simp only [userCall, h.canceled, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases X.cancelable <;> simp

theorem ownOK_slack (X : Env1) : Slack (OwnOK X) :=
  ⟨fun _ _ _ h => ⟨h.log, h.mem, h.canceled⟩, fun _ _ _ _ _ h => ⟨h.log, h.mem, h.canceled⟩⟩

theorem dropOnce_trace (w : W) (b : Nat) (l : Lis Hd) : (dropOnce w b l).trace = w.trace := by
  unfold dropOnce; split <;> rfl

theorem wrun_ownOK {X : Env1} (hC : KeepsCtx X.D) (hD : KeepsTrace X.D) (bubbles : Bool) (w : W) :
    OwnOK X (wrun X bubbles w) := by
  refine wrun_ind (ownOK_slack X) hC (rel_true X) (fun b l => ⟨fun s x h _ _ hq => userCall_ownOK hD hq,
    fun s _ hq => ⟨hq.log, ?_, hq.canceled⟩, fun _ s c _ _ _ _ hq _ _ _ _ => userCall_ownOK hD hq⟩) bubbles w
    ⟨rfl, by simp [startOf], by simp [startOf]⟩
  intro o ho
  rw [dropOnce_trace]; exact hq.mem o ho

theorem wdispatch_good {D : Ev → W → W} (hC : KeepsCtx D) (hD : KeepsTrace D) (P : Prog) (e : Ev) (w : W)
    (hw : DInv w.doc) :
    let X := envOf D P e w
    let s := wrun X e.bubbles w
    Good P s.w ⟨w.evs, e, X.E.path, s.own, s.canceled⟩ := by
  intro X s
  have hp : PathOK X.E.path := eventPath_ok hw e.composed e.target
  obtain ⟨ls, hl⟩ := run_static X hp e.bubbles w
  have h := wrun_ownOK (X := X) hC hD e.bubbles w
  exact ⟨⟨withLis X.E ls, hp, rfl, rfl, rfl, by rw [← hl]; exact h.log⟩, h.mem, h.canceled⟩

/-- `Closed` without the parts about finished dispatches gives a property that a dispatch keeps. -/
theorem wdispatch_ind {P : Prog} {T : W → W → Prop} {I : W → Prop} (hI : Closed P T I) {D : Ev → W → W}
    (hC : KeepsCtx D) (hTr : KeepsTrace D) (hT : ∀ X : Env1, X.D = D → X.P = P → Rel X T)
    (hD : ∀ e w, I w → I (D e w)) (e : Ev) (w : W) (h : I w) : I (wdispatch D P e w) := by
  have ha : ∀ as w, I w → I (acts D as w) := acts_ind hI.get hI.on hI.listen hI.off hI.abort hD
  refine hI.done w _ _ h ?_ (fun hw => wdispatch_good hC hTr P e w hw)
  refine wrun_ind (Q := fun s => I s.w) (X := envOf D P e w) ⟨fun s a e h => hI.ctx _ a e h,
    fun _ _ _ _ _ h => h⟩ hC (hT _ rfl rfl) (fun b l => ⟨fun s x g _ hn hq => ?_, fun s hp hq =>
      hI.once _ b l hp hq, fun s0 s c hp h0 _ ht hq hk hn hat hph => ?_⟩) e.bubbles w (hI.start w h)
  · exact ha _ _ (hI.pushDel s.w _ _ _ g x b hn hq)
  · exact ha _ _ (hI.pushOwn s0.w s.w _ _ c b l hp h0 ht hq hk hn hat hph)

/-! ## What user code never undoes -/

/-- The calls of the handler of the listener `i` (not those of delegated handlers). -/
def callsOf (i : Nat) (tr : List Obs) : List Obs :=
  tr.filter fun o => o.call.kind != .delegated && o.call.h.uid == i

/-- The listener `i` was added in the past, or not, but no target has it any more. -/
def Gone (i : Nat) (w : W) : Prop := i < w.next ∧ ∀ y, ∀ l ∈ (w.doc.nd y).listeners, uidOf l ≠ some i

/-- What every run of user code keeps: a listener that is gone stays gone and is not called, the trace and
    the calls of `on` are only extended, and identities are not reused: a listener with an old
    identity was there before (`old`), also one that was called (`calls`). -/
structure Grow (w w' : W) : Prop where
  gone : ∀ i, Gone i w → Gone i w' ∧ callsOf i w'.trace = callsOf i w.trace
  regs : ∀ (i : Nat) (r : Reg), w.regs[i]? = some r → w'.regs[i]? = some r
  trace : ∀ o, o ∈ w.trace → o ∈ w'.trace
  next : w.next ≤ w'.next
  old : ∀ y, ∀ l ∈ (w'.doc.nd y).listeners, ∀ i, uidOf l = some i → i < w.next → l ∈ (w.doc.nd y).listeners
  calls : ∀ o ∈ w'.trace, o ∈ w.trace ∨ o.call.kind = .delegated ∨ w.next ≤ o.call.h.uid ∨
    ∃ y, ∃ l ∈ (w.doc.nd y).listeners, uidOf l = some o.call.h.uid ∧ optsOf l = o.call.h.opts

theorem Grow.refl (w : W) : Grow w w :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ _ h => h, fun _ h => h, Nat.le_refl _, fun _ _ h _ _ _ => h,
    fun _ h => .inl h⟩

theorem Grow.trans {a b c : W} (h1 : Grow a b) (h2 : Grow b c) : Grow a c where
  gone i h := ⟨(h2.gone i (h1.gone i h).1).1, ((h2.gone i (h1.gone i h).1).2).trans (h1.gone i h).2⟩
  regs i r h := h2.regs i r (h1.regs i r h)
  trace o h := h2.trace o (h1.trace o h)
  next := Nat.le_trans h1.next h2.next
  old y l hl i hu hi := h1.old y l (h2.old y l hl i hu (Nat.lt_of_lt_of_le hi h1.next)) i hu hi
  calls o h := by
    rcases h2.calls o h with h | h | h | ⟨y, l, hl, hu, ho⟩
    · exact h1.calls o h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (Nat.le_trans h1.next h)))
    · rcases Nat.lt_or_ge o.call.h.uid a.next with hi | hi
      · exact .inr (.inr (.inr ⟨y, l, h1.old y l hl _ hu hi, hu, ho⟩))
      · exact .inr (.inr (.inl hi))

/-- The listeners only become fewer, and nothing else changes that `Grow` is about. -/
theorem Grow.of_sub {w w' : W} (h1 : ∀ y, ∀ l ∈ (w'.doc.nd y).listeners, l ∈ (w.doc.nd y).listeners)
    (h2 : w'.regs = w.regs) (h3 : w'.trace = w.trace) (h4 : w'.next = w.next) : Grow w w' :=
  ⟨fun i h => ⟨⟨by rw [h4]; exact h.1, fun y l hl => h.2 y l (h1 y l hl)⟩, by rw [h3]⟩,
    fun i r h => by rw [h2]; exact h, fun o h => by rw [h3]; exact h, by omega, fun y l hl _ _ _ => h1 y l hl,
    fun o h => .inl (h3 ▸ h)⟩

theorem mem_dropLis {d : Doc Hd} {p : Nat → Lis Hd → Bool} {y : Nat} {l : Lis Hd} :
    l ∈ ((dropLis d p).nd y).listeners ↔ l ∈ (d.nd y).listeners ∧ (isRootAny l = true ∨ p y l = false) := by
  simp [dropLis, List.mem_filter]

/-- The listeners after a listener was added. -/
theorem step_listeners (d : Doc Hd) (m : Bool) (x : Nat) (t : String) (c : Bool) (h : Hd) (y : Nat) :
    ((step d (if m then .managed x t c h else .native x t c h)).nd y).listeners =
      if x < d.size ∧ y = x then (d.nd y).listeners ++ [if m then .managed t c h else .native t c h]
      else (d.nd y).listeners := by
  cases m <;>
  · unfold step
    simp only [Bool.false_eq_true, ite_false, ite_true, Op.ok, decide_eq_true_eq]
    by_cases hx : x < d.size
    · by_cases hy : y = x
      · subst hy; simp [hx, Op.run, upd_self]
      · simp [hx, hy, Op.run, upd_other _ _ hy]
    · simp [hx]

/-- What `addEventListener` does: nothing, or it adds a listener with the next identity. -/
theorem addEventListener_cases (w : W) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    (addEventListener w m x t f o = w ∧ (o.signal.any w.aborted.contains ||
      (w.doc.nd x).listeners.any (sameLis (if m then .managed t o.capture ⟨w.next, f, o⟩ else
        .native t o.capture ⟨w.next, f, o⟩))) = true) ∨
    (o.signal.any w.aborted.contains = false ∧ addEventListener w m x t f o =
      { w with doc := step w.doc (if m then .managed x t o.capture ⟨w.next, f, o⟩ else
                  .native x t o.capture ⟨w.next, f, o⟩), next := w.next + 1 }) := by
  by_cases h : (o.signal.any w.aborted.contains ||
      (w.doc.nd x).listeners.any (sameLis (if m then .managed t o.capture ⟨w.next, f, o⟩ else
        .native t o.capture ⟨w.next, f, o⟩))) = true
  · exact .inl ⟨by unfold addEventListener; exact ite_eq_left h, h⟩
  · refine .inr ⟨?_, by unfold addEventListener; exact ite_eq_right h⟩
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact h.1

theorem addEventListener_grow (w : W) (m : Bool) (x : Nat) (t : String) (f : Nat) (o : Opts) :
    Grow w (addEventListener w m x t f o) := by
  rcases addEventListener_cases w m x t f o with ⟨e, _⟩ | ⟨_, e⟩ <;> rw [e]
  · exact Grow.refl w
  · refine ⟨fun i h => ⟨⟨Nat.lt_succ_of_lt h.1, fun y l hl => ?_⟩, rfl⟩, fun _ _ h => h, fun _ h => h,
      Nat.le_succ _, fun y l hl i hu hi => ?_, fun _ h => .inl h⟩
    · simp only [step_listeners] at hl
      split at hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact h.2 y l hl
        · simp only [List.mem_singleton] at hl
          have := h.1
          subst hl; cases m <;> simp [uidOf] <;> omega
      · exact h.2 y l hl
    · simp only [step_listeners] at hl
      split at hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact hl
        · simp only [List.mem_singleton] at hl
          subst hl; cases m <;> simp [uidOf] at hu <;> omega
      · exact hl

theorem on_next (w : W) (x : Nat) (t : String) (f : Nat) (o : Opts) : (on w x t f o).next = w.next + 1 := rfl

theorem on_grow (w : W) (x : Nat) (t : String) (f : Nat) (o : Opts) : Grow w (on w x t f o) := by
  have h := addEventListener_grow w true x t f o
  have hr : (addEventListener w true x t f o).trace = w.trace := by
    rcases addEventListener_cases w true x t f o with ⟨e, _⟩ | ⟨_, e⟩ <;> rw [e]
  refine ⟨fun i hi => ⟨⟨Nat.lt_succ_of_lt hi.1, (h.gone i hi).1.2⟩, (h.gone i hi).2⟩, fun i r hi => ?_,
    h.trace, Nat.le_succ _, h.old, h.calls⟩
  simp only [on]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi

theorem off_grow (w : W) (i : Nat) : Grow w (off w i) := by
  unfold off
  split
  · exact .of_sub (fun y l hl => (mem_dropLis.mp hl).1) rfl rfl rfl
  · exact Grow.refl w

theorem abort_grow (w : W) (a : Nat) : Grow w (abort w a) :=
  .of_sub (fun _ _ hl => (mem_dropLis.mp hl).1) rfl rfl rfl

theorem dropOnce_grow (w : W) (b : Nat) (l : Lis Hd) : Grow w (dropOnce w b l) := by
  unfold dropOnce
  split
  · exact .of_sub (fun y l hl => (mem_dropLis.mp hl).1) rfl rfl rfl
  · exact Grow.refl w

/-- A listener that is present is one of its target. -/
theorem present_iff {w : W} {b : Nat} {l : Lis Hd} : present w b l = true ↔ l ∈ (w.doc.nd b).listeners := by
  simp [present]

theorem ownKind_uid {w : W} {l : Lis Hd} {c : Call Hd} (h : OwnKind w l c) :
    uidOf l = some c.h.uid ∧ c.kind ≠ .delegated ∧ optsOf l = c.h.opts := by
  rcases h with ⟨h, t, rfl⟩ | ⟨h, ⟨t, rfl⟩, _⟩ <;> simp [uidOf, optsOf, h]

/-- **`Grow` is kept by every run of user code**: the property is that of growing from a fixed world. -/
theorem grow_closed (P : Prog) (w0 : W) : Closed P (fun _ _ => True) (Grow w0) where
  get _ _ h := h.trans (.of_sub (fun _ _ hl => hl) rfl rfl rfl)
  on w x t f o h := h.trans (on_grow w x t f o)
  listen w x t f o h := h.trans (addEventListener_grow w false x t f o)
  off w i h := h.trans (off_grow w i)
  abort w a h := h.trans (abort_grow w a)
  ctx _ _ _ h := h.trans (.of_sub (fun _ _ hl => hl) rfl rfl rfl)
  once w b l _ h := h.trans (dropOnce_grow w b l)
  pushDel _ ev t p h x b _ hg := hg.trans
    ⟨fun i hi => ⟨hi, by simp [callsOf]⟩, fun _ _ h => h, fun _ h => List.mem_append_left _ h, Nat.le_refl _,
      fun _ _ h _ _ _ => h, fun o h => by
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; subst h; exact .inr (.inl rfl)⟩
  pushOwn _ _ _ _ c b l hp h1 _ hg hk _ _ _ := by
    refine ⟨fun i hi => ⟨(hg.gone i hi).1, ?_⟩, hg.regs, fun o h => List.mem_append_left _ (hg.trace o h), hg.next,
      hg.old, fun o h => ?_⟩
    rotate_left
    · rcases List.mem_append.mp h with h | h
      · exact hg.calls o h
      · simp only [List.mem_singleton] at h; subst h
        rcases Nat.lt_or_ge c.h.uid w0.next with hi | hi
        · exact .inr (.inr (.inr ⟨b, l, h1.old b l (present_iff.mp hp) _ (ownKind_uid hk).1 hi,
            (ownKind_uid hk).1, (ownKind_uid hk).2.2⟩))
        · exact .inr (.inr (.inl hi))
    have hne : c.h.uid ≠ i := by
      intro e
      exact (h1.gone i hi).1.2 b _ (present_iff.mp hp) (by rw [(ownKind_uid hk).1, e])
    rw [← (hg.gone i hi).2]
    simp [callsOf, List.filter_append, hne]
  start _ h := h.trans (.of_sub (fun _ _ hl => hl) rfl rfl rfl)
  done _ _ _ _ h _ := h.trans (.of_sub (fun _ _ hl => hl) rfl rfl rfl)
  oof _ h := h.trans (.of_sub (fun _ _ hl => hl) rfl rfl rfl)

theorem disp_grow (P : Prog) : ∀ n e w, Grow w (disp P n e w)
  | 0, _, _ => .of_sub (fun _ _ hl => hl) rfl rfl rfl
  | n + 1, e, w =>
    wdispatch_ind (grow_closed P w) (disp_ctx P n) (fun e w' => (disp_grow P n e w').trace) (fun X _ _ => rel_true X)
      (fun e w' h => h.trans (disp_grow P n e w')) e w (Grow.refl w)

theorem acts_grow (P : Prog) (n : Nat) (as : List Act) (w : W) : Grow w (acts (disp P n) as w) :=
  let hI := grow_closed P w
  acts_ind hI.get hI.on hI.listen hI.off hI.abort (fun e w' h => h.trans (disp_grow P n e w')) as w (Grow.refl w)

/-- DispatchDelegated grows the world. -/
theorem wddel_grow {P : Prog} {n : Nat} {X : Env1} (hX : X.D = disp P n) (p : Bool) (j b : Nat) (s : DS) :
    Grow s.w (wddel X p j b s).w := by
  refine wddel_ind (Q := fun s' => Grow s.w s'.w) ⟨fun _ _ _ h => ⟨h.gone, h.regs, h.trace, h.next, h.old, h.calls⟩,
    fun _ _ _ _ _ h => h⟩ (by rw [hX]; exact disp_ctx P n) (fun s' x h _ hn hq => ?_) j s (Grow.refl _)
  have h1 := (grow_closed P s.w).pushDel s'.w X.ev X.E.type p h x b hn hq
  have := h1.trans (acts_grow P n (X.P.body h.fn) _)
  rw [← hX] at this
  exact this

theorem rel_grow {P : Prog} {n : Nat} {X : Env1} (hX : X.D = disp P n) : Rel X Grow :=
  ⟨Grow.refl, fun _ _ _ _ h => ⟨h.gone, h.regs, h.trace, h.next, h.old, h.calls⟩, fun p j b s => wddel_grow hX p j b s⟩

/-- **Induction over nested dispatches**: a property with `Closed` is kept by every dispatch. -/
theorem disp_ind {P : Prog} {I : W → Prop} (hI : Closed P Grow I) : ∀ n e w, I w → I (disp P n e w)
  | 0, _, w, h => hI.oof w h
  | n + 1, e, w, h =>
    wdispatch_ind hI (disp_ctx P n) (fun e w => (disp_grow P n e w).trace)
      (fun _ h1 _ => rel_grow h1) (disp_ind hI n) e w h

theorem actsN_ind {P : Prog} {I : W → Prop} (hI : Closed P Grow I) (n : Nat) (as : List Act) (w : W)
    (h : I w) : I (acts (disp P n) as w) :=
  acts_ind hI.get hI.on hI.listen hI.off hI.abort (disp_ind hI n) as w h

end SvelteRender.Pkg21StdlibMotion13
