/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-07: deriveds that read `current` and that no effect reads.

  * `listener_removed_derived` (lib.reactivity.mediaquery.listener): the `change` listener is removed when no effect depends on `current`,
    directly or through deriveds, although a derived still has `current` among its [[Deps]]. The invariant `Held` says why: a derived whose
    [[Connected]] is true is reached from an effect or from a run in progress, and one whose [[Connected]] is false owns no render effect
    of createSubscriber, unless it called *subscribe* while it was not connected.
  * `event_reread_derived`, `change_reread_derived` (lib.reactivity.mediaquery.reactive): after a `change` event, the next read of a derived that read `current`
    evaluates it again, also if no effect depends on it.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Proofs

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity07

open Pkg20StdlibReactivity06

variable {P : Prog} {E : Env}

/-! ### Which deriveds are reached -/

theorem mem_derDeps {l : List (Sig × Nat)} {d : Nat} : d ∈ derDeps l ↔ ∃ v, (Sig.der d, v) ∈ l := by
  unfold derDeps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, v⟩, h, e⟩
    cases x <;> simp at e
    subst e; exact ⟨v, h⟩
  · rintro ⟨v, h⟩; exact ⟨_, h, rfl⟩

theorem mem_roots {c : Core} {d : Nat} : d ∈ c.roots ↔
    (∃ y ∈ c.effs, y.alive = true ∧ d ∈ derDeps y.deps) ∨ ∃ f ∈ c.frames, d ∈ derDeps f.reads ∨ d ∈ f.noted := by
  unfold Core.roots
  simp only [List.mem_append, List.mem_flatMap]
  refine or_congr (exists_congr fun y => and_congr_right fun _ => ?_) Iff.rfl
  by_cases h : y.alive = true <;> simp [h]

/-- A derived that an effect or a run in progress has read, directly or through deriveds. -/
inductive Reached (c : Core) : Nat → Prop where
  | root {d} : d ∈ c.roots → Reached c d
  | dep {d d'} : Reached c d' → d ∈ derDeps (c.ders d').deps → Reached c d

theorem Reached.mono {c c' : Core} (h1 : ∀ d ∈ c.roots, d ∈ c'.roots) (h2 : ∀ d, (c'.ders d).deps = (c.ders d).deps) {d : Nat} (h : Reached c d) :
    Reached c' d := by
  induction h with
  | root h => exact .root (h1 _ h)
  | dep _ h ih => exact .dep ih (by rw [h2]; exact h)

theorem roots_congr {c c' : Core} (h1 : c'.effs = c.effs) (h2 : c'.frames = c.frames) : c'.roots = c.roots := by
  unfold Core.roots; rw [h1, h2]

theorem reach_reached {c : Core} : ∀ (n : Nat) (l : List Nat), (∀ d ∈ l, Reached c d) → ∀ d ∈ c.reach n l, Reached c d
  | 0, _, h => h
  | n + 1, l, h => by
    unfold Core.reach
    refine reach_reached n _ fun d hd => ?_
    rw [List.mem_eraseDups] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h d hd
    · obtain ⟨d', h1, h2⟩ := List.mem_flatMap.mp hd
      exact .dep (h d' h1) h2

/-! ### The invariant -/

/-- A derived whose [[Connected]] is true is reached. -/
def ConnOK (n : Nat) (c : Core) : Prop := ∀ d, d < n → (c.ders d).conn = true → Reached c d

/-- A derived called *subscribe* of the record `s` while its [[Connected]] was false: it was evaluated for a read outside every effect. -/
def Loose (s : Nat) (tr : List Ev) : Prop :=
  ∃ pre inner r post d, .subscribed pre s inner r post ∈ tr ∧ pre.active = some (.der d) ∧ (pre.ders d).conn = false

/-- The deriveds that own a render effect of the record `s` are connected. -/
def LiveOK (s : Nat) (w : St) : Prop := (∀ d, (Rx.der d, s) ∈ w.c.live → (w.c.ders d).conn = true) ∨ Loose s w.tr

def Held (n s : Nat) (w : St) : Prop := ConnOK n w.c ∧ LiveOK s w

theorem Loose.mono {s : Nat} {t t' : List Ev} (h : ∀ ev ∈ t, ev ∈ t') : Loose s t → Loose s t' :=
  fun ⟨pre, i, r, post, d, h1, h2⟩ => ⟨pre, i, r, post, d, h _ h1, h2⟩

variable {n s : Nat}

theorem LiveOK.congr {w w' : St} (h : LiveOK s w) (h1 : ∀ p ∈ w'.c.live, p ∈ w.c.live) (h2 : ∀ d, (w.c.ders d).conn = true → (w'.c.ders d).conn = true)
    (h3 : ∀ ev ∈ w.tr, ev ∈ w'.tr) : LiveOK s w' :=
  h.imp (fun h d hd => h2 d (h d (h1 _ hd))) (Loose.mono h3)

/-- A change that keeps [[Connected]] and the dependencies, and drops nothing that was read. -/
theorem Held.congr {w w' : St} (h : Held n s w) (h1 : ∀ p ∈ w'.c.live, p ∈ w.c.live) (h2 : ∀ d ∈ w.c.roots, d ∈ w'.c.roots)
    (h3 : ∀ d, (w'.c.ders d).deps = (w.c.ders d).deps ∧ (w'.c.ders d).conn = (w.c.ders d).conn) (h4 : ∀ ev ∈ w.tr, ev ∈ w'.tr) : Held n s w' :=
  ⟨fun d hd hc => (h.1 d hd ((h3 d).2 ▸ hc)).mono h2 fun d => (h3 d).1, h.2.congr h1 (fun d hc => by rw [(h3 d).2]; exact hc) h4⟩

/-- The same, with the same reactions. -/
theorem Held.same {w w' : St} (h : Held n s w) (h1 : w'.c.live = w.c.live) (h2 : w'.c.effs = w.c.effs) (h3 : w'.c.frames = w.c.frames)
    (h4 : w'.c.ders = w.c.ders) (h5 : ∀ ev ∈ w.tr, ev ∈ w'.tr) : Held n s w' :=
  h.congr (fun p hp => h1 ▸ hp) (fun d hd => by rw [roots_congr h2 h3]; exact hd) (fun d => by rw [h4]; exact ⟨rfl, rfl⟩) h5

theorem Held.emit {w : St} (h : Held n s w) (ev : Ev) : Held n s (w.emit ev) :=
  h.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h

theorem disconnect_conn (c : Core) (d d' : Nat) : ((c.disconnect d).ders d').conn = (if d' = d then false else (c.ders d').conn) := by
  unfold Core.disconnect Core.setConn put
  by_cases h : d' = d <;> simp [h]

/-- RemoveReaction leaves only connected deriveds that are reached, whatever was before. -/
theorem settle_held (E : Env) (w : St) (h : LiveOK s w) : Held E.nd s (w.on (·.settle E)) := by
  have key : ∀ (l ds : List Nat) (c : Core), LiveOK s ⟨c, w.tr⟩ →
      let c' := ds.foldl (fun c d => if (c.ders d).conn && !l.contains d then c.disconnect d else c) c
      LiveOK s ⟨c', w.tr⟩ ∧ c'.effs = c.effs ∧ c'.frames = c.frames ∧ (∀ d, (c'.ders d).deps = (c.ders d).deps) ∧
        (∀ d, (c'.ders d).conn = true → (c.ders d).conn = true) ∧ ∀ d ∈ ds, (c'.ders d).conn = true → d ∈ l := by
    intro l ds
    induction ds with
    | nil => exact fun c h => ⟨h, rfl, rfl, fun _ => rfl, fun _ h => h, fun _ h => by cases h⟩
    | cons d ds ih =>
      intro c h
      simp only [List.foldl_cons]
      by_cases hc : ((c.ders d).conn && !l.contains d) = true
      · simp only [hc, ite_true]
        have h' : LiveOK s ⟨c.disconnect d, w.tr⟩ := by
          refine h.imp (fun h d' hd' => ?_) id
          obtain ⟨h1, h2⟩ := List.mem_filter.mp hd'
          have h2 : d' ≠ d := by simpa using h2
          show ((c.disconnect d).ders d').conn = true
          rw [disconnect_conn, ite_eq_right h2]
          exact h d' h1
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih _ h'
        have hle : ∀ d', ((c.disconnect d).ders d').conn = true → d' ≠ d ∧ (c.ders d').conn = true := fun d' h => by
          rw [disconnect_conn] at h
          split at h
          · cases h
          · next hn => exact ⟨hn, h⟩
        refine ⟨a1, a2, a3, fun d' => (a4 d').trans (setConn_ders c d false d').2.2, fun d' hd' => (hle d' (a5 d' hd')).2, fun d' hd' hc' => ?_⟩
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact absurd rfl (hle d' (a5 d' hc')).1
        · exact a6 d' hd' hc'
      · simp only [hc, ite_false]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih _ h
        refine ⟨a1, a2, a3, a4, a5, fun d' hd' hc' => ?_⟩
        rcases List.mem_cons.mp hd' with rfl | hd'
        · have := a5 d' hc'
          simpa [this] using hc
        · exact a6 d' hd' hc'
  obtain ⟨a1, a2, a3, a4, _, a6⟩ := key (w.c.reach E.nd w.c.roots) (List.range E.nd) w.c h
  refine ⟨fun d hd hc => ?_, a1⟩
  have := reach_reached E.nd w.c.roots (fun d h => .root h) d (a6 d (List.mem_range.mpr hd) hc)
  have e : (w.c.settle E).roots = w.c.roots := roots_congr a2 a3
  exact this.mono (fun d hd => by show d ∈ (w.c.settle E).roots; rw [e]; exact hd) a4

/-! ### The operations of the runtime -/

theorem record_held {w : St} (h : Held n s w) (x : Sig) : Held n s (w.on (·.record x)) := by
  refine h.congr (fun p hp => ?_) (fun d hd => ?_) (fun d => ?_) (fun _ h => h)
  · revert hp; simp only [St.on, Core.record]; split <;> exact id
  · simp only [St.on, Core.record]
    split
    · exact hd
    · rw [mem_roots] at hd ⊢
      refine hd.imp id ?_
      rintro ⟨f, hf, h1⟩
      cases hw : w.c.frames with
      | nil => rw [hw] at hf; cases hf
      | cons g gs =>
        rw [hw] at hf
        rcases List.mem_cons.mp hf with rfl | hf
        · refine ⟨_, by simp only [hw, onTop]; exact List.mem_cons_self, ?_⟩
          unfold Frame.read
          split
          · exact h1
          · refine h1.imp (fun h1 => ?_) id
            rw [mem_derDeps] at h1 ⊢
            exact h1.imp fun v h => List.mem_append_left _ h
        · exact ⟨f, by simp only [hw, onTop]; exact List.mem_cons_of_mem _ hf, h1⟩
  · simp only [St.on, Core.record]; split <;> exact ⟨rfl, rfl⟩

theorem write_held (x : Nat) (a : Val) {w : St} (h : Held n s w) : Held n s (write x a w).2 := by
  unfold write
  split
  · exact h
  · split
    · exact h
    · exact h.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h

theorem callVal_held (f : Val) {w : St} (h : Held n s w) : Held n s (callVal f w).2 := by
  unfold callVal
  split
  · unfold update
    split
    · exact h.emit _
    · exact h.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h
  · exact h.emit _
  · exact h.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h
  · exact h

/-- A run of effectFn changes no derived, no effect and no run in progress; it adds at most one render effect. -/
theorem effectFn_frame (m : Nat) (x : Rx) (s' : Nat) (w : St) :
    (effectFn P.env (lvl P.env m) x s' w).2.c.ders = w.c.ders ∧ (effectFn P.env (lvl P.env m) x s' w).2.c.effs = w.c.effs ∧
    (effectFn P.env (lvl P.env m) x s' w).2.c.frames = w.c.frames ∧ (∀ ev ∈ w.tr, ev ∈ (effectFn P.env (lvl P.env m) x s' w).2.tr) ∧
    ∀ p ∈ (effectFn P.env (lvl P.env m) x s' w).2.c.live, p ∈ w.c.live ∨ p = (x, s') := by
  unfold effectFn
  split
  · cases m with
    | zero => exact ⟨rfl, rfl, rfl, fun _ h => List.mem_append_left _ (List.mem_append_left _ h), fun _ h => .inl h⟩
    | succ m =>
      obtain ⟨t, h', e1, _⟩ := start_exec (E := P.env) (lvl P.env m) s' (w.on ({ · with untracking := true }))
      have e1 : (lvl P.env (m + 1)).call (P.env.start s' [.update s']) (w.on ({ · with untracking := true })) = _ := e1
      rw [e1]
      refine ⟨rfl, rfl, rfl, fun _ h => List.mem_append_left _ (List.mem_append_left _ h), fun p hp => ?_⟩
      exact (List.mem_append.mp hp).imp id List.mem_singleton.mp
  · exact ⟨rfl, rfl, rfl, fun _ h => h, fun p hp => (List.mem_append.mp hp).imp id List.mem_singleton.mp⟩

/-- *subscribe* with its event. The event is what `Loose` is about. -/
theorem subscribe_held (m s' : Nat) {w : St} (h : Held n s w) (inner : List Ev) (r : Res) (post : Core) :
    Held n s ((subscribe P.env (lvl P.env m) s' w).2.emit (.subscribed w.c s' inner r post)) := by
  unfold subscribe
  split
  · next x _ hx =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := effectFn_frame (P := P) m x s' (w.on (·.record (.ver s')))
    have hr := record_held h (.ver s')
    have hd : (w.c.record (.ver s')).ders = w.c.ders := by unfold Core.record; split <;> rfl
    refine ⟨fun d hd hc => ?_, ?_⟩
    · have := hr.1 d hd (by rw [← h1]; exact hc)
      exact this.mono (fun d hd => by rw [show ((effectFn P.env (lvl P.env m) x s' (w.on (·.record (.ver s')))).2.emit _).c.roots = _ from roots_congr h2 h3]; exact hd)
        (fun d => by rw [show ((effectFn P.env (lvl P.env m) x s' (w.on (·.record (.ver s')))).2.emit _).c.ders = _ from h1])
    · rcases hr.2 with hl | hl
      · by_cases hc : ∃ d, x = .der d ∧ s' = s ∧ (w.c.ders d).conn = false
        · obtain ⟨d, rfl, rfl, hc⟩ := hc
          exact .inr ⟨_, _, _, _, d, List.mem_append_right _ List.mem_cons_self, hx, hc⟩
        · left
          intro d hp
          show ((effectFn P.env (lvl P.env m) x s' (w.on (·.record (.ver s')))).2.c.ders d).conn = true
          rw [h1]
          rcases h5 _ hp with hp | hp
          · exact hl d hp
          · cases hp
            show ((w.c.record (.ver s)).ders d).conn = true
            rw [hd]
            cases hq : (w.c.ders d).conn with
            | true => rfl
            | false => exact absurd ⟨d, rfl, rfl, hq⟩ hc
      · exact .inr (hl.mono fun ev he => List.mem_append_left _ (h4 _ he))
  · exact h.emit _

/-- What Reconnect does not change. -/
structure Graph (c c' : Core) : Prop where
  effs : c'.effs = c.effs
  frames : c'.frames = c.frames
  deps : ∀ d, (c'.ders d).deps = (c.ders d).deps

theorem Graph.refl (c : Core) : Graph c c := ⟨rfl, rfl, fun _ => rfl⟩
theorem Graph.trans {a b c : Core} (h1 : Graph a b) (h2 : Graph b c) : Graph a c :=
  ⟨h2.effs.trans h1.effs, h2.frames.trans h1.frames, fun d => (h2.deps d).trans (h1.deps d)⟩
theorem Graph.reached {c c' : Core} (h : Graph c c') {d : Nat} (hd : Reached c d) : Reached c' d :=
  hd.mono (fun _ h' => by rw [roots_congr h.effs h.frames]; exact h') h.deps

/-- What holds for the operations at a depth of the call stack. -/
structure LvlH (n s : Nat) (L : Lvl) : Prop where
  call : ∀ b w, Held n s w → Held n s (L.call b w).2
  refresh : ∀ d w, Held n s w → Held n s (L.refresh d w)
  connect : ∀ d w, Held n s w → Reached w.c d → Held n s (L.connect d w).2 ∧ Graph w.c (L.connect d w).2.c

theorem push_held {w : St} (h : Held n s w) (x : Rx) (b : Bool) : Held n s ((w.on (·.dropOwned x)).push x b) := by
  refine h.congr (fun p hp => (List.mem_filter.mp hp).1) (fun d hd => ?_) (fun _ => ⟨rfl, rfl⟩) (fun _ h => List.mem_append_left _ h)
  rw [mem_roots] at hd ⊢
  exact hd.imp id fun ⟨f, hf, h⟩ => ⟨f, List.mem_cons_of_mem _ hf, h⟩

theorem evaluate_held {L : Lvl} (hL : LvlH P.env.nd s L) (d : Nat) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (evaluate P.env L d w) := by
  unfold evaluate
  have h1 := hL.call (P.env.der d).2 _ (push_held h (.der d) (P.env.der d).1)
  generalize L.call (P.env.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (P.env.der d).1) = r at h1 ⊢
  refine settle_held P.env _ (h1.2.congr (fun p hp => ?_) (fun d' hd' => ?_) (fun _ h => List.mem_append_left _ h))
  · revert hp; simp only [St.on, St.emit, Core.commitDer]; split <;> exact id
  · simp only [St.on, St.emit, Core.commitDer]
    split
    · exact hd'
    · by_cases e : d' = d
      · subst e; simpa [put] using hd'
      · simpa [put, e] using hd'

theorem bring_held {L : Lvl} (hL : LvlH n s L) (x : Sig) (w : St) (h : Held n s w) : Held n s (bring L x w) := by
  unfold bring; split
  · exact hL.refresh _ w h
  · exact h

theorem checkDeps_held {L : Lvl} (hL : LvlH n s L) : ∀ l w, Held n s w → Held n s (checkDeps L l w).2
  | [], _, h => h
  | (x, u) :: l, w, h => by
    unfold checkDeps; split
    · exact checkDeps_held hL l _ (bring_held hL x w h)
    · exact bring_held hL x w h

theorem refresh_held {L : Lvl} (hL : LvlH P.env.nd s L) (d : Nat) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (refresh P.env L d w) := by
  unfold refresh
  split
  · exact h
  · split
    · exact evaluate_held hL d w h
    · have hd := checkDeps_held hL (w.c.ders d).deps w h
      dsimp only
      split
      · exact evaluate_held hL d _ hd
      · exact hd

/-- [[Connected]] of a derived that is reached becomes true. -/
theorem setConn_held {w w' : St} {d : Nat} (h : Held n s w) (hr : Reached w'.c d) (h1 : w'.c.live = w.c.live) (h2 : ∀ d ∈ w.c.roots, d ∈ w'.c.roots)
    (h3 : ∀ d', (w'.c.ders d').deps = (w.c.ders d').deps ∧ (w'.c.ders d').conn = (if d' = d then true else (w.c.ders d').conn)) (h4 : w'.tr = w.tr) : Held n s w' := by
  refine ⟨fun d' hd hc => ?_, h.2.congr (fun p hp => h1 ▸ hp) (fun d' hc => ?_) (fun _ h => h4 ▸ h)⟩
  · by_cases e : d' = d
    · rw [e]; exact hr
    · rw [(h3 d').2, ite_eq_right e] at hc
      exact (h.1 d' hd hc).mono h2 fun d => (h3 d).1
  · rw [(h3 d').2]; split
    · rfl
    · exact hc

theorem setConn_conn (c : Core) (d d' : Nat) (b : Bool) : ((c.setConn d b).ders d').conn = if d' = d then b else (c.ders d').conn := by
  unfold Core.setConn put
  by_cases h : d' = d <;> simp [h]

/-- ResumeOwnedEffects of a connected derived. -/
theorem resume_held (m d : Nat) : ∀ (l : List Nat) (w : St), Held n s w → (w.c.ders d).conn = true →
    Held n s (each (effectFn P.env (lvl P.env m) (.der d)) l w).2 ∧ Graph w.c (each (effectFn P.env (lvl P.env m) (.der d)) l w).2.c
  | [], w, h, _ => ⟨h, .refl _⟩
  | s' :: l, w, h, hc => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := effectFn_frame (P := P) m (.der d) s' w
    have g : Graph w.c (effectFn P.env (lvl P.env m) (.der d) s' w).2.c := ⟨h2, h3, fun d' => by rw [h1]⟩
    have h' : Held n s (effectFn P.env (lvl P.env m) (.der d) s' w).2 := by
      refine ⟨fun d' hd' hc' => g.reached (h.1 d' hd' (by rw [← h1]; exact hc')), h.2.imp (fun hl d' hp => ?_) (Loose.mono h4)⟩
      rw [h1]
      rcases h5 _ hp with hp | hp
      · exact hl d' hp
      · cases hp; exact hc
    unfold each
    split
    · next a w1 heq =>
      rw [heq] at h1 g h'
      obtain ⟨a1, a2⟩ := resume_held m d l w1 h' (by rw [show w1.c.ders = w.c.ders from h1]; exact hc)
      exact ⟨a1, g.trans a2⟩
    · next heq => rw [heq] at g h'; exact ⟨h', g⟩

theorem connect_held {m : Nat} (hL : LvlH n s (lvl P.env m)) (d : Nat) (w : St) (h : Held n s w) (hr : Reached w.c d) :
    Held n s (connect P.env (lvl P.env m) d w).2 ∧ Graph w.c (connect P.env (lvl P.env m) d w).2.c := by
  unfold connect
  split
  · exact ⟨h, .refl _⟩
  · dsimp only
    let w0 : St := w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }
    let ss : List Nat := (w.c.susp.filter (·.1 = d)).map (·.2)
    have g0 : Graph w.c w0.c := ⟨rfl, rfl, fun d' => (setConn_ders w.c d true d').2.2⟩
    have h0 : Held n s w0 := setConn_held h (g0.reached hr) rfl (fun _ h => h) (fun d' => ⟨g0.deps d', setConn_conn w.c d d' true⟩) rfl
    obtain ⟨h1, g1⟩ := resume_held (P := P) m d ss w0 h0 (by
      show ((w.c.setConn d true).ders d).conn = true; rw [setConn_conn]; simp)
    change Held n s (match each (effectFn P.env (lvl P.env m) (.der d)) ss w0 with
      | (.error e, w) => ((.error e, w) : Res × St)
      | (.ok _, w) => each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) (derDeps (w.c.ders d).deps) w).2 ∧ Graph w.c (match each (effectFn P.env (lvl P.env m) (.der d)) ss w0 with
      | (.error e, w) => ((.error e, w) : Res × St)
      | (.ok _, w) => each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) (derDeps (w.c.ders d).deps) w).2.c
    generalize each (effectFn P.env (lvl P.env m) (.der d)) ss w0 = r at h1 g1 ⊢
    obtain ⟨r, w1⟩ := r
    have g1 := g0.trans g1
    cases r with
    | error e => exact ⟨h1, g1⟩
    | ok a =>
      have loop : ∀ (l : List Nat) (w1 : St), Held n s w1 → (∀ d ∈ l, Reached w1.c d) →
          Held n s (each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) l w1).2 ∧
          Graph w1.c (each (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env m).connect d w) l w1).2.c := by
        intro l
        induction l with
        | nil => exact fun w1 h _ => ⟨h, .refl _⟩
        | cons d' l ih =>
          intro w1 h hl
          have hs : Held n s (if (w1.c.ders d').conn then ((.ok .undef, w1) : Res × St) else (lvl P.env m).connect d' w1).2 ∧
              Graph w1.c (if (w1.c.ders d').conn then ((.ok .undef, w1) : Res × St) else (lvl P.env m).connect d' w1).2.c := by
            split
            · exact ⟨h, .refl _⟩
            · exact hL.connect d' w1 h (hl d' List.mem_cons_self)
          unfold each
          split
          · next heq =>
            rw [heq] at hs
            obtain ⟨a1, a2⟩ := ih _ hs.1 fun d hd => hs.2.reached (hl d (List.mem_cons_of_mem _ hd))
            exact ⟨a1, hs.2.trans a2⟩
          · next heq => rw [heq] at hs; exact hs
      obtain ⟨a1, a2⟩ := loop (derDeps (w1.c.ders d).deps) w1 h1 (fun d' hd' => .dep (g1.reached hr) hd')
      exact ⟨a1, g1.trans a2⟩

theorem getDerived_held {m : Nat} (hL : LvlH n s (lvl P.env m)) (d : Nat) (w : St) (h : Held n s w) : Held n s (getDerived (lvl P.env m) d w).2 := by
  unfold getDerived
  split
  · exact record_held h _
  · dsimp only
    have hnote : ∀ d' ∈ w.c.roots, d' ∈ (w.c.note d).roots := fun d' hd => by
      unfold Core.note
      split
      · exact hd
      · rw [mem_roots] at hd ⊢
        refine hd.imp id ?_
        rintro ⟨f, hf, h1⟩
        cases hw : w.c.frames with
        | nil => rw [hw] at hf; cases hf
        | cons g gs =>
          rw [hw] at hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨{ f with noted := d :: f.noted }, by simp only [hw, onTop]; exact List.mem_cons_self, h1.imp id (List.mem_cons_of_mem _)⟩
          · exact ⟨f, by simp only [hw, onTop]; exact List.mem_cons_of_mem _ hf, h1⟩
    have nders : (w.c.note d).ders = w.c.ders ∧ (w.c.note d).live = w.c.live := by unfold Core.note; split <;> exact ⟨rfl, rfl⟩
    -- the run of the reader has noted the derived
    have hroot : w.c.readerConnected = true → d ∈ (w.c.note d).roots := fun hc => by
      unfold Core.readerConnected Core.active at hc
      cases hu : w.c.untracking with
      | true => simp [hu] at hc
      | false =>
        cases hw : w.c.frames with
        | nil => simp [hu, hw] at hc
        | cons f fs =>
          rw [mem_roots]
          exact .inr ⟨_, by simp only [Core.note, hu, hw, onTop, Bool.false_eq_true, ite_false]; exact List.mem_cons_self, .inr List.mem_cons_self⟩
    let should := w.c.readerConnected && !(w.c.ders d).conn
    let w1 : St := w.on fun c => if should = true then (c.note d).setConn d true else c.note d
    have h1 : Held n s w1 ∧ (should = true → d ∈ w1.c.roots) := by
      cases hs : should with
      | true =>
        have e : w1.c = (w.c.note d).setConn d true := by simp only [w1, St.on, hs, ite_true]
        have hr : d ∈ w1.c.roots := by rw [e]; exact hroot (by simp only [should, Bool.and_eq_true] at hs; exact hs.1)
        refine ⟨setConn_held h (.root hr) (by rw [e]; exact nders.2) (fun d' hd' => by rw [e]; exact hnote d' hd') (fun d' => ?_) rfl, fun _ => hr⟩
        rw [e, setConn_conn, (setConn_ders _ d true d').2.2, nders.1]
        exact ⟨rfl, rfl⟩
      | false =>
        have e : w1.c = w.c.note d := by simp [w1, St.on, hs]
        exact ⟨h.congr (fun p hp => by rw [e, nders.2] at hp; exact hp) (fun d' hd' => by rw [e]; exact hnote d' hd') (fun d' => by rw [e, nders.1]; exact ⟨rfl, rfl⟩)
          (fun _ h => h), fun h => by cases h⟩
    have h2 := hL.refresh d w1 h1.1
    have hg := (lvl_ok (E := P.env) m).refresh d w1
    have hrel : should = true → Reached ((lvl P.env m).refresh d w1).c d := fun hs => by
      have hu : w.c.readerConnected = true := by simp only [should, Bool.and_eq_true] at hs; exact hs.1
      refine .root (mem_roots.mpr (.inr ?_))
      rw [hg.frames]
      unfold Core.readerConnected Core.active at hu
      cases hut : w.c.untracking with
      | true => simp [hut] at hu
      | false =>
        cases hw : w.c.frames with
        | nil => simp [hut, hw] at hu
        | cons f fs =>
          refine ⟨{ f with noted := d :: f.noted }, ?_, .inr List.mem_cons_self⟩
          simp only [w1, St.on, hs, ite_true, Core.setConn, Core.note, hut, hw, onTop, Bool.false_eq_true, ite_false]
          exact List.mem_cons_self
    have h3 : Held n s (if should && (w.c.ders d).val.isSome then (lvl P.env m).connect d ((lvl P.env m).refresh d w1) else (.ok .undef, (lvl P.env m).refresh d w1)).2 := by
      split
      · next hs => exact (hL.connect d _ h2 (hrel (by simp only [Bool.and_eq_true] at hs; exact hs.1))).1
      · exact h2
    have h4 := record_held h3 (.der d)
    split <;> exact h4

theorem exec_held {m : Nat} (hL : LvlH n s (lvl P.env m)) : ∀ (b : Code) (w : St), Held n s w → Held n s (exec P.env (lvl P.env m) b w).2 := by
  intro b
  induction b with
  | ret v => exact fun w h => h
  | throw e => exact fun w h => h
  | state x k ih => exact fun w h => ih _ _ (record_held h _)
  | write x v k ih => exact fun w h => ih _ _ (write_held x v h)
  | derived d k ih => exact fun w h => ih _ _ (getDerived_held hL d w h)
  | ext x k ih => exact fun w h => ih _ w h
  | assign x v k ih => exact fun w h => ih _ (h.same rfl rfl rfl rfl fun _ h => h)
  | subscribe s' k ih => exact fun w h => ih _ _ (subscribe_held m s' h _ _ _)
  | call f k ih => exact fun w h => ih _ _ (callVal_held f h)
  | untrack b k ihb ih => exact fun w h => ih _ _ ((ihb _ (h.same (w' := w.on ({ · with untracking := true })) rfl rfl rfl rfl fun _ h => h)).same rfl rfl rfl rfl fun _ h => h)
  | host op k ih => exact fun w h => ih _ _ (h.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h)

theorem lvl_held : ∀ m, LvlH P.env.nd s (lvl P.env m)
  | 0 => ⟨fun _ _ h => h.emit _, fun _ _ h => h.emit _, fun _ _ h _ => ⟨h.emit _, .refl _⟩⟩
  | m + 1 => ⟨exec_held (lvl_held m), refresh_held (lvl_held m), connect_held (lvl_held m)⟩

/-! ### Programs -/

theorem runEff_held (e : Nat) (b : Code) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (runEff P.env e b w) := by
  unfold runEff
  have h1 := (lvl_held (P := P) (s := s) P.env.depth).call b _ (push_held h (.eff e) true)
  refine settle_held P.env _ (h1.2.congr (fun p hp => ?_) (fun d hd => ?_) (fun _ h => List.mem_append_left _ h))
  · revert hp; simp only [St.on, St.emit, Core.commitEff]; split <;> exact id
  · simp only [St.on, St.emit, Core.commitEff]; split <;> exact hd

theorem visit_held (e : Nat) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (visit P.env w e) := by
  unfold visit
  split
  · exact h
  · next x _ =>
    split
    · split
      · have hd := checkDeps_held (lvl_held (P := P) (s := s) P.env.depth) x.deps w h
        dsimp only
        split
        · exact runEff_held e _ _ hd
        · exact hd
      · exact runEff_held e _ _ h
    · exact h

theorem pass_held (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (pass P.env w) := by
  unfold pass
  generalize List.range w.c.effs.length = l
  induction l generalizing w with
  | nil => exact h
  | cons e l ih => exact ih _ (visit_held e w h)

theorem runTask_held (w : St) (h : Held n s w) : Held n s (runTask w) := by
  unfold runTask
  split
  · exact h
  · next s' ts _ =>
    have h0 : Held n s (w.on fun c => { c with tasks := ts, count := put c.count s' (c.count s' - 1) }) := h.same rfl rfl rfl rfl fun _ h => h
    dsimp only
    split
    · split
      · exact (callVal_held _ h0).same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h
      · exact h0.same rfl rfl rfl rfl fun _ h => List.mem_append_left _ h
    · exact h0

theorem runTasks_held : ∀ m (w : St), Held n s w → Held n s (runTasks m w)
  | 0, _, h => h
  | m + 1, w, h => runTasks_held m _ (runTask_held w h)

theorem flush_held : ∀ m (w : St), Held P.env.nd s w → Held P.env.nd s (flush P.env m w).2
  | 0, _, h => h
  | m + 1, w, h => by
    unfold flush
    have h2 := pass_held _ (runTasks_held w.c.tasks.length w h)
    dsimp only
    split
    · exact h2
    · exact flush_held m _ h2

theorem step_held (o : Stmt) (w : St) (h : Held P.env.nd s w) : Held P.env.nd s (step P.env w o) := by
  cases o with
  | act b => exact ((lvl_held (P := P) (s := s) P.env.depth).call b w h).emit _
  | effect b =>
    refine h.congr (fun _ h => h) (fun d hd => ?_) (fun _ => ⟨rfl, rfl⟩) (fun _ h => h)
    rw [mem_roots] at hd ⊢
    exact hd.imp (fun ⟨y, hy, h⟩ => ⟨y, List.mem_append_left _ hy, h⟩) id
  | destroy e =>
    refine Held.emit ?_ _
    exact settle_held P.env (w.on fun c => { c.dropOwned (.eff e) with effs := c.effs.modify e fun x => { x with alive := false } })
      (h.2.congr (fun p hp => (List.mem_filter.mp hp).1) (fun _ h => h) (fun _ h => h))
  | flush =>
    unfold step
    dsimp only
    split
    · exact flush_held _ w h
    · exact h

theorem run_held (P : Prog) (s : Nat) (p : List Stmt) : Held P.env.nd s (run P.env p) := by
  unfold run
  have : Held P.env.nd s init := ⟨fun d _ h => (by cases h), .inl fun d h => (by cases h)⟩
  revert this
  generalize init = w
  induction p generalizing w with
  | nil => exact id
  | cons o p ih => exact fun h => ih _ (step_held o w h)

theorem reached_connected {c : Core} (h : c.frames = []) {d : Nat} (hd : Reached c d) : Connected c d := by
  induction hd with
  | root hr =>
    rcases mem_roots.mp hr with ⟨y, h1, h2, h3⟩ | ⟨f, hf, _⟩
    · obtain ⟨v, h3⟩ := mem_derDeps.mp h3; exact .eff h1 h2 h3
    · rw [h] at hf; cases hf
  | dep _ h1 ih => obtain ⟨v, h1⟩ := mem_derDeps.mp h1; exact .der ih h1

/-- lib.reactivity.mediaquery.listener, "removed when no reaction depends on `current` any longer", through deriveds: a program has ended with a flush. If no effect
    depends on `current` of the object, directly (`he`) or through the deriveds of the program (`hd`, `hn`), the list has no listener, although a derived that no
    effect reads any longer keeps `current` among its [[Deps]]. The hypothesis `hs`: the deriveds read `current` only in evaluations for an effect. (A derived that is evaluated for
    a read outside every effect keeps its subscription: it is a reaction that depends on `current`.) -/
theorem listener_removed_derived {p : List UStmt} {w : St} (h : Flushed P.env (P.stmts p) w) {l : Nat} (hl : l ∈ objLists w.c.host)
    (he : ∀ e, ¬ DependsOn w.c (mqRecord l) (.eff e)) (hd : ∀ d, Connected w.c d → ¬ DependsOn w.c (mqRecord l) (.der d))
    (hn : ∀ d, P.nd ≤ d → ¬ DependsOn w.c (mqRecord l) (.der d))
    (hs : ∀ pre inner r post d, .subscribed pre (mqRecord l) inner r post ∈ w.tr → pre.active = some (.der d) → (pre.ders d).conn = true) :
    listeners w.c.host l = [] := by
  obtain ⟨hr, hf, _, ht⟩ := flushed_run h
  have hw := hr.wi
  have hh : Held P.env.nd (mqRecord l) w := by rw [h.eq]; exact run_held P _ _
  have hlive := hh.2.resolve_right fun ⟨pre, i, r, post, d, h1, h2, h3⟩ => by rw [hs pre i r post d h1 h2] at h3; cases h3
  rw [listeners_count hw.host hl]
  have : w.c.idle (mqRecord l) := by
    refine ⟨fun x hx => ?_, by simp [ht]⟩
    rcases hw.live _ hx with ⟨b, hb, _⟩ | ⟨_, hdep⟩
    · simp [Core.runs, hf] at hb
    · cases x with
      | der d =>
        by_cases hlt : d < P.nd
        · exact hd d (reached_connected hf (hh.1 d hlt (hlive d hx))) hdep
        · exact hn d (Nat.le_of_not_lt hlt) hdep
      | eff e =>
        obtain ⟨b, hb⟩ := hw.alive.1 _ hx
        simp only [shape, List.getElem?_map] at hb
        obtain ⟨y, hy, e1⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at e1
        exact he e ⟨y, hy, e1.2, by simpa [Core.depsOf, hy] using hdep⟩
  rw [(idle_count hw.inv _).mpr this]; rfl

/-! ### Reads of a derived after an event -/

/-- A recorded version of a record that is older than the current one makes IsDirty return true. -/
theorem checkDeps_stale {L : Lvl} (hL : L.OK E) {s u : Nat} : ∀ (l : List (Sig × Nat)) (w : St), (.ver s, u) ∈ l → u < w.c.sver s → (checkDeps L l w).1 = true
  | (x, v) :: l, w, hm, hu => by
    unfold checkDeps
    split
    · next hv =>
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        have hv : w.c.sver s = u := hv
        omega
      · exact checkDeps_stale hL l _ hm (Nat.lt_of_lt_of_le hu (sver_mono (bring_good hL x w).steps s))
    · rfl

theorem evaluate_began {L : Lvl} (hL : L.OK E) (d : Nat) (w : St) : ∃ t, (evaluate E L d w).tr = w.tr ++ .began (.der d) :: t := by
  obtain ⟨t, ht⟩ := (hL.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).steps.prefix
  refine ⟨t ++ [.ended (.der d) (L.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).1], ?_⟩
  unfold evaluate
  simp only [St.on, St.emit, St.push] at ht ⊢
  rw [← ht]; simp

/-- A read of a derived that recorded an old version of a record evaluates it. -/
theorem getDerived_stale (m : Nat) {s u d : Nat} {w : St} (hr : w.c.running (.der d) = false) (hm : (.ver s, u) ∈ (w.c.ders d).deps) (hu : u < w.c.sver s) :
    ∃ t, (getDerived (lvl E (m + 1)) d w).2.tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
  have hok := lvl_ok (E := E) (m + 1)
  unfold getDerived
  simp only [hr, Bool.false_eq_true, ite_false]
  generalize hw1 : (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = w1
  have q : Quiet w.c w1.c := by
    rw [← hw1]; simp only [St.on]; split
    · exact (Quiet.note _ _).trans (Quiet.setConn _ _ _)
    · exact Quiet.note _ _
  have ht1 : w1.tr = w.tr := by rw [← hw1]; rfl
  have hr1 : w1.c.running (.der d) = false := (running_congr' q.runs _).trans hr
  obtain ⟨t, ht, hb⟩ : ∃ t, ((lvl E (m + 1)).refresh d w1).tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
    show ∃ t, (refresh E (lvl E m) d w1).tr = w.tr ++ t ∧ _
    unfold refresh
    simp only [hr1, Bool.false_eq_true, ite_false]
    split
    · obtain ⟨t, h⟩ := evaluate_began (E := E) (lvl_ok m) d w1
      exact ⟨_, by rw [h, ht1], List.mem_cons_self⟩
    · rw [checkDeps_stale (E := E) (lvl_ok m) (s := s) (u := u) _ w1 (by rw [(q.ders d).2.2]; exact hm) (by rw [q.sver]; exact hu)]
      simp only [ite_true]
      obtain ⟨t', h'⟩ := (checkDeps_good (E := E) (lvl_ok m) (w1.c.ders d).deps w1).steps.prefix
      obtain ⟨t, h⟩ := evaluate_began (E := E) (lvl_ok m) d (checkDeps (lvl E m) (w1.c.ders d).deps w1).2
      exact ⟨t' ++ .began (.der d) :: t, by rw [h, ← h', ht1]; simp, by simp⟩
  have h3 : ∀ b : Bool, ∃ t, (if b = true then (lvl E (m + 1)).connect d ((lvl E (m + 1)).refresh d w1) else (.ok .undef, (lvl E (m + 1)).refresh d w1)).2.tr = w.tr ++ t ∧
      .began (.der d) ∈ t := by
    intro b
    split
    · obtain ⟨t', h'⟩ := (hok.connect d ((lvl E (m + 1)).refresh d w1)).steps.prefix
      exact ⟨t ++ t', by rw [← h', ht]; simp, List.mem_append_left _ hb⟩
    · exact ⟨t, ht, hb⟩
  have h4 := h3 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)
  split <;> exact h4

/-- A derived called *subscribe* of the record `s`, that evaluation ended, an event that `s` is registered for was dispatched, and the derived was not evaluated since: it
    recorded an old version. -/
theorem event_stale {w : St} (hr : Run P init w) (hv : P.variant = .client) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core} {s d : Nat}
    {inner : List Ev} {r r' : Res} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (h2 : .began (.der d) ∉ t2)
    (hrun : w.c.running (.der d) = false) : ∃ u, (.ver s, u) ∈ (w.c.ders d).deps ∧ u < w.c.sver s := by
  rcases fire_reaches hr hv ho ht hs hx h1 with ⟨a, p1, p2, z, rfl, h3⟩ | h3
  · simp only [List.mem_append, List.mem_cons, not_or] at h2
    exact outdated hr.steps (t0 := t0) (post := post) (inner := inner) (r := r) (t1 := t1 ++ .hosted pre' (.fire tgt) :: a) (t2 := z)
      (ev := .updated p1 s (.ok .undef) p2) (s := s) (x := .der d) hv (by rw [ht]; simp [List.append_assoc]) hx
      (by simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨h1, by simp, h3⟩) h2.2.2 ⟨r', List.mem_append_left _ he⟩ rfl hrun
  · exact h3 h2

/-- lib.reactivity.mediaquery.reactive, for a derived that is read after the event, by any code (in an effect, in `untrack`, outside every reaction): in a state `w` that a program reaches, the
    derived read `current` (or an export of `svelte/reactivity/window`), that evaluation ended, the event was dispatched, and the derived was not evaluated since. Then a read
    of the derived evaluates it before it returns. -/
theorem event_reread_derived {w : St} (hr : Run P init w) (hv : P.variant = .client) (ho : .overflow ∉ w.tr) {t0 t1 t2 : List Ev} {pre post pre' : Core} {s d : Nat}
    {inner : List Ev} {r r' : Res} {tgt : Target}
    (ht : w.tr = t0 ++ .subscribed pre s inner r post :: t1 ++ .hosted pre' (.fire tgt) :: t2) (hs : (tgt, .update s) ∈ wants s)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) (h2 : .began (.der d) ∉ t2)
    (hrun : w.c.running (.der d) = false) (m : Nat) (k : Res → UCode) :
    ∃ a w' t, exec P.env (lvl P.env (m + 1)) ((UCode.derived d k).code P.variant) w = exec P.env (lvl P.env (m + 1)) ((k a).code P.variant) w' ∧
      w'.tr = w.tr ++ t ∧ .began (.der d) ∈ t := by
  obtain ⟨u, h3, h4⟩ := event_stale hr hv ho ht hs hx h1 he h2 hrun
  obtain ⟨t, h5, h6⟩ := getDerived_stale (E := P.env) m hrun h3 h4
  exact ⟨_, _, t, rfl, h5, h6⟩

/-- lib.reactivity.mediaquery.reactive, for a derived that no effect needs to depend on. In a program without a stack overflow, a derived read `current` of the object with the
    list `l`, that evaluation ended, and the list fired `change`. If code outside every reaction then reads the derived, the derived has been
    evaluated again after the event at the latest during that read. -/
theorem change_reread_derived (hv : P.variant = .client) {p : List UStmt} {k : Res → UCode} {d : Nat}
    (ho : .overflow ∉ (runP P (p ++ [.act (.derived d k)])).tr) {t0 t1 t2 : List Ev} {pre post pre' : Core} {l : Nat} {inner : List Ev} {r r' : Res}
    (ht : (runP P p).tr = t0 ++ .subscribed pre (mqRecord l) inner r post :: t1 ++ .hosted pre' (.fire (.list l)) :: t2)
    (hx : pre.active = some (.der d)) (h1 : .began (.der d) ∉ t1) (he : .ended (.der d) r' ∈ t1) :
    .began (.der d) ∈ t2 ∨ ∃ t, (runP P (p ++ [.act (.derived d k)])).tr = (runP P p).tr ++ t ∧ .began (.der d) ∈ t := by
  have e : runP P (p ++ [.act (.derived d k)]) = step P.env (runP P p) (.act ((UCode.derived d k).code P.variant)) := by
    unfold runP Prog.stmts run
    rw [List.map_append, ← List.cons_append, List.foldl_append]; rfl
  have hpre := (step_good (E := P.env) (runP P p) (.act ((UCode.derived d k).code P.variant)) (run_steps P.env (P.stmts p)).2).1.prefix
  rw [e] at ho ⊢
  have ho' : .overflow ∉ (runP P p).tr := fun h => ho (hpre.subset h)
  by_cases h2 : .began (.der d) ∈ t2
  · exact .inl h2
  right
  have hrun : (runP P p).c.running (.der d) = false := running_nil (run_steps P.env (P.stmts p)).2 _
  have hr := runP_run P p
  unfold step at ho ⊢
  dsimp only at ho ⊢
  cases hd : P.env.depth with
  | zero => rw [hd] at ho; exact absurd (by simp [lvl, St.emit]) ho
  | succ m =>
    rw [hd] at ho
    cases m with
    | zero =>
      -- the refresh of the derived finds a full call stack
      refine absurd ?_ ho
      have h3 : .overflow ∈ (getDerived (lvl P.env 0) d (runP P p)).2.tr := by
        unfold getDerived
        simp only [hrun, Bool.false_eq_true, ite_false]
        have h4 : ∀ (b : Bool) (w1 : St), .overflow ∈ ((if b = true then (lvl P.env 0).connect d ((lvl P.env 0).refresh d w1) else (.ok .undef, (lvl P.env 0).refresh d w1) : Res × St)).2.tr := by
          intro b w1; split <;> simp [lvl, St.emit]
        split <;> exact h4 _ _
      obtain ⟨t, h4⟩ := (exec_good (E := P.env) (lvl_ok 0) ((k (getDerived (lvl P.env 0) d (runP P p)).1).code P.variant) (getDerived (lvl P.env 0) d (runP P p)).2).steps.prefix
      have h5 : .overflow ∈ ((lvl P.env (0 + 1)).call ((UCode.derived d k).code P.variant) (runP P p)).2.tr := by
        show .overflow ∈ (exec P.env (lvl P.env 0) ((k (getDerived (lvl P.env 0) d (runP P p)).1).code P.variant) (getDerived (lvl P.env 0) d (runP P p)).2).2.tr
        rw [← h4]; exact List.mem_append_left _ h3
      exact List.mem_append_left _ h5
    | succ m =>
      obtain ⟨a, w', t, h3, h4, h5⟩ := event_reread_derived hr hv ho' ht (by rw [wants_mq]; exact List.mem_singleton.mpr rfl) hx h1 he h2 hrun m k
      obtain ⟨t', h6⟩ := (exec_good (E := P.env) (lvl_ok (m + 1)) ((k a).code P.variant) w').steps.prefix
      have h7 : (lvl P.env (m + 1 + 1)).call ((UCode.derived d k).code P.variant) (runP P p) = _ := h3
      rw [h7]
      generalize exec P.env (lvl P.env (m + 1)) ((k a).code P.variant) w' = q at h6 ⊢
      refine ⟨t ++ t' ++ [.acted q.1], ?_, List.mem_append_left _ (List.mem_append_left _ h5)⟩
      simp only [St.emit]
      rw [← h6, h4]; simp only [List.append_assoc]

end Pkg20StdlibReactivity07
end SvelteStdlib
