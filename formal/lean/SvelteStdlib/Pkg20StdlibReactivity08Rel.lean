/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-08: every operation of the runtime keeps the invariant `HI`, so
  it holds after every program that the command `from-store` runs (`runP_hi`).
-/
import SvelteStdlib.Pkg20StdlibReactivity08Inv

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity08
namespace From

open Pkg20StdlibReactivity06
open Pkg20StdlibReactivity07 (Host HostOp Target Callback Reg owned shape Alive put_self)

variable {P : Prog}

/-- The invariant is kept, and no effect is made or destroyed. -/
def R (P : Prog) (a b : St) : Prop := HI P none a → HI P none b ∧ shape b.c = shape a.c

theorem R.refl (a : St) : R P a a := fun h => ⟨h, rfl⟩
theorem R.trans {a b d : St} (h1 : R P a b) (h2 : R P b d) : R P a d := fun h =>
  ⟨(h2 (h1 h).1).1, (h2 (h1 h).1).2.trans (h1 h).2⟩
theorem R.calm {a b : St} (q : Calm a b) : R P a b := fun h => ⟨h.calm q, q.shape⟩
theorem R.aside {a b : St} (q : Aside a b) : R P a b := .calm q.calm

/-! ### Subscriptions -/

/-- Step 2.c of createSubscriber: the state after the run of effectFn, before the end of *subscribe*. -/
theorem effectFn_hi (n : Nat) (x : Rx) (s : Nat) (w : St) (h : HI P none w) (ha : Alive w.c x) :
    HI P (some (x, s)) (effectFn P.env (lvl P.env n) x s w).2 ∧ shape (effectFn P.env (lvl P.env n) x s w).2.c = shape w.c ∧
    (∃ t, (effectFn P.env (lvl P.env n) x s w).2.tr = w.tr ++ t ∧ ∀ y, .began y ∉ t) ∧
    (effectFn P.env (lvl P.env n) x s w).2.c.ders = w.c.ders ∧ (effectFn P.env (lvl P.env n) x s w).2.c.effs = w.c.effs ∧
    (∀ p ∈ (effectFn P.env (lvl P.env n) x s w).2.c.live, p ∈ w.c.live ∨ p = (x, s)) ∧
    (∀ a, (effectFn P.env (lvl P.env n) x s w).1 = .ok a → 0 < (effectFn P.env (lvl P.env n) x s w).2.c.count s) := by
  -- a failed call of the start function
  have failed : ∀ (w1 : St) (i : List Ev) (e : Err), Aside w w1 → let w2 := (w1.on ({ · with untracking := w.c.untracking })).emit (.started s [.update s] i (.error e))
      HI P (some (x, s)) w2 ∧ shape w2.c = shape w.c ∧ (∃ t, w2.tr = w.tr ++ t ∧ ∀ y, .began y ∉ t) ∧ w2.c.ders = w.c.ders ∧ w2.c.effs = w.c.effs ∧
      ∀ p ∈ w2.c.live, p ∈ w.c.live ∨ p = (x, s) := by
    intro w1 i e q w2
    have h1 := h.calm q.calm
    obtain ⟨t, e1, e2⟩ := q.calm.tr
    have hb : ∀ y, .began y ∉ [Ev.started s [.update s] i (.error e)] := by simp
    refine ⟨⟨h1.regs, fun s' => ?_, fun p hp => ⟨.inl ?_, (h1.live p hp).2⟩, fun p hp => (h1.susp p hp).append (hb _), h1.runs, h1.bodies, h1.probe, h1.trace.append (by simp)⟩, q.calm.shape,
      ⟨t ++ [_], by show w1.tr ++ [_] = _; rw [e1, List.append_assoc], fun y hy => ?_⟩, q.ders, q.effs, fun p hp => .inl (q.live ▸ hp)⟩
    · show active s' (w1.tr ++ [_]) = true ↔ _
      rw [active_append]; exact h1.act s'
    · exact ((h1.live p hp).1.resolve_right (by simp)).append (hb _)
    · rcases List.mem_append.mp hy with hy | hy
      · exact e2.calm _ hy
      · exact hb y hy
  unfold effectFn
  by_cases h0 : w.c.count s = 0
  · simp only [h0, ite_true]
    cases n with
    | zero =>
      have := failed (w.emit .overflow) ([.overflow]) .overflow ⟨⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [_], rfl, seg_one (by simp [calm]) (by simp)⟩, rfl, rfl, rfl⟩
      simp only [lvl, St.emit, St.on, List.drop_left] at this ⊢
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := this
      exact ⟨a1, a2, a3, a4, a5, a6, fun a h => by cases h⟩
    | succ n =>
      obtain ⟨w1, q, hw⟩ := start_exec (E := P.env) (lvl P.env n) P.toWorld s (w.on ({ · with untracking := true }))
      have q : Aside w w1 := (calm_untracking w true).trans q
      rcases hw with ⟨e, hw⟩ | ⟨hs0, hw⟩
      · have hw : (lvl P.env (n + 1)).call (P.env.start s [.update s]) (w.on ({ · with untracking := true })) = _ := hw
        rw [hw]
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := failed w1 (w1.tr.drop w.tr.length) e q
        exact ⟨a1, a2, a3, a4, a5, a6, fun a h => by cases h⟩
      · have hw : (lvl P.env (n + 1)).call (P.env.start s [.update s]) (w.on ({ · with untracking := true })) = _ := hw
        rw [hw]
        have h1 := h.calm q.calm
        obtain ⟨t, e1, e2⟩ := q.calm.tr
        have hc : w1.c.count s = 0 := by rw [q.calm.count]; exact h0
        have hr := h1.regs.start hc
        dsimp only
        generalize (w1.browser (.listen (.list (P.source s)) (.update s))).tr.drop w.tr.length = i
        have hb : ∀ y, .began y ∉ [Ev.hosted w1.c (.listen (.list (P.source s)) (.update s)), Ev.started s [.update s] i (.ok (.off [w1.c.host.next]))] := by simp
        have ht : ∀ l : List Ev, l ++ [Ev.hosted w1.c (.listen (.list (P.source s)) (.update s))] ++ [Ev.started s [.update s] i (.ok (.off [w1.c.host.next]))] =
          l ++ [Ev.hosted w1.c (.listen (.list (P.source s)) (.update s)), Ev.started s [.update s] i (.ok (.off [w1.c.host.next]))] := by simp
        refine ⟨⟨?_, fun s' => ?_, fun p hp => ?_, fun p hp => ?_, h1.runs, h1.bodies, ?_, ?_⟩, q.calm.shape, ⟨t ++ [Ev.hosted w1.c (.listen (.list (P.source s)) (.update s)), Ev.started s [.update s] i (.ok (.off [w1.c.host.next]))], ?_, fun y hy => ?_⟩, q.ders, q.effs, fun p hp => ?_, fun a _ => ?_⟩
        · show RegOK P.toWorld _ (put w1.c.count s (w1.c.count s + 1)) (put w1.c.stop s _)
          rw [hc]; exact hr
        · show active s' (w1.tr ++ [_] ++ [_]) = true ↔ 0 < put w1.c.count s (w1.c.count s + 1) s'
          rw [ht, active_append]
          simp only [List.foldl_cons, List.foldl_nil, nextActive, put]
          by_cases hs : s = s'
          · subst hs; simp
          · simp only [hs, Ne.symm hs, ite_false]; exact h1.act s'
        · show (Called _ _ _ (w1.tr ++ [_] ++ [_]) ∨ _) ∧ _
          rw [ht]
          rcases List.mem_append.mp hp with hp | hp
          · exact ⟨.inl (((h1.live p hp).1.resolve_right (by simp)).append (hb _)), (h1.live p hp).2⟩
          · simp only [List.mem_singleton] at hp; subst hp
            exact ⟨.inr rfl, (alive_congr q.calm.shape).mpr ha⟩
        · show Called _ _ _ (w1.tr ++ [_] ++ [_])
          rw [ht]; exact (h1.susp p hp).append (hb _)
        · show put w1.c.count s (w1.c.count s + 1) 0 = 0
          simp only [put, Ne.symm hs0, ite_false]; exact h1.probe
        · show TraceOK _ _ (w1.tr ++ [_] ++ [_])
          rw [ht]; exact h1.trace.append (by simp)
        · show w1.tr ++ [_] ++ [_] = _
          rw [ht, e1, List.append_assoc]
        · rcases List.mem_append.mp hy with hy | hy
          · exact e2.calm _ hy
          · exact hb y hy
        · rcases List.mem_append.mp hp with hp | hp
          · exact .inl (q.live ▸ hp)
          · exact .inr (List.mem_singleton.mp hp)
        · show 0 < put w1.c.count s (w1.c.count s + 1) s
          simp [put]
  · simp only [h0, ite_false]
    have hpos : ∀ s', 0 < put w.c.count s (w.c.count s + 1) s' ↔ 0 < w.c.count s' := by
      intro s'; unfold put; split
      · next h => subst h; omega
      · exact Iff.rfl
    refine ⟨⟨h.regs.count hpos, fun s' => (h.act s').trans (hpos s').symm, fun p hp => ?_, h.susp, h.runs, h.bodies, ?_, h.trace⟩, rfl, ⟨[], by simp [St.on], by simp⟩, rfl, rfl, fun p hp => ?_, fun a _ => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact ⟨.inl ((h.live p hp).1.resolve_right (by simp)), (h.live p hp).2⟩
      · simp only [List.mem_singleton] at hp; subst hp; exact ⟨.inr rfl, ha⟩
    · have hs0 : 0 ≠ s := fun h' => h0 (h' ▸ h.probe)
      show put w.c.count s (w.c.count s + 1) 0 = 0
      simp only [put, hs0, ite_false]; exact h.probe
    · exact (List.mem_append.mp hp).imp id List.mem_singleton.mp
    · show 0 < put w.c.count s (w.c.count s + 1) s
      simp [put]

/-- An event that begins no run and is no start and no end of a subscription. -/
theorem HI.emit {ex : Option (Rx × Nat)} {w : St} (h : HI P ex w) (ev : Ev) (h1 : ∀ s p, nextActive s p ev = p) (h2 : ∀ x, ev ≠ .began x)
    (h3 : ∀ p, ex = some p → Called P.env p.1 p.2 (w.tr ++ [ev])) (h4 : ∀ pre g, ev ≠ .hosted pre (.fire g))
    (h5 : ∀ pre s i a post, ev = .subscribed pre s i (.ok a) post → P.variant = .client → pre.active ≠ none → 0 < w.c.count s) (h6 : ∀ s f, ev ≠ .released s f) : HI P none (w.emit ev) := by
  have hb : ∀ y, .began y ∉ [ev] := fun y hy => h2 y (List.mem_singleton.mp hy).symm
  refine ⟨h.regs, fun s => ?_, fun p hp => ⟨.inl ?_, (h.live p hp).2⟩, fun p hp => (h.susp p hp).append (hb _), h.runs, h.bodies, h.probe, h.trace.delivers.append (by simpa using h4), ?_, ?_⟩
  · show active s (w.tr ++ [ev]) = true ↔ _
    rw [active_append, List.foldl_cons, List.foldl_nil, h1]; exact h.act s
  · rcases (h.live p hp).1 with h' | h'
    · exact h'.append (hb _)
    · exact h3 p h'
  · intro t1 pre s i a post t2 e hv hx
    rcases append_split' e with ⟨u, e1, _⟩ | ⟨u, e1, e2⟩
    · exact h.trace.subs t1 pre s i a post u e1 hv hx
    · cases u with
      | nil =>
        rw [List.append_nil] at e1
        rw [e1]; exact (h.act s).mpr (h5 pre s i a post (by simp only [List.nil_append, List.cons.injEq] at e2; exact e2.1) hv hx)
      | cons _ u => simp at e2
  · intro t1 s f t2 e
    obtain ⟨u, h', _⟩ := append_split e (by simpa using (h6 s f).symm)
    exact h.trace.idle t1 s f u h'

theorem active_head {c : Core} {x : Rx} (h : c.active = some x) : c.untracking = false ∧ ∃ f fs, c.frames = f :: fs ∧ f.rx = x := by
  unfold Core.active at h
  cases hu : c.untracking <;> simp [hu] at h
  obtain ⟨f, hf, rfl⟩ := h
  cases hw : c.frames with
  | nil => simp [hw] at hf
  | cons g gs => simp [hw] at hf; subst hf; exact ⟨rfl, g, gs, rfl, rfl⟩

theorem called_after {E : Env} (hv : E.variant = .client) {x : Rx} {s : Nat} {t : List Ev} {pre post : Core} {inner : List Ev} {r : Res} (hx : pre.active = some x) :
    Called E x s (t ++ [.subscribed pre s inner r post]) := by
  unfold Called phase
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, next, hv, hx, true_and]
  split
  · decide
  · next h => exact h

/-- *subscribe* with its event, as `exec` performs it. -/
theorem subscribed_rel (n : Nat) (s : Nat) (w : St) (i : List Ev) (post : Core) :
    R P w ((subscribe P.env (lvl P.env n) s w).2.emit (.subscribed w.c s i (subscribe P.env (lvl P.env n) s w).1 post)) := by
  intro h
  unfold subscribe
  split
  · next x hv hx =>
    have q : Aside w _ := calm_record w (.ver s)
    have h1 := h.calm q.calm
    obtain ⟨_, f, fs, hf, hfx⟩ := active_head hx
    have ha : Alive (w.on (·.record (.ver s))).c x := (alive_congr q.calm.shape).mpr (hfx ▸ h.runs f (by rw [hf]; exact List.mem_cons_self))
    obtain ⟨h2, h3, _, _, _, _, h4⟩ := effectFn_hi (P := P) n x s _ h1 ha
    exact ⟨h2.emit _ (fun _ _ => rfl) (by simp) (fun p hp => by cases hp; exact called_after hv hx) (by simp) (fun pre s' i' a post' e _ _ => by injection e with e1 e2 e3 e4 e5; subst e2; exact h4 _ e4) (by simp), h3.trans q.calm.shape⟩
  · next hn => exact ⟨h.emit _ (fun _ _ => rfl) (by simp) (fun p hp => by cases hp) (by simp) (fun pre s' i' a post' e hv hx => by
      injection e with e1; subst e1
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hx
      exact (hn x hv hx).elim) (by simp), rfl⟩

/-! ### Deriveds -/

structure LvlR (P : Prog) (L : Lvl) : Prop where
  call : ∀ (u : UCode) w, R P w (L.call (u.code P.toWorld) w).2
  refresh : ∀ d w, R P w (L.refresh d w)
  connect : ∀ d w, R P w (L.connect d w).2

theorem calm_dropOwned (w : St) (x : Rx) : Calm w (w.on (·.dropOwned x)) :=
  ⟨fun _ _ _ H => H, rfl, rfl, fun _ h => (List.mem_filter.mp h).1, fun _ h => .inl (List.mem_filter.mp h).1, fun f h => ⟨f, h, rfl⟩, rfl, [], by simp [St.on], seg_nil _⟩

theorem calm_settle (E : Env) (w : St) : Calm w (w.on (·.settle E)) := by
  have q := Pkg20StdlibReactivity07.Calm.settle E w.c
  refine ⟨fun _ _ _ H => by show RegOK _ (w.c.settle E).host _ _; rw [q.host]; exact H, q.count, q.stop, q.live, q.susp, fun f h => ⟨f, ?_, rfl⟩, q.effs, [], by simp [St.on], seg_nil _⟩
  rw [← (settle_frames E w.c).1]; exact h

/-- A run starts: its render effects are destroyed first. -/
theorem push_hi (x : Rx) (b : Bool) (w : St) (h : HI P none w) (ha : Alive w.c x) : HI P none ((w.on (·.dropOwned x)).push x b) := by
  have h1 := h.calm (calm_dropOwned w x)
  refine ⟨h1.regs, fun s => ?_, fun p hp => ⟨.inl ?_, (h1.live p hp).2⟩, fun p hp => ?_, fun f hf => ?_, h1.bodies, h1.probe, h1.trace.append (by simp)⟩
  · show active s (w.tr ++ [_]) = true ↔ _
    rw [active_append]; exact h1.act s
  · have hx : p.1 ≠ x := by simpa using (List.mem_filter.mp hp).2
    exact ((h1.live p hp).1.resolve_right (by simp)).append (by simpa using hx)
  · have hx : Rx.der p.1 ≠ x := by simpa using (List.mem_filter.mp hp).2
    exact (h1.susp p hp).append (by simpa using hx)
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · exact h1.runs f hf

/-- A run of a reaction. -/
theorem run_rel {L : Lvl} (hok : L.OK P.env) (hL : LvlR P L) (x : Rx) (b : Bool) (u : UCode) (w : St) (ha : Alive w.c x)
    (g : Res → Core → Core)
    (hg : ∀ r (w' : St) f fs, w'.c.frames = f :: fs → f.rx = x → R P w' ((w'.on (g r)).emit (.ended x r))) :
    R P w (((L.call (u.code P.toWorld) ((w.on (·.dropOwned x)).push x b)).2.on (g (L.call (u.code P.toWorld) ((w.on (·.dropOwned x)).push x b)).1)).emit
      (.ended x (L.call (u.code P.toWorld) ((w.on (·.dropOwned x)).push x b)).1)) := by
  intro h
  have h1 := push_hi x b w h ha
  have h2 := hL.call u _ h1
  obtain ⟨f, hf, h3, _⟩ := (hok.call (u.code P.toWorld) ((w.on (·.dropOwned x)).push x b)).same.cons _ _ rfl
  have h4 := hg (L.call (u.code P.toWorld) ((w.on (·.dropOwned x)).push x b)).1 _ f _ hf h3 h2.1
  exact ⟨h4.1, h4.2.trans h2.2⟩

theorem commitDer_rel (d : Nat) (r : Res) (u : Bool) (w : St) (f : Frame) (fs : List Frame) (hf : w.c.frames = f :: fs) :
    R P w ((w.on (·.commitDer d r u)).emit (.ended (.der d) r)) := by
  refine .calm ⟨fun _ _ _ H => ?_, ?_, ?_, fun p hp => ?_, fun p hp => .inl ?_, fun g hg => ⟨g, ?_, rfl⟩, ?_, [_], rfl, seg_one (by simp [calm]) (by simp)⟩
  all_goals simp only [St.on, St.emit, Core.commitDer, hf] at *
  · exact H
  · exact hp
  · exact hp
  · exact List.mem_cons_of_mem _ hg
  · rfl

theorem commitEff_rel (e : Nat) (r : Res) (u : Bool) (w : St) (f : Frame) (fs : List Frame) (hf : w.c.frames = f :: fs) :
    R P w ((w.on (·.commitEff e u)).emit (.ended (.eff e) r)) := by
  refine .calm ⟨fun _ _ _ H => ?_, ?_, ?_, fun p hp => ?_, fun p hp => .inl ?_, fun g hg => ⟨g, ?_, rfl⟩, ?_, [_], rfl, seg_one (by simp [calm]) (by simp)⟩
  all_goals simp only [St.on, St.emit, Core.commitEff, hf] at *
  · exact H
  · exact hp
  · exact hp
  · exact List.mem_cons_of_mem _ hg
  · unfold shape
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_modify]
    by_cases hi : e = i <;> cases w.c.effs[i]? <;> simp [hi]

theorem evaluate_rel {L : Lvl} (hok : L.OK P.env) (hL : LvlR P L) (d : Nat) (w : St) : R P w (evaluate P.env L d w) :=
  (run_rel hok hL (.der d) (P.der d).1 (P.der d).2 w trivial (fun r c => c.commitDer d r w.c.untracking)
    (fun r w' f fs h1 _ => commitDer_rel d r _ w' f fs h1)).trans (.calm (calm_settle _ _))

theorem bring_rel {L : Lvl} (hL : LvlR P L) (x : Sig) (w : St) : R P w (bring L x w) := by
  unfold bring; split
  · exact hL.refresh _ w
  · exact .refl w

theorem checkDeps_rel {L : Lvl} (hL : LvlR P L) : ∀ l w, R P w (checkDeps L l w).2
  | [], w => .refl w
  | (x, u) :: l, w => by
    unfold checkDeps; split
    · exact (bring_rel hL x w).trans (checkDeps_rel hL l _)
    · exact bring_rel hL x w

theorem refresh_rel {L : Lvl} (hok : L.OK P.env) (hL : LvlR P L) (d : Nat) (w : St) : R P w (refresh P.env L d w) := by
  unfold refresh
  split
  · exact .refl w
  · split
    · exact evaluate_rel hok hL d w
    · have hd := checkDeps_rel hL (w.c.ders d).deps w
      dsimp only
      split
      · exact hd.trans (evaluate_rel hok hL d _)
      · exact hd

/-- ResumeOwnedEffects: the suspended render effects of a derived run again. -/
theorem resume_rel (n : Nat) (d : Nat) : ∀ (l : List Nat) (w : St), HI P none w → (∀ s ∈ l, Called P.env (.der d) s w.tr) →
    HI P none (each (effectFn P.env (lvl P.env n) (.der d)) l w).2 ∧ shape (each (effectFn P.env (lvl P.env n) (.der d)) l w).2.c = shape w.c
  | [], w, h, _ => ⟨h, rfl⟩
  | s :: l, w, h, hl => by
    obtain ⟨h1, h2, ⟨t, h3, h4⟩, _⟩ := effectFn_hi (P := P) n (.der d) s w h trivial
    have hc : ∀ s' ∈ s :: l, Called P.env (.der d) s' (effectFn P.env (lvl P.env n) (.der d) s w).2.tr := fun s' hs => by
      rw [h3]; exact (hl s' hs).append (h4 _)
    have h5 : HI P none (effectFn P.env (lvl P.env n) (.der d) s w).2 :=
      { h1 with live := fun p hp => ⟨.inl ((h1.live p hp).1.elim id fun e => by cases e; exact hc s List.mem_cons_self), (h1.live p hp).2⟩ }
    unfold each
    split
    · next heq =>
      rw [heq] at h5 h2 hc
      obtain ⟨a1, a2⟩ := resume_rel n d l _ h5 (fun s hs => hc s (List.mem_cons_of_mem _ hs))
      exact ⟨a1, a2.trans h2⟩
    · next heq => rw [heq] at h5 h2; exact ⟨h5, h2⟩

theorem each_rel {α : Type} (g : α → Act) (h : ∀ a w, R P w (g a w).2) : ∀ l w, R P w (each g l w).2
  | [], w => .refl w
  | a :: l, w => by
    unfold each
    have := h a w
    split
    · next heq => rw [heq] at this; exact this.trans (each_rel g h l _)
    · next heq => rw [heq] at this; exact this

theorem connect_rel (n : Nat) (hL : LvlR P (lvl P.env n)) (d : Nat) (w : St) : R P w (connect P.env (lvl P.env n) d w).2 := by
  intro h
  unfold connect
  split
  · exact ⟨h, rfl⟩
  · dsimp only
    have h0 := R.calm (P := P) (a := w) (b := w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) })
      ⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl (List.mem_filter.mp h).1, fun f h => ⟨f, h, rfl⟩, rfl, [], by simp [St.on], seg_nil _⟩ h
    have h1 := resume_rel n d ((w.c.susp.filter (·.1 = d)).map (·.2)) (w.on fun c => { (c.setConn d true) with susp := c.susp.filter (·.1 ≠ d) }) h0.1 (by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      have h2 : p.1 = d := by simpa using h2
      have := h.susp p h1
      rwa [h2] at this)
    split
    · next heq => rw [heq] at h1; exact ⟨h1.1, h1.2.trans h0.2⟩
    · next w2 heq =>
      rw [heq] at h1
      have h2 := each_rel (P := P) (fun d w => if (w.c.ders d).conn then (.ok .undef, w) else (lvl P.env n).connect d w) (fun a w => by
        split
        · exact .refl w
        · exact hL.connect a w) (derDeps (w2.c.ders d).deps) w2 h1.1
      exact ⟨h2.1, h2.2.trans (h1.2.trans h0.2)⟩

theorem getDerived_rel {L : Lvl} (hL : LvlR P L) (d : Nat) (w : St) : R P w (getDerived L d w).2 := by
  have hrec : ∀ w : St, R P w (w.on (·.record (.der d))) := fun w => .aside (calm_record w _)
  unfold getDerived
  split
  · exact hrec w
  · dsimp only
    have hn : Calm w (w.on (·.note d)) := by
      refine ⟨fun _ _ _ H => ?_, ?_, ?_, fun p hp => ?_, fun p hp => .inl ?_, fun f hf => ?_, ?_, [], by simp [St.on], seg_nil _⟩
      all_goals simp only [St.on, Core.note] at *
      · split <;> exact H
      · split <;> rfl
      · split <;> rfl
      · split at hp <;> exact hp
      · split at hp <;> exact hp
      · split at hf
        · exact ⟨f, hf, rfl⟩
        · cases hw : w.c.frames with
          | nil => simp [hw, onTop] at hf
          | cons g gs =>
            simp only [hw, onTop, List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact ⟨g, List.mem_cons_self, rfl⟩
            · exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
      · split <;> rfl
    have h0 : R P w (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) := by
      split
      · exact .calm (hn.trans ⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [], by simp [St.on], seg_nil _⟩)
      · exact .calm hn
    generalize (w.on fun c => if (w.c.readerConnected && !(w.c.ders d).conn) = true then (c.note d).setConn d true else c.note d) = w1 at h0
    have h1 := h0.trans (hL.refresh d w1)
    generalize L.refresh d w1 = w2 at h1
    have h2 : ∀ b : Bool, R P w (if b = true then L.connect d w2 else (.ok .undef, w2)).2 := by
      intro b
      split
      · exact h1.trans (hL.connect d w2)
      · exact h1
    have h3 := (h2 (w.c.readerConnected && !(w.c.ders d).conn && (w.c.ders d).val.isSome)).trans (hrec _)
    split <;> exact h3

/-! ### User code -/

theorem subscribe_step (n s : Nat) (k : Res → Code) (w : St) (hk : ∀ r w, R P w (exec P.env (lvl P.env n) (k r) w).2) :
    R P w (exec P.env (lvl P.env n) (.subscribe s k) w).2 := (subscribed_rel n s w _ _).trans (hk _ _)

theorem get_rel (n t : Nat) (k : Res → Code) (w : St) (hk : ∀ r w, R P w (exec P.env (lvl P.env n) (k r) w).2) :
    R P w (exec P.env (lvl P.env n) (P.get t k) w).2 := by
  obtain ⟨w1, r, h1, h2⟩ := get_calm (E := P.env) (lvl P.env n) P.toWorld t w
  rw [h1]; exact (R.aside h2).trans (hk _ _)

theorem exec_rel (n : Nat) (hL : LvlR P (lvl P.env n)) : ∀ (u : UCode) (w : St), R P w (exec P.env (lvl P.env n) (u.code P.toWorld) w).2 := by
  intro u
  induction u with
  | ret a => exact fun w => .refl w
  | throw e => exact fun w => .refl w
  | state x k ih => exact fun w => (R.aside (calm_record w (.st x))).trans (ih _ _)
  | write x a k ih => exact fun w => (R.aside (calm_write x a w)).trans (ih _ _)
  | derived d k ih => exact fun w => (getDerived_rel hL d w).trans (ih _ _)
  | ext x k ih => exact fun w => ih _ w
  | assign x a k ih => exact fun w => (R.aside (calm_exts w x a)).trans (ih _)
  | untrack b k ihb ih =>
    exact fun w => (((R.aside (calm_untracking w true)).trans (ihb _)).trans (R.aside (calm_untracking _ w.c.untracking))).trans (ih _ _)
  | current i k ih =>
    intro w
    refine subscribe_step n 0 _ w fun r w => ?_
    cases r with
    | ok a => exact get_rel n _ _ w ih
    | error e =>
      refine subscribe_step n (bridge i) _ w fun r w => ?_
      cases r with
      | error e => exact ih _ w
      | ok a => exact (R.aside (calm_event .look (by simp) rfl rfl)).trans (ih _ _)
  | setCurrent i v k ih =>
    intro w
    unfold UCode.code World.assign
    cases (P.stores (P.of i)).set with
    | none => exact ih _ w
    | some f =>
      obtain ⟨w1, r, h1, h2⟩ := callStore_calm (E := P.env) (lvl P.env n) (P.of i) (f v) w
      dsimp only
      rw [h1]; exact (R.aside h2).trans (ih _ _)
  | get t k ih => exact fun w => get_rel n t _ w ih
  | store t c k ih =>
    intro w
    obtain ⟨w1, r, h1, h2⟩ := callStore_calm (E := P.env) (lvl P.env n) t c w
    unfold UCode.code
    rw [h1]; exact (R.aside h2).trans (ih _ _)

theorem overflow_calm (w : St) : Calm w (w.emit .overflow) :=
  ⟨fun _ _ _ H => H, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun f h => ⟨f, h, rfl⟩, rfl, [_], rfl, seg_one (by simp [calm]) (by simp)⟩

theorem lvl_rel : ∀ n, LvlR P (lvl P.env n)
  | 0 => ⟨fun _ w => .calm (overflow_calm w), fun _ w => .calm (overflow_calm w), fun _ w => .calm (overflow_calm w)⟩
  | n + 1 => ⟨exec_rel n (lvl_rel n), refresh_rel (lvl_ok n) (lvl_rel n), connect_rel n (lvl_rel n)⟩

/-! ### Effects, tasks, flushes, programs -/

theorem runEff_rel (e : Nat) (b : Code) (w : St) (ha : (shape w.c)[e]? = some (b, true)) : R P w (runEff P.env e b w) := by
  intro h
  obtain ⟨y, hy, e1⟩ := List.mem_map.mp (List.mem_of_getElem? ha)
  obtain ⟨u, hu⟩ := h.bodies y hy
  have : b = u.code P.toWorld := (congrArg Prod.fst e1).symm.trans hu
  subst this
  exact ((run_rel (lvl_ok P.env.depth) (lvl_rel P.env.depth) (.eff e) true u w ⟨_, ha⟩ (fun _ c => c.commitEff e w.c.untracking)
    (fun r w' f fs h1 _ => commitEff_rel e r _ w' f fs h1)).trans (.calm (calm_settle _ _))) h

theorem visit_rel (e : Nat) (w : St) : R P w (visit P.env w e) := by
  unfold visit
  split
  · exact .refl w
  · next x hx =>
    split
    · next ha =>
      have hsh : (shape w.c)[e]? = some (x.body, true) := by simp [shape, hx, ha]
      split
      · have hd := checkDeps_rel (lvl_rel (P := P) P.env.depth) x.deps w
        dsimp only
        intro h
        split
        · have h2 := runEff_rel (P := P) e x.body _ (by rw [(hd h).2]; exact hsh) (hd h).1
          exact ⟨h2.1, h2.2.trans (hd h).2⟩
        · exact hd h
      · exact runEff_rel e _ _ hsh
    · exact .refl w

theorem pass_rel (w : St) : R P w (pass P.env w) := by
  unfold pass
  generalize List.range w.c.effs.length = l
  induction l generalizing w with
  | nil => exact .refl w
  | cons e l ih => exact (visit_rel e w).trans (ih _)

/-- A queued task: the last one of a record calls the function that `subscribe` returned. -/
theorem runTask_rel (w : St) (hs : Steps P.env init w) (hf : w.c.frames = []) : R P w (runTask w) := by
  intro h
  unfold runTask
  split
  · exact ⟨h, rfl⟩
  · next s ts ht =>
    simp only [St.on, put, ite_true]
    by_cases h0 : w.c.count s - 1 = 0
    · simp only [h0, ite_true]
      have fin : ∀ (l : List Ev) (f : Option Val) (g : Host Val), (∀ ev ∈ l, calm ev ∧ (∀ pre g, ev ≠ .hosted pre (.fire g)) ∧ ∀ x p, nextOpen x p ev = p) → RegOK P.toWorld g (put w.c.count s 0) (put w.c.stop s none) →
          HI P none ⟨{ w.c with tasks := ts, count := fun j => if j = s then w.c.count s - 1 else w.c.count j, stop := put w.c.stop s none, sver := put w.c.sver s (w.c.sver s + 1), host := g },
            w.tr ++ l ++ [.released s f]⟩ := by
        intro l f g hl hg
        have hb : ∀ y, .began y ∉ l ++ [Ev.released s f] := fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact (hl _ hy).1
          · simp at hy
        refine ⟨?_, fun s' => ?_, fun p hp => ⟨.inl ?_, (h.live p hp).2⟩, fun p hp => ?_, h.runs, h.bodies, ?_, ?_⟩
        · simp only [h0]; exact hg
        · show active s' (w.tr ++ l ++ [_]) = true ↔ _
          rw [active_append, active_append, calm_active l _ (fun ev he => (hl ev he).1)]
          simp only [List.foldl_cons, List.foldl_nil, nextActive]
          by_cases hs : s = s'
          · subst hs; simp [h0]
          · simp only [hs, Ne.symm hs, ite_false]; exact h.act s'
        · show Called _ _ _ (w.tr ++ l ++ [_])
          rw [List.append_assoc]; exact ((h.live p hp).1.resolve_right (by simp)).append (hb _)
        · show Called _ _ _ (w.tr ++ l ++ [_])
          rw [List.append_assoc]; exact (h.susp p hp).append (hb _)
        · show (if 0 = s then w.c.count s - 1 else w.c.count 0) = 0
          split
          · exact h0
          · exact h.probe
        · refine ⟨(h.trace.delivers.append fun ev he => (hl ev he).2.1).append (by simp), (h.trace.subs.append fun ev he pre s i r post e => by subst e; exact (hl _ he).1).append (by simp), fun t1 s' f' t2 e x => ?_⟩
          rcases snoc_split e with ⟨u, hu⟩ | ⟨hu, _⟩
          · obtain ⟨u', h', _⟩ := append_split hu (fun hm => (hl _ hm).1)
            exact h.trace.idle t1 s' f' u' h' x
          · have hno : ∀ (l : List Ev) (p : Bool), (∀ ev ∈ l, ∀ x p, nextOpen x p ev = p) → l.foldl (nextOpen x) p = p := by
              intro l
              induction l with
              | nil => exact fun _ _ => rfl
              | cons ev l ih => exact fun p h => by rw [List.foldl_cons, h ev List.mem_cons_self]; exact ih p fun ev he => h ev (List.mem_cons_of_mem _ he)
            rw [← hu, opened_append, hno l _ (fun ev he => (hl ev he).2.2), (opened_steps hs).1]; exact running_nil hf x
      by_cases hc : 0 < w.c.count s
      · have hst : w.c.stop s = some (.off ((owned w.c.host s).map (·.id))) := by rw [h.regs.stop s]; simp [hc]
        simp only [hst, callVal, St.browser, St.on, St.emit]
        have := fin [.hosted { w.c with tasks := ts, count := fun j => if j = s then w.c.count s - 1 else w.c.count j } (.remove ((owned w.c.host s).map (·.id)))]
          (some (.off ((owned w.c.host s).map (·.id)))) _ (by simp [calm, nextOpen]) (h.regs.release s)
        simp only [h0] at this
        exact ⟨this, rfl⟩
      · have hst : w.c.stop s = none := by rw [h.regs.stop s]; simp [hc]
        have hz : w.c.count s = 0 := by omega
        simp only [hst, St.on, St.emit]
        have := fin [] none w.c.host (by simp) (by rw [put_self _ _ _ hz, put_self _ _ _ hst]; exact h.regs)
        simp only [h0, List.append_nil] at this
        exact ⟨this, rfl⟩
    · simp only [h0, ite_false]
      have hpos : ∀ s', (0 < if s' = s then w.c.count s - 1 else w.c.count s') ↔ 0 < w.c.count s' := by
        intro s'; split
        · next h => subst h; omega
        · exact Iff.rfl
      exact ⟨⟨h.regs.count hpos, fun s' => (h.act s').trans (hpos s').symm, h.live, h.susp, h.runs, h.bodies, by
        show (if 0 = s then w.c.count s - 1 else w.c.count 0) = 0
        have := h.probe
        split
        · next e => rw [← e] at h0 ⊢; omega
        · exact this, h.trace⟩, rfl⟩

theorem runTasks_rel : ∀ n (w : St), Steps P.env init w → w.c.frames = [] → R P w (runTasks n w)
  | 0, w, _, _ => .refl w
  | n + 1, w, hs, hf => (runTask_rel w hs hf).trans (runTasks_rel n _ (hs.trans (runTask_good w).steps) ((runTask_good (E := P.env) w).frames.trans hf))

theorem flush_rel : ∀ n (w : St), Steps P.env init w → w.c.frames = [] → R P w (flush P.env n w).2
  | 0, w, _, _ => .refl w
  | n + 1, w, hs, hf => by
    unfold flush
    have h2 := (runTasks_rel (P := P) w.c.tasks.length w hs hf).trans (pass_rel _)
    have g1 := runTasks_good (E := P.env) w.c.tasks.length w
    have g2 := g1.trans (pass_good _ (g1.frames.trans hf))
    dsimp only
    split
    · exact h2
    · exact h2.trans (flush_rel n _ (hs.trans g2.steps) (g2.frames.trans hf))

theorem step_hi (o : UStmt) (w : St) (hs : Steps P.env init w) (hf : w.c.frames = []) (h : HI P none w) : HI P none (step P.env w (o.stmt P.toWorld)) := by
  cases o with
  | act b => exact ((lvl_rel (P := P) P.env.depth).call b w h).1.emit _ (fun _ _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)
  | effect b =>
    have hsh : shape (step P.env w (UStmt.stmt P.toWorld (.effect b))).c = shape w.c ++ [(b.code P.toWorld, true)] := by simp [UStmt.stmt, step, St.on, shape]
    refine ⟨h.regs, h.act, fun p hp => ⟨(h.live p hp).1, ?_⟩, h.susp, fun f hf' => ?_, fun y hy => ?_, h.probe, h.trace⟩
    · have := (h.live p hp).2
      cases hx : p.1 with
      | der d => trivial
      | eff e =>
        rw [hx] at this
        obtain ⟨b', hb⟩ := this
        exact ⟨b', by rw [hsh, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]; exact hb⟩
    · have : f ∈ w.c.frames := hf'
      rw [hf] at this; cases this
    · rcases List.mem_append.mp hy with hy | hy
      · exact h.bodies y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact ⟨b, rfl⟩
  | destroy e =>
    have h1 := h.calm (calm_dropOwned w (.eff e))
    have h2 : HI P none ((w.on (·.dropOwned (.eff e))).on fun c => { c with effs := c.effs.modify e fun x => { x with alive := false } }) := by
      refine ⟨h1.regs, h1.act, fun p hp => ⟨(h1.live p hp).1, ?_⟩, h1.susp, fun f hf' => ?_, fun y hy => ?_, h1.probe, h1.trace⟩
      · have h3 := (h1.live p hp).2
        have h4 : p.1 ≠ .eff e := by simpa using (List.mem_filter.mp hp).2
        cases hx : p.1 with
        | der d => trivial
        | eff e' =>
          rw [hx] at h3 h4
          obtain ⟨b, hb⟩ := h3
          have : e ≠ e' := fun h => h4 (by rw [h])
          refine ⟨b, ?_⟩
          simp only [St.on, Core.dropOwned, shape, List.getElem?_map, List.getElem?_modify, this, ite_false] at hb ⊢
          simpa using hb
      · have : f ∈ w.c.frames := hf'
        rw [hf] at this; cases this
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        have hi : i < w.c.effs.length := by simpa [St.on, Core.dropOwned] using hi
        obtain ⟨u, hu⟩ := h.bodies _ (List.getElem_mem hi)
        refine ⟨u, ?_⟩
        simp only [St.on, Core.dropOwned, List.getElem_modify]; split <;> exact hu
    exact (h2.calm (calm_settle P.env _)).emit _ (fun _ _ => rfl) (by simp) (by simp) (by simp) (by simp) (by simp)
  | flush =>
    unfold UStmt.stmt step
    dsimp only
    split
    · exact (flush_rel _ w hs hf h).1
    · exact h

theorem init_hi : HI P none init :=
  ⟨⟨fun _ => rfl, fun _ => rfl, by simp [init, Host.empty], by simp [init, Host.empty]⟩, fun s => by simp [init, active], by simp [init], by simp [init], by simp [init], by simp [init], rfl, fun t1 _ _ _ h => by simp [init] at h, fun t1 _ _ _ _ _ _ h => by simp [init] at h, fun t1 _ _ _ h => by simp [init] at h⟩

/-- Every program that the command runs. -/
theorem runP_hi (P : Prog) (p : List UStmt) : HI P none (runP P p) := by
  unfold runP run Prog.stmts
  suffices h : ∀ (p : List UStmt) (w : St), Steps P.env init w → w.c.frames = [] → HI P none w → HI P none ((p.map (UStmt.stmt P.toWorld)).foldl (step P.env) w) from h p init .refl rfl init_hi
  intro p
  induction p with
  | nil => exact fun w _ _ h => h
  | cons o p ih => exact fun w hs hf h => ih _ (hs.trans (step_good (E := P.env) w _ hf).1) (step_good (E := P.env) w _ hf).2 (step_hi o w hs hf h)

end From
end Pkg20StdlibReactivity08
end SvelteStdlib
