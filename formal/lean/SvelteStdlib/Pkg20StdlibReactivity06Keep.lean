/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: the memory of an evaluation of a
  derived, and what a flush that ends leaves behind.

  * `keep_steps`: after an evaluation of a derived, as long as a signal that it read does not change, the
    recorded version is the current one, whatever the evaluation itself did (for example call *update*).
  * `flush_settled`: when a flush ends, no effect that is alive is dirty, and every derived that an effect depends on,
    directly or through deriveds, is up to date.
-/
import SvelteStdlib.Pkg20StdlibReactivity06Inv

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

variable {E : Env}

/-- Whether an event changes a signal (or may do so, for the end of an evaluation of a derived). -/
def Ev.changes : Ev → Sig → Bool
  | .updated _ s (.ok _) _, .ver s' | .released s _, .ver s' => s = s'
  | .wrote x, .st y => x = y
  | .ended (.der d) _, .der d' => d = d'
  | _, _ => false

/-- For a derived `d` and a signal `x`: the last evaluation of `d` has ended, and `x` has not changed since. -/
def nextKeep (d : Nat) (x : Sig) (p : Bool) (ev : Ev) : Bool :=
  match ev with
  | .ended (.der d') _ => if d' = d then x ≠ .der d else p && !ev.changes x
  | .began (.der d') => p && d' ≠ d
  | _ => p && !ev.changes x

def keep (d : Nat) (x : Sig) (tr : List Ev) : Bool := tr.foldl (nextKeep d x) false

/-- The result of the last evaluation of `d`, if it has ended. -/
def nextRes (d : Nat) (p : Option Res) : Ev → Option Res
  | .ended (.der d') r => if d' = d then some r else p
  | .began (.der d') => if d' = d then none else p
  | _ => p

def lastRes (d : Nat) (tr : List Ev) : Option Res := tr.foldl (nextRes d) none

structure KeepInv (c : Core) (d : Nat) (x : Sig) (p : Bool) (r : Option Res) : Prop where
  keep : p = true → c.running (.der d) = false ∧ ∀ v, (x, v) ∈ (c.ders d).deps → v = c.verOf x
  res : ∀ r', r = some r' → c.running (.der d) = false ∧ (c.ders d).val = some r'

theorem running_of_runs {c c' : Core} (h : c'.runs.map (·.1) = c.runs.map (·.1)) (x : Rx) : c'.running x = c.running x := by
  have e : ∀ c : Core, c.frames.map (·.rx) = c.runs.map (·.1) := by intro c; simp [Core.runs, Frame.bare, Function.comp_def]
  simp only [Core.running, e, h]

theorem KeepInv.congr {c c' : Core} {d : Nat} {x : Sig} {p p' : Bool} {r : Option Res} (h : KeepInv c d x p r)
    (h1 : c'.running (.der d) = c.running (.der d)) (h2 : (c'.ders d).deps = (c.ders d).deps) (h3 : (c'.ders d).val = (c.ders d).val)
    (h4 : p' = true → p = true ∧ c'.verOf x = c.verOf x) : KeepInv c' d x p' r := by
  refine ⟨fun hp => ?_, fun r' hr => by rw [h1, h3]; exact h.res r' hr⟩
  obtain ⟨hp, hv⟩ := h4 hp
  rw [h1, h2, hv]; exact h.keep hp

theorem keep_steps {a b : St} (h : Steps E a b) (hi : Inv a.c) (d : Nat) (x : Sig)
    (ha : KeepInv a.c d x (keep d x a.tr) (lastRes d a.tr)) : KeepInv b.c d x (keep d x b.tr) (lastRes d b.tr) := by
  have ks : ∀ tr ev, keep d x (tr ++ [ev]) = nextKeep d x (keep d x tr) ev := fun tr ev => by simp [keep]
  have rs : ∀ tr ev, lastRes d (tr ++ [ev]) = nextRes d (lastRes d tr) ev := fun tr ev => by simp [lastRes]
  induction h with
  | refl => exact ha
  | quiet g _ q ih =>
    exact ih.congr (running_of_runs (by simp [St.on, q.runs]) _) (q.ders d).2.2 (q.ders d).1 (fun h => ⟨h, q.verOf x⟩)
  | @record w y _ ih =>
    have hd : (w.c.record y).ders = w.c.ders := by unfold Core.record; split <;> rfl
    refine ih.congr (running_of_runs ?_ _) (by simp [St.on, hd]) (by simp [St.on, hd]) (fun h => ⟨h, record_verOf _ _ _⟩)
    rcases record_runs w.c y with h | ⟨y, b, l, bs, h, hx, h'⟩
    · simp [St.on, h]
    · simp [St.on, h, h']
  | @push w y b _ hr _ ih =>
    simp only [St.push, St.emit, St.on, ks, rs]
    have hrun : y ≠ .der d → ({ w.c with frames := ⟨y, b, [], [], w.c.verOf⟩ :: w.c.frames, untracking := false } : Core).running (.der d) = w.c.running (.der d) := by
      intro hy
      simp [Core.running, show ¬ Rx.der d = y from fun h => hy h.symm]
    cases y with
    | eff e =>
      refine ih.congr (hrun (by simp)) rfl rfl (fun h => ⟨by simpa [nextKeep, Ev.changes] using h, by cases x <;> rfl⟩)
    | der d' =>
      by_cases hd : d' = d
      · exact ⟨fun h => by simp [nextKeep, hd] at h, fun r h => by simp [nextRes, hd] at h⟩
      · simp only [nextRes, hd, ite_false]
        exact ih.congr (hrun (by simp [hd])) rfl rfl (fun h => ⟨by simpa [nextKeep, hd] using h, by cases x <;> rfl⟩)
  | @commitEff w f fs e r u _ h1 h2 ih =>
    have hc : (w.c.commitEff e u).running (.der d) = w.c.running (.der d) := by
      simp [Core.commitEff, h1, Core.running, h2]
    simp only [St.emit, St.on, ks, rs, nextRes]
    refine ih.congr hc (by simp [Core.commitEff, h1]) (by simp [Core.commitEff, h1])
      (fun h => ⟨by simpa [nextKeep, Ev.changes] using h, by cases x <;> simp [Core.commitEff, h1, Core.verOf]⟩)
  | @commitDer w f fs d' r u hs h1 h2 ih =>
    have hw := inv_steps hs hi
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    have hn := hw.nodup
    simp only [hruns, List.map_cons, List.nodup_cons] at hn
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := commitDer_eq d' r u h1
    simp only [St.emit, St.on, ks, rs, nextRes]
    by_cases hd : d' = d
    · subst hd
      have hrun : (w.c.commitDer d' r u).running (.der d') = false := by
        rw [running_false, e1]; intro b hb hbx
        exact hn.1 (List.mem_map.mpr ⟨b, hb, hbx.trans h2.symm⟩)
      refine ⟨fun h => ⟨hrun, fun v hv => ?_⟩, fun r' hr => ⟨hrun, ?_⟩⟩
      · have hx : x ≠ .der d' := by simpa [nextKeep] using h
        have hv : (x, v) ∈ (w.c.commitDer d' r u).depsOf (.der d') := hv
        rw [e4] at hv
        obtain ⟨p, _, hp⟩ := List.mem_map.mp hv
        cases hp
        exact (e2 _ hx).symm
      · simp only [ite_true] at hr; rw [e6, hr]
    · simp only [hd, ite_false]
      refine ih.congr ?_ (by simp [e7 d (Ne.symm hd)]) (by simp [e7 d (Ne.symm hd)]) (fun h => ?_)
      · simp only [Core.commitDer, h1, Core.running, h2, List.map_cons, List.contains_cons]
        rw [beq_eq_false_iff_ne.mpr (fun h => hd (by cases h; rfl)), Bool.false_or]
      · simp only [nextKeep, hd, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨h.1, e2 x (fun hx => by subst hx; simp [Ev.changes] at h)⟩
  | @wrote w y v _ ih =>
    simp only [St.emit, St.on, ks, rs, nextRes]
    refine ih.congr rfl rfl rfl (fun h => ?_)
    simp only [nextKeep, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_⟩
    cases x with
    | st x => have : ¬ y = x := by simpa [Ev.changes] using h.2
              simp [Core.verOf, put, Ne.symm this]
    | _ => rfl
  | @updated w s _ hb ih =>
    simp only [St.emit, St.on, ks, rs, nextRes]
    refine ih.congr rfl rfl rfl (fun h => ?_)
    simp only [nextKeep, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_⟩
    rw [bump_verOf]
    split
    · next hx => subst hx; simp [Ev.changes] at h
    · rfl
  | refused s _ _ ih =>
    simp only [St.emit, ks, rs, nextRes]
    exact ih.congr rfl rfl rfl (fun h => ⟨by simp only [nextKeep, Bool.and_eq_true] at h; exact h.1, rfl⟩)
  | subscribed s i r _ _ _ _ _ ih =>
    simp only [St.emit, ks, rs, nextRes]
    exact ih.congr rfl rfl rfl (fun h => ⟨by simp only [nextKeep, Bool.and_eq_true] at h; exact h.1, rfl⟩)
  | started s i r _ _ _ ih =>
    simp only [St.emit, ks, rs, nextRes]
    exact ih.congr rfl rfl rfl (fun h => ⟨by simp only [nextKeep, Bool.and_eq_true] at h; exact h.1, rfl⟩)
  | @released w s f _ ih =>
    simp only [St.emit, St.on, ks, rs, nextRes]
    refine ih.congr rfl rfl rfl (fun h => ?_)
    simp only [nextKeep, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_⟩
    rw [bump_verOf]
    split
    · next hx => subst hx; simp [Ev.changes] at h
    · cases x <;> rfl
  | plain ev _ hp ih =>
    simp only [St.emit, ks, rs]
    cases ev <;> first
      | exact False.elim hp
      | (simp only [nextRes]
         exact ih.congr rfl rfl rfl (fun h => ⟨by simp only [nextKeep, Bool.and_eq_true] at h; exact h.1, rfl⟩))
  | create b _ ih => exact ih.congr rfl rfl rfl (fun h => ⟨h, by cases x <;> rfl⟩)
  | kill e _ ih => exact ih.congr rfl rfl rfl (fun h => ⟨h, by cases x <;> rfl⟩)

/-! ### Flushes that end -/

/-- A signal is up to date: a derived has a value, and its dependencies are up to date and have the recorded versions. -/
inductive Fresh (c : Core) : Sig → Prop where
  | ver (s : Nat) : Fresh c (.ver s)
  | st (x : Nat) : Fresh c (.st x)
  | der (d : Nat) : (c.ders d).val.isSome = true → (∀ p ∈ (c.ders d).deps, c.verOf p.1 = p.2) →
      (∀ p ∈ (c.ders d).deps, Fresh c p.1) → Fresh c (.der d)

/-- No effect is dirty. -/
def Settled (c : Core) : Prop :=
  ∀ x ∈ c.effs, x.alive = true → x.ran = true ∧ ∀ p ∈ x.deps, c.verOf p.1 = p.2 ∧ Fresh c p.1

/-- A derived that an effect depends on, directly or through deriveds (sec-reactivity-connection). -/
inductive Connected (c : Core) : Nat → Prop where
  | eff {x d v} : x ∈ c.effs → x.alive = true → (.der d, v) ∈ x.deps → Connected c d
  | der {d' d v} : Connected c d' → (.der d, v) ∈ (c.ders d').deps → Connected c d

theorem Settled.connected {c : Core} (h : Settled c) {d : Nat} (hd : Connected c d) : Fresh c (.der d) := by
  induction hd with
  | eff h1 h2 h3 => exact ((h _ h1 h2).2 _ h3).2
  | der _ h1 ih => cases ih with | der _ _ _ h3 => exact h3 _ h1

theorem len_le {a b : St} (h : Steps E a b) : a.tr.length ≤ b.tr.length := h.prefix.length_le

/-- An action that adds no event changes nothing and shows that something is up to date. -/
def Still (g : St → St) (P : Core → Prop) : Prop := ∀ w, w.c.frames = [] → (g w).tr.length = w.tr.length → g w = w ∧ P w.c

theorem bring_still {L : Lvl} (h : ∀ d, Still (L.refresh d) (Fresh · (.der d))) (x : Sig) : Still (bring L x) (Fresh · x) := by
  intro w hf hl
  cases x with
  | der d => exact h d w hf hl
  | ver s => exact ⟨rfl, .ver s⟩
  | st s => exact ⟨rfl, .st s⟩

theorem checkDeps_still {L : Lvl} (hL : L.OK E) (h : ∀ d, Still (L.refresh d) (Fresh · (.der d))) :
    ∀ (l : List (Sig × Nat)) (w : St), w.c.frames = [] → (checkDeps L l w).2.tr.length = w.tr.length →
      (checkDeps L l w).2 = w ∧ ((checkDeps L l w).1 = false → ∀ p ∈ l, w.c.verOf p.1 = p.2 ∧ Fresh w.c p.1)
  | [], w, _, _ => ⟨rfl, fun _ p hp => by cases hp⟩
  | (x, v) :: l, w, hf, hl => by
    unfold checkDeps at hl ⊢
    have hb := bring_good (E := E) hL x w
    have h1 := len_le hb.steps
    split at hl
    · next hv =>
      have h2 := len_le (checkDeps_good (E := E) hL l (bring L x w)).steps
      obtain ⟨e, hfr⟩ := bring_still h x w hf (by omega)
      rw [e] at hv hl ⊢
      obtain ⟨e2, h3⟩ := checkDeps_still hL h l w hf hl
      simp only [hv, ite_true]
      refine ⟨e2, fun hn p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hv, hfr⟩
      · exact h3 hn p hp
    · next hv =>
      obtain ⟨e, _⟩ := bring_still h x w hf hl
      simp only [hv, ite_false]
      exact ⟨e, fun h => by cases h⟩

theorem evaluate_grows {L : Lvl} (hL : L.OK E) (d : Nat) (w : St) : w.tr.length < (evaluate E L d w).tr.length := by
  unfold evaluate
  have := len_le (hL.call (E.der d).2 ((w.on (·.dropOwned (.der d))).push (.der d) (E.der d).1)).steps
  simp only [St.on, St.emit, St.push, List.length_append, List.length_cons, List.length_nil] at this ⊢
  omega

theorem refresh_still {L : Lvl} (hL : L.OK E) (h : ∀ d, Still (L.refresh d) (Fresh · (.der d))) (d : Nat) :
    Still (refresh E L d) (Fresh · (.der d)) := by
  intro w hf hl
  unfold refresh at hl ⊢
  simp only [running_nil hf, Bool.false_eq_true, ite_false] at hl ⊢
  split at hl
  · have := evaluate_grows hL d w; omega
  · next hv =>
    have h1 := len_le (checkDeps_good (E := E) hL (w.c.ders d).deps w).steps
    split at hl
    · have := evaluate_grows hL d (checkDeps L (w.c.ders d).deps w).2; omega
    · next hb =>
      obtain ⟨e, h2⟩ := checkDeps_still hL h _ w hf hl
      simp only [hb, ite_false]
      have h2 := h2 (by simpa using hb)
      exact ⟨e, .der d (by simp [hv]) (fun p hp => (h2 p hp).1) (fun p hp => (h2 p hp).2)⟩

theorem lvl_still : ∀ n d, Still ((lvl E n).refresh d) (Fresh · (.der d))
  | 0, d => fun w _ hl => by simp [lvl, St.emit] at hl
  | n + 1, d => refresh_still (lvl_ok n) (lvl_still n) d

theorem runEff_grows (e : Nat) (b : Code) (w : St) : w.tr.length < (runEff E e b w).tr.length := by
  unfold runEff
  have := len_le ((lvl_ok E.depth (E := E)).call b ((w.on (·.dropOwned (.eff e))).push (.eff e) true)).steps
  simp only [St.on, St.emit, St.push, List.length_append, List.length_cons, List.length_nil] at this ⊢
  omega

theorem visit_still (e : Nat) (w : St) (hf : w.c.frames = []) (hl : (visit E w e).tr.length = w.tr.length) :
    visit E w e = w ∧ ∀ x, w.c.effs[e]? = some x → x.alive = true →
      x.ran = true ∧ ∀ p ∈ x.deps, w.c.verOf p.1 = p.2 ∧ Fresh w.c p.1 := by
  unfold visit at hl ⊢
  split at hl
  · next h => exact ⟨rfl, fun x hx => by rw [h] at hx; cases hx⟩
  · next x hx =>
    split at hl
    · next ha =>
      split at hl
      · next hr =>
        have h1 := len_le (checkDeps_good (E := E) (lvl_ok E.depth) x.deps w).steps
        dsimp only at hl ⊢
        split at hl
        · have := runEff_grows (E := E) e x.body (checkDeps (lvl E E.depth) x.deps w).2; omega
        · next hb =>
          obtain ⟨e', h2⟩ := checkDeps_still (lvl_ok E.depth) (lvl_still E.depth) _ w hf hl
          simp only [hx, ha, hr, hb, ite_true, ite_false]
          refine ⟨e', fun y hy _ => ?_⟩
          cases hy; exact ⟨hr, h2 (by simpa using hb)⟩
      · have := runEff_grows (E := E) e x.body w; omega
    · next ha =>
      simp only [hx, ha, ite_false]
      exact ⟨rfl, fun y hy hy' => by cases hy; exact absurd hy' ha⟩

theorem foldl_still : ∀ (l : List Nat) (w : St), w.c.frames = [] → (l.foldl (visit E) w).tr.length = w.tr.length →
    l.foldl (visit E) w = w ∧ ∀ e ∈ l, ∀ x, w.c.effs[e]? = some x → x.alive = true →
      x.ran = true ∧ ∀ p ∈ x.deps, w.c.verOf p.1 = p.2 ∧ Fresh w.c p.1
  | [], w, _, _ => ⟨rfl, fun e he => by cases he⟩
  | e :: l, w, hf, hl => by
    simp only [List.foldl_cons] at hl ⊢
    have h1 := visit_good (E := E) e w hf
    have h2 := foldl_good (E := E) (visit E) visit_good l (visit E w e) (h1.frames.trans hf)
    have l1 := len_le h1.steps
    have l2 := len_le h2.steps
    obtain ⟨e1, h3⟩ := visit_still (E := E) e w hf (by omega)
    rw [e1] at hl ⊢
    obtain ⟨e2, h4⟩ := foldl_still l w hf hl
    refine ⟨e2, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h3
    · exact h4 e' he'

/-- When a flush ends, no effect is dirty and no task is queued. -/
theorem flush_settled : ∀ (n : Nat) (w w' : St), w.c.frames = [] → flush E n w = (true, w') → Settled w'.c ∧ w'.c.tasks = []
  | 0, w, w', _, h => by simp [flush] at h
  | n + 1, w, w', hf, h => by
    unfold flush at h
    have h1 := runTasks_good (E := E) w.c.tasks.length w
    generalize runTasks w.c.tasks.length w = w1 at h h1
    have hf1 := h1.frames.trans hf
    dsimp only at h
    split at h
    · next hc =>
      cases h
      obtain ⟨e, h2⟩ := foldl_still (E := E) _ w1 hf1 hc.1
      refine ⟨?_, hc.2⟩
      rw [show pass E w1 = w1 from e]
      intro x hx ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact h2 i (List.mem_range.mpr hi) _ (List.getElem?_eq_getElem hi) ha
    · exact flush_settled n _ w' ((pass_good w1 hf1).frames.trans hf1) h

end Pkg20StdlibReactivity06
end SvelteStdlib
