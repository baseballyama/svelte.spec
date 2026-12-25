/-
  Annex D.1, package 07-reactivity-04: a FlushBatch ends.

  * `destruction_total`: destructions, teardowns and the search of a boundary always end: the effects that
    are children of some effect become fewer, and the search goes towards the root;
  * `flush_total` (req reactivity.inv.termination): a FlushBatch in which every function that it calls
    returns or throws ends;
  * `flush_outcome`: it ends with nothing pending, or with the exception of a function, or with
    `effect_update_depth_exceeded` after more than `limit` rounds;
  * `depth_thrown` (req batch.depth-exceeded): a flush that never settles ends, and the operation that
    performed it throws the runtime error;
  * `endless`: a flush that calls a function that never returns does not end.

  Clause references: sec-flushbatch, sec-processbatch, sec-destroyeffect, sec-invokeerrorboundary, sec-flush.
-/
import SvelteReactivity.Pkg07Reactivity04Depth

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : BG V X R}

/-! ### The children become fewer -/

/-- No effect is created, and no effect gets another child. -/
structure Kf (a b : MS V X R) : Prop where
  next : b.next = a.next
  kids : ∀ e, (kidsOf b e).length ≤ (kidsOf a e).length

theorem Kf.refl (a : MS V X R) : Kf a a := ⟨rfl, fun _ => Nat.le_refl _⟩
theorem Kf.trans {a b c : MS V X R} (h : Kf a b) (k : Kf b c) : Kf a c := ⟨k.next.trans h.next, fun e => Nat.le_trans (k.kids e) (h.kids e)⟩

theorem Kf.oset {a b : MS V X R} {e : Nat} {r r' : ER V X} (hr : a.effs e = some r) (hk : r'.kids.length ≤ r.kids.length)
    (h1 : b.effs = oset a.effs e r') (h2 : b.next = a.next) : Kf a b := by
  refine ⟨h2, fun c => ?_⟩
  unfold kidsOf; rw [h1]
  by_cases hc : c = e
  · subst hc; simp only [SvelteReactivity.XM.oset, ↓reduceIte, hr]; exact hk
  · simp only [SvelteReactivity.XM.oset, hc, ↓reduceIte]; exact Nat.le_refl _

theorem clearKids_kf (e : Nat) (m : MS V X R) : Kf m (clearKids e m) := by
  unfold clearKids; split
  · rename_i r h; exact .oset h (Nat.zero_le _) rfl rfl
  · exact .refl _

theorem detach_kf (e : Nat) (m : MS V X R) : Kf m (detach e m) := by
  unfold detach; split
  · rename_i r h; exact .oset (r' := { r with parent := none }) h (Nat.le_refl _) rfl rfl
  · exact .refl _

theorem markDead_kf (e : Nat) (m : MS V X R) : Kf m (markDead e m) := by
  have h1 : Kf m (unlink e m) := by
    unfold unlink; repeat' split
    · rename_i h; exact .oset h (List.length_filter_le _ _) rfl rfl
    all_goals exact .refl _
  refine h1.trans ?_
  show Kf (unlink e m) (kill e (unlink e m))
  unfold kill; split
  · rename_i r h; exact .oset (r' := { r with dead := true }) h (Nat.le_refl _) rfl rfl
  · exact .refl _

theorem teardownE_kf (e : Nat) (m : MS V X R) (hs : Good g.mg m) : Kf m (teardownE g.mg e m) := by
  have k := teardownE_keep g.mg hs e
  rcases Pkg07Reactivity03.teardownE_form g.mg e m with ⟨h, _⟩ | ⟨r, hr, _, h⟩
  · rw [h]; exact .refl _
  · exact .oset hr (r' := { r with td := none }) (Nat.le_refl _) h.effs k.next

/-- The number of children of all effects. -/
def sumK (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumK f n + f n

theorem sumK_le {f f' : Nat → Nat} (h : ∀ i, f' i ≤ f i) : ∀ n, sumK f' n ≤ sumK f n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.add_le_add (sumK_le h n) (h n)

theorem sumK_clear {f f' : Nat → Nat} (h : ∀ i, f' i ≤ f i) {e : Nat} (he : f' e = 0) : ∀ n, e < n → sumK f' n + f e ≤ sumK f n
  | 0, h0 => absurd h0 (Nat.not_lt_zero _)
  | n + 1, h0 => by
    unfold sumK
    by_cases hn : e = n
    · subst hn; have := sumK_le h e; omega
    · have := sumK_clear h he n (by omega); have := h n; omega

def Phi (m : MS V X R) : Nat := sumK (fun e => (kidsOf m e).length) m.next

theorem Kf.phi {a b : MS V X R} (h : Kf a b) : Phi b ≤ Phi a := by unfold Phi; rw [h.next]; exact sumK_le h.kids _

theorem clear_phi {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Phi (clearKids e m) + (kidsOf m e).length ≤ Phi m := by
  have k := clearKids_kf e m
  cases hr : m.effs e with
  | none =>
    have h1 : kidsOf m e = [] := by unfold kidsOf; rw [hr]
    rw [h1]; exact k.phi
  | some r =>
    have h0 : (kidsOf (clearKids e m) e).length = 0 := by unfold kidsOf clearKids; rw [hr]; simp [oset]
    unfold Phi; rw [k.next]
    exact sumK_clear (f := fun e => (kidsOf m e).length) (f' := fun a => (kidsOf (clearKids e m) a).length) k.kids h0 m.next (hs.2.1 e (by simp [hr]))

variable (hg : g.x.Acyclic)
include hg

/-- What the tasks of a destruction give each other. -/
def Kn (g : BG V X R) (t : T V X) (st s : BS V X R) : Prop := run g t st = some s ∧ Post g t st s ∧ (Bs g st ∧ Pre t st) ∧ (Dt t → Kf st.m s.m)

/-- A destruction creates no effect and no effect gets a child. -/
theorem dt_kf {t : T V X} {st s : BS V X R} (h : run g t st = some s) (hb : Bs g st) (hp : Pre t st) (ht : Dt t) : Kf st.m s.m := by
  refine hoare_add2 (J' := fun _ _ => True) (K' := fun t st s => Dt t → Kf st.m s.m) (step_ok hg) (fun t st hj _ => ?_) h ⟨hb, hp⟩ trivial ht
  obtain ⟨hb, hp⟩ := hj
  by_cases ht : Dt t
  rotate_left
  · exact all_true (fun _ h => absurd h ht) _
  show (stepB g t st).All _ (Kn g) _
  have call : ∀ {t' : T V X} {st1 : BS V X R}, Dt t' → Kf st.m st1.m → (perform t' st1).All (fun _ _ => True) (Kn g) (fun s => Kf st.m s.m) :=
    fun h1 h2 => ⟨trivial, fun s hs => h2.trans (hs.2.2.2 h1)⟩
  have last : ∀ {t' : T V X} {st1 : BS V X R}, Dt t' → Kf st.m st1.m → (perform t' st1).All (fun _ _ => True) (Kn g) (fun s => Dt t → Kf st.m s.m) :=
    fun h1 h2 => (call h1 h2).mono (fun _ h _ => h)
  have r0 := Kf.refl st.m
  cases t with
  | invoke x a =>
    rw [step_invoke]; split
    · exact last (by trivial) r0
    · split
      · exact fun _ => r0
      · exact last (by trivial) r0
  | up x a =>
    rw [step_up]; split
    · exact fun _ => r0
    · split
      · split
        · rw [all_bind]
          refine (call (by trivial) r0).mono (fun s h => ?_)
          split
          · exact fun _ => h
          · exact last (by trivial) h
        · exact fun _ => r0
      · exact last (by trivial) r0
  | handle b x =>
    rw [step_handle]; dsimp only
    refine (show Pr.All (fun _ _ => True) (Kn g) (fun s => Dt (.handle b x : T V X) → Kf st.m s.m) (if ableB g st.m b then _ else _) from ?_)
    split
    · rw [all_seqE]
      exact (call (by trivial) (clearKids_kf b st.m)).mono (fun s h => ⟨fun _ _ => h, fun _ _ => h⟩)
    · exact fun _ => r0
  | tear e =>
    rw [step_tear]; split
    · exact fun _ => r0
    · dsimp only; split
      · have k := teardownE_kf e st.m hb.good
        split
        · exact last (by trivial) k
        · exact fun _ => k
      · exact fun _ => r0
  | kids cs =>
    rw [step_kids]; split
    · exact fun _ => r0
    · split
      · exact last (by trivial) (detach_kf _ _)
      · rw [all_seqE]
        exact (call (by trivial) r0).mono (fun s h => ⟨fun _ _ => h, fun _ => last (by trivial) h⟩)
  | destroy e =>
    rw [step_destroy]; split
    · rw [all_seqE]
      refine (call (by trivial) (clearKids_kf e st.m)).mono (fun s h => ⟨fun _ _ => h, fun _ => ?_⟩)
      rw [all_seqE]
      exact (call (by trivial) h).mono (fun s h => ⟨fun _ _ => h, fun _ _ => h.trans (markDead_kf e s.m)⟩)
    · exact fun _ => r0
  | _ => exact absurd ht (fun h => h)

/-- The rank of a task of a destruction among those with the same number of children to destroy. -/
def rk : T V X → Nat
  | .handle _ _ => 1
  | .up _ none => 2
  | .up _ (some a) => a + 3
  | .invoke _ none => 3
  | .invoke _ (some a) => a + 4
  | .tear e => e + 5
  | .destroy e => e + 6
  | _ => 0

def pend : T V X → Nat
  | .kids cs => cs.length
  | _ => 0

omit hg [Inhabited V] [DecidableEq V] in
theorem all_pair {J J' : T V X → BS V X R → Prop} {K K' : T V X → BS V X R → BS V X R → Prop} {Q Q' : BS V X R → Prop}
    (hk : ∀ t st s, K' t st s → K t st s) : ∀ {p : Pr V X R}, p.All J K Q → p.All J' K' Q' → p.All (fun t st => J t st ∧ J' t st) K' Q'
  | .done _, _, h' => h'
  | .call _ _ _, h, h' => ⟨⟨h.1, h'.1⟩, fun s hs => all_pair hk (h.2 s (hk _ _ _ hs)) (h'.2 s hs)⟩

/-- **req reactivity.inv.termination**, the part of the machine itself: a destruction (with the teardowns that
  it calls), and the search of a boundary for an exception, always end. No hypothesis is needed: a teardown of
  the machine is a list of writes and possibly a throw. -/
theorem destruction_total {t : T V X} {st : BS V X R} (hb : Bs g st) (hp : Pre t st) (ht : Dt t) : ∃ s, run g t st = some s := by
  suffices H : ∀ n k (t : T V X) (st : BS V X R), Phi st.m + pend t = n → rk t = k → Bs g st → Pre t st → Dt t → ∃ s, run g t st = some s from
    H _ _ t st rfl rfl hb hp ht
  clear hb hp ht t st
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro t st h1 h2 hb hp ht
  let J2 : T V X → BS V X R → Prop := fun t' st' => Dt t' ∧ (Phi st'.m + pend t' < Phi st.m + pend t ∨ (Phi st'.m + pend t' ≤ Phi st.m + pend t ∧ rk t' < rk t))
  -- it is enough that the calls are smaller
  suffices S : (stepB g t st).All J2 (Kn g) (fun _ => True) by
    refine run_total g (fun c ⟨q, hq⟩ => ?_)
    obtain ⟨⟨hb', hp'⟩, ht', hlt⟩ := pcall_pre g (J := fun t st => (Bs g st ∧ Pre t st) ∧ J2 t st) (K := Kn g)
      (fun t st s hr hj => ⟨hr, task_ok hg hr hj.1.1 hj.1.2, hj.1, fun hd => dt_kf hg hr hj.1.1 hj.1.2 hd⟩) hq
      (all_pair (fun _ _ _ h => h.2.1) (step_ok hg t st ⟨hb, hp⟩) S)
    rw [h1, h2] at hlt
    rcases Nat.lt_or_ge (Phi c.2.m + pend c.1) n with h | h
    · exact ihn _ h _ _ _ rfl rfl hb' hp' ht'
    · have h3 : Phi c.2.m + pend c.1 = n := by omega
      exact ihk _ (by omega) _ _ h3 rfl hb' hp' ht'
  have call : ∀ {t' : T V X} {st1 : BS V X R}, Dt t' → (Phi st1.m + pend t' < Phi st.m + pend t ∨ (Phi st1.m + pend t' ≤ Phi st.m + pend t ∧ rk t' < rk t)) →
      (perform t' st1).All J2 (Kn g) (fun s => Kf st1.m s.m ∧ Post g t' st1 s) := fun h1 h2 => ⟨⟨h1, h2⟩, fun s hs => ⟨hs.2.2.2 h1, hs.2.1⟩⟩
  have last : ∀ {t' : T V X} {st1 : BS V X R}, Dt t' → (Phi st1.m + pend t' < Phi st.m + pend t ∨ (Phi st1.m + pend t' ≤ Phi st.m + pend t ∧ rk t' < rk t)) →
      (perform t' st1).All J2 (Kn g) (fun _ => True) := fun h1 h2 => (call h1 h2).mono (fun _ _ => trivial)
  have par : ∀ {m : MS V X R} {e : Nat}, TI g m → ∀ x : Err X, rk (.up x (parentOf m e) : T V X) < e + 3 := by
    intro m e hti x
    cases hp : parentOf m e with
    | none => simp [rk]
    | some p =>
      unfold parentOf at hp
      cases hr : m.effs e with
      | none => rw [hr] at hp; cases hp
      | some r => rw [hr] at hp; have := (hti.lt e r p hr hp).1; simp [rk]; exact this
  cases t with
  | invoke x a =>
    rw [step_invoke]; split
    · exact last (by trivial) (.inr ⟨Nat.le_refl _, by simp [rk]⟩)
    · split
      · trivial
      · exact last (by trivial) (.inr ⟨Nat.le_refl _, by simp [rk]⟩)
  | up x a =>
    rw [step_up]; split
    · trivial
    · rename_i e
      split
      · split
        · rw [all_bind]
          refine (call (t' := .handle e x) (by trivial) (.inr ⟨Nat.le_refl _, by simp only [rk]; omega⟩)).mono (fun s h => ?_)
          split
          · trivial
          · exact last (by trivial) (.inr ⟨h.1.phi, par h.2.pg.ti _⟩)
        · trivial
      · exact last (by trivial) (.inr ⟨Nat.le_refl _, par hb.ti _⟩)
  | handle b x =>
    rw [step_handle]; dsimp only
    refine (show Pr.All J2 (Kn g) (fun _ => True) (if ableB g st.m b then _ else _) from ?_)
    split
    · rw [all_seqE]
      exact (call (by trivial) (.inr ⟨clear_phi hb.good b, by simp [rk]⟩)).mono (fun s h => ⟨fun _ => trivial, fun _ => trivial⟩)
    · trivial
  | tear e =>
    rw [step_tear]; split
    · trivial
    · rename_i r hr
      dsimp only; split
      · have k := teardownE_kf e st.m hb.good
        split
        · refine last (by trivial) (.inr ⟨k.phi, ?_⟩)
          cases hq : r.parent with
          | none => simp [rk]
          | some p => have := (hb.ti.lt e r p hr hq).1; simp [rk]; omega
        · trivial
      · trivial
  | kids cs =>
    rw [step_kids]; split
    · trivial
    · rename_i c cs
      split
      · exact last (by trivial) (.inl (Nat.add_lt_add_of_le_of_lt (detach_kf _ _).phi (Nat.lt_succ_self cs.length)))
      · rw [all_seqE]
        exact (call (t' := .destroy c) (by trivial) (.inl (by simp only [pend, List.length_cons]; omega))).mono (fun s h =>
          ⟨fun _ => trivial, fun _ => last (by trivial) (.inl (Nat.add_lt_add_of_le_of_lt h.1.phi (Nat.lt_succ_self cs.length)))⟩)
  | destroy e =>
    rw [step_destroy]; split
    · rw [all_seqE]
      have h0 := clear_phi hb.good e
      refine (call (t' := .kids (kidsOf st.m e)) (by trivial) (.inr ⟨h0, by simp [rk]⟩)).mono (fun s h => ⟨fun _ => trivial, fun _ => ?_⟩)
      rw [all_seqE]
      have h1 : Phi s.m ≤ Phi (clearKids e st.m) := h.1.phi
      exact (call (t' := .tear e) (by trivial) (.inr ⟨by simp only [pend]; omega, by simp [rk]⟩)).mono (fun s h => ⟨fun _ => trivial, fun _ => trivial⟩)
    · trivial
  | _ => exact absurd ht (fun h => h)

/-! ### The functions that a flush calls -/

/-- The calls of a task that no function makes. -/
def Outside : T V X → T V X → Prop := fun a _ => ∀ p, a ≠ .exec p

/-- Every function that the task calls (not those that these functions call in their turn) returns or throws.
  A function of the machine that neither creates an effect nor calls `flushSync()` always does
  (`function_total`), so this can only fail if a creation goes on without bound, or a nested flush does. -/
def Returns (g : BG V X R) (t : T V X) (st : BS V X R) : Prop :=
  ∀ p st', Path g Outside (t, st) (.exec p, st') → ∃ s, run g (.exec p) st' = some s

omit hg in
theorem Returns.call {t t' : T V X} {st st' : BS V X R} (h : Returns g t st) (ht : ∀ p, t ≠ .exec p) (hd : DCall g (t, st) (t', st')) : Returns g t' st' :=
  fun p s hp => h p s (.step ht hd hp)

/-- A step ends if its calls end. -/
theorem total_of {t : T V X} {st : BS V X R} (hb : Bs g st) (hp : Pre t st)
    (S : (stepB g t st).All (fun t' st' => Bs g st' → Pre t' st' → DCall g (t, st) (t', st') → ∃ s, run g t' st' = some s)
      (fun t st s => run g t st = some s ∧ Post g t st s ∧ Bs g st ∧ Pre t st) (fun _ => True)) : ∃ s, run g t st = some s := by
  have key : ∀ (p : Pr V X R), (∀ c k, PCall g p c k → DCall g (t, st) c) → p.All (fun t st => Bs g st ∧ Pre t st) (Post g) (Post g t st) →
      p.All (fun t' st' => Bs g st' → Pre t' st' → DCall g (t, st) (t', st') → ∃ s, run g t' st' = some s)
        (fun t st s => run g t st = some s ∧ Post g t st s ∧ Bs g st ∧ Pre t st) (fun _ => True) → ∃ s, p.interp (run g) = some s := by
    intro p
    induction p with
    | done s => exact fun _ _ _ => ⟨s, rfl⟩
    | call t1 st1 k ih =>
      intro hc h h'
      obtain ⟨s1, h1⟩ := h'.1 h.1.1 h.1.2 (hc _ _ (.head t1 st1 k))
      have p1 := task_ok hg h1 h.1.1 h.1.2
      obtain ⟨s, hs⟩ := ih s1 (fun c k' h => hc c k' (.tail h1 h)) (h.2 s1 p1) (h'.2 s1 ⟨h1, p1, h.1⟩)
      exact ⟨s, by simp only [Pr.interp, h1, Option.bind_some]; exact hs⟩
  rw [run_eq]
  exact key _ (fun c k h => ⟨k, h⟩) (step_ok hg t st ⟨hb, hp⟩) S

/-- The end of the parts of a task. -/
theorem run_ends {e : Nat} {st : BS V X R} (hb : Bs g st) (hr : Returns g (.run e) st) : ∃ s, run g (.run e) st = some s := by
  have dt : ∀ {t' : T V X} {st' : BS V X R}, Dt t' → Bs g st' → Pre t' st' → DCall g (.run e, st) (t', st') → ∃ s, run g t' st' = some s := fun h h1 h2 _ => destruction_total hg h1 h2 h
  refine total_of hg hb trivial ?_
  rw [step_run]; split
  · rw [all_seqE]
    refine ⟨dt (by trivial), fun s _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
    rw [all_seqE]
    refine ⟨dt (by trivial), fun s _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
    split
    · trivial
    · split
      · trivial
      · exact ⟨fun _ _ h => hr _ _ (.step (fun p h => by cases h) h (.refl _)), fun _ _ => trivial⟩
  · trivial

theorem visits_end {es : List Nat} {fs : List (List Nat)} : ∀ {st : BS V X R}, Bs g st → Returns g (.visits es fs) st → ∃ s, run g (.visits es fs) st = some s := by
  induction es with
  | nil => intro st hb hr; exact ⟨_, by rw [run_eq, step_visits]; rfl⟩
  | cons e es ih =>
    intro st hb hr
    refine total_of hg hb trivial ?_
    have nx : ∀ s1 : BS V X R, (perform (.visits es fs) s1).All (fun t' st' => Bs g st' → Pre t' st' → DCall g (.visits (e :: es) fs, st) (t', st') → ∃ s, run g t' st' = some s)
      (fun t st s => run g t st = some s ∧ Post g t st s ∧ Bs g st ∧ Pre t st) (fun _ => True) := fun s1 => ⟨fun h _ hd => ih h (hr.call (by simp) hd), fun _ _ => trivial⟩
    rw [step_visits]; dsimp only
    split
    · split
      · rw [all_seqE]
        exact ⟨fun h _ hd => run_ends hg h (hr.call (by simp) hd), fun s _ => ⟨fun _ => trivial, fun _ => nx s⟩⟩
      · exact nx _
    · exact nx _

theorem round_ends {st : BS V X R} (hb : Bs g st) (hr : Returns g .round st) : ∃ s, run g .round st = some s := by
  refine total_of hg hb trivial ?_
  rw [step_round]; dsimp only
  rw [all_seqE]
  refine ⟨fun h _ hd => visits_end hg h (hr.call (by simp) hd), fun s _ => ⟨fun _ => trivial, fun _ => ?_⟩⟩
  split
  · exact ⟨fun h _ hd => visits_end hg h (hr.call (by simp) hd), fun _ _ => trivial⟩
  · trivial

/-- What a FlushBatch calls: a search of a boundary, a round, or itself after the round, and all this only while
  the count is not above both limits. The count of a round is one more than that of the flush before it. -/
theorem flush_calls {st st' : BS V X R} {t' : T V X} (hb : Bs g st) (hc : st.m.count = rounds st.log) (hd : DCall g (.flush, st) (t', st')) :
    (Bs g st' ∧ Pre t' st') ∧ st.m.count ≤ max g.limit g.hard ∧ ((Dt t' ∧ st'.m.count = st.m.count + 1) ∨
    (Lp t' ∧ st.m.count + 1 ≤ st'.m.count ∧ st'.m.count = rounds st'.log ∧ ((t' = .round ∧ st'.m.count = st.m.count + 1) ∨ t' = .flush))) := by
  obtain ⟨q, hq⟩ := hd
  let J2 : T V X → BS V X R → Prop := fun t' st' => st.m.count ≤ max g.limit g.hard ∧ ((Dt t' ∧ st'.m.count = st.m.count + 1) ∨
    (Lp t' ∧ st.m.count + 1 ≤ st'.m.count ∧ st'.m.count = rounds st'.log ∧ ((t' = .round ∧ st'.m.count = st.m.count + 1) ∨ t' = .flush)))
  let K2 : T V X → BS V X R → BS V X R → Prop := fun t st s => (run g t st = some s ∧ Post g t st s ∧ Bs g st ∧ Pre t st) ∧ CK g t st s
  suffices S : (stepB g .flush st).All J2 K2 (fun _ => True) from
    pcall_pre g (J := fun t st => (Bs g st ∧ Pre t st) ∧ J2 t st) (K := K2)
      (fun t st s hr hj => ⟨⟨hr, task_ok hg hr hj.1.1 hj.1.2, hj.1⟩, count_ok hg hr hj.1.1 hj.1.2 (by
        rcases hj.2.2 with h | h
        · exact ⟨fun h' => (dt_lp h.1 h').elim, fun h' => absurd h.1 h'.2⟩
        · exact ⟨fun _ => h.2.2.1, fun h' => absurd h.1 h'.1⟩)⟩) hq
      (all_pair (fun _ _ _ h => h.1.2.1) (step_ok hg .flush st ⟨hb, trivial⟩) S)
  rw [step_flush]; dsimp only
  split
  · trivial
  have loop : st.m.count ≤ max g.limit g.hard → ∀ s : BS V X R, s.m.count = rounds s.log → s.m.count = st.m.count + 1 →
      Pr.All J2 K2 (fun _ => True) ((perform .round s).bind (fun s => if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) := by
    intro hh s h1 h2
    rw [all_bind]
    refine ⟨⟨hh, .inr ⟨by trivial, Nat.le_of_eq h2.symm, h1, .inl ⟨rfl, h2⟩⟩⟩, fun s1 k => ?_⟩
    have k := k.2
    show Pr.All J2 K2 (fun _ => True) (if s1.err.isSome then .done (dropB st.m.frames s1) else perform .flush s1)
    split
    · trivial
    · exact ⟨⟨hh, .inr ⟨by trivial, Nat.le_trans (Nat.le_of_eq h2.symm) (k.2.2.1 (.inl (by trivial))), k.1 (by trivial), .inr rfl⟩⟩, fun _ _ => trivial⟩
  have c1 : (tick st).m.count = rounds (tick st).log := by simp only [tick, rounds_snoc]; rw [hc]
  split
  · split
    · trivial
    · rename_i hh
      have hh : st.m.count ≤ max g.limit g.hard := by omega
      rw [all_bind]
      refine ⟨⟨hh, .inl ⟨by trivial, rfl⟩⟩, fun s k => ?_⟩
      have k := k.2.2.2.2.2 (by trivial)
      show Pr.All J2 K2 (fun _ => True) (if s.err.isSome then _ else _)
      split
      · trivial
      · refine loop hh s ?_ k.count
        rw [k.count, k.rounds]; simp only [BS.emit, rounds_snoc]; exact c1
  · rename_i hl
    exact loop (by omega) (tick st) c1 rfl

/-- **req reactivity.inv.termination** (first sentence), for every program, every tree of effects and every
  state of the machine: a FlushBatch in which every function that it calls returns or throws ends. The count
  of the rounds, which the nested flushes share, makes it end: above the hard limit it stops (`depth_hard`). -/
theorem flush_total {st : BS V X R} (hb : Bs g st) (hc : st.m.count = rounds st.log) (hr : Returns g .flush st) : ∃ s, run g .flush st = some s := by
  suffices H : ∀ n (st : BS V X R), max g.limit g.hard + 1 - st.m.count = n → Bs g st → st.m.count = rounds st.log → Returns g .flush st → ∃ s, run g .flush st = some s from
    H _ st rfl hb hc hr
  clear hb hc hr st
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro st hn hb hc hr
  refine run_total g (fun c hd => ?_)
  obtain ⟨t', st'⟩ := c
  obtain ⟨⟨hb', hp'⟩, hh, hj⟩ := flush_calls hg hb hc hd
  have hr' := hr.call (by simp) hd
  rcases hj with ⟨h, _⟩ | ⟨_, h1, h2, ⟨h, _⟩ | h⟩
  · exact destruction_total hg hb' hp' h
  · subst h; exact round_ends hg hb' hr'
  · subst h; exact ih _ (by omega) st' rfl hb' h2 hr'

/-- How a FlushBatch ends (req reactivity.inv.termination, second sentence): with nothing pending; or with
  the exception `x` that a function threw and no boundary handled; or with `effect_update_depth_exceeded`. The
  runtime error is created only after more than `limit` complete rounds (`LogOK`), counted from the start of
  the outermost FlushBatch. -/
theorem flush_outcome {st : BS V X R} (hb : Bs g st) (hc : st.m.count = rounds st.log) (hlog : LogOK g.limit st.log) (hr : Returns g .flush st) :
    ∃ s, run g .flush st = some s ∧ LogOK g.limit s.log ∧
      ((s.err = none ∧ s.m.sched = []) ∨ (∃ x, s.err = some (.user x) ∧ s.m.sched = []) ∨ (s.err = some .depth ∧ s.m.sched = [])) := by
  obtain ⟨s, h⟩ := flush_total hg hb hc hr
  refine ⟨s, h, (count_ok hg h hb trivial ⟨fun _ => hc, fun h => absurd (by trivial) h.1⟩).2.2.2.1 hlog, ?_⟩
  cases he : s.err with
  | none => exact .inl ⟨rfl, flush_empty hg h (.inl rfl) hb he⟩
  | some x =>
    have := (flush_drops hg h (by rw [he]; simp) hb).1
    cases x with
    | user x => exact .inr (.inl ⟨x, rfl, this⟩)
    | depth => exact .inr (.inr ⟨rfl, this⟩)

/-- The number of rounds of a flush is bounded: each round makes the count of the next one larger, and no
  round starts above both limits (`flush_total`). -/
theorem flush_rounds {st h : BS V X R} (hb : Bs g st) (hc : st.m.count = rounds st.log) {h1 : BS V X R} (hp : Path g Rounds (.flush, st) (.flush, h))
    (hd : DCall g (.flush, h) (.round, h1)) : st.m.count < h1.m.count ∧ h1.m.count ≤ max g.limit g.hard + 1 := by
  generalize ha : ((.flush, st) : T V X × BS V X R) = a at hp
  generalize hz : ((.flush, h) : T V X × BS V X R) = z at hp
  induction hp generalizing st with
  | refl c =>
    subst ha; cases hz
    obtain ⟨_, hh, hj⟩ := flush_calls hg hb hc hd
    rcases hj with ⟨h, _⟩ | ⟨_, h1, h2, ⟨_, h⟩ | h⟩
    · exact absurd h (fun h => h)
    · omega
    · cases h
  | @step a b c hA hd1 _ ih =>
    subst ha
    obtain ⟨t', st'⟩ := b
    obtain ⟨_, h⟩ := hA; dsimp only at h; subst h
    obtain ⟨⟨hb', _⟩, hh, hj⟩ := flush_calls hg hb hc hd1
    rcases hj with ⟨h, _⟩ | ⟨_, h1, h2, _⟩
    · exact absurd h (fun h => h)
    · have := ih hb' h2 rfl hz; omega

/-- The microtask flush of an idle machine ends, whatever happened before: this is req
  reactivity.inv.termination for a whole operation. -/
theorem micro_ends {st : BS V X R} (hi : Idle g st) (hr : Returns g .flush (startBatch st)) :
    ∃ s o, ∃ n, ∀ fuel, n ≤ fuel → runOp g fuel (.flush .micro) st = some (s, o) := by
  obtain ⟨s, h⟩ := flush_total hg (start_bs hi.bs .micro) ((start_count hi .micro).1 (by trivial)) hr
  obtain ⟨n, hn⟩ := runOp_flush (g := g) (h := .micro) (st := st) h
  exact ⟨_, _, n, hn⟩

/-- `flushSync()` and `tick()` perform FlushBatch until nothing is pending (sec-flush). With no boundary task at
  the start, the first FlushBatch ends; the operation ends with it if it throws or leaves no boundary task.
  Otherwise the boundary tasks render `failed` snippets, whose effects are scheduled for the next
  FlushBatch, which has its own count: nothing in sec-flush bounds the number of these FlushBatches. -/
theorem sync_ends {st : BS V X R} (hi : Idle g st) (ht : st.tasks = []) (hs : st.m.sched ≠ []) (hr : Returns g .flush (startBatch st)) :
    ∃ s, run g .flush (startBatch st) = some s ∧ (s.err ≠ none → run g .sync st = some (endBatch s)) ∧
      (s.err = none → run g .sync st = run g .sync (endBatch s)) ∧ (s.err = none → s.tasks = [] → run g .sync st = some (endBatch s)) := by
  obtain ⟨s, h⟩ := flush_total hg (start_bs hi.bs .micro) ((start_count hi .micro).1 (by trivial)) hr
  have h : run g .flush (startBatch st) = some s := h
  have idle : ∀ s : BS V X R, s.tasks = [] → s.err = none → run g .tasks s = some s := by
    intro s h _; rw [run_eq, step_tasks, h]; rfl
  have e1 : run g .sync st = seqO (some (endBatch s)) (run g .sync) := by
    rw [run_eq, step_sync, interp_seqE, interp_perform, idle st ht hi.bs.err]
    simp only [seqO, Option.bind_some, hi.bs.err, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hs]
    rw [interp_bind, interp_perform, h, Option.bind_some, interp_seqE, interp_done]
    simp only [seqO, Option.bind_some, interp_perform]
  have ee : (endBatch s).err = s.err := by unfold endBatch; split <;> rfl
  have e2 : s.err = none → run g .sync st = run g .sync (endBatch s) := fun he => by rw [e1]; simp [seqO, ee, he]
  refine ⟨s, h, fun he => ?_, e2, fun he h0 => ?_⟩
  · rw [e1]; cases hx : s.err with
    | none => exact absurd hx he
    | some x => simp [seqO, ee, hx]
  · rw [e2 he]
    have t1 : (endBatch s).tasks = [] := by unfold endBatch; split <;> exact h0
    have t2 : (endBatch s).m.sched = [] := by
      have := flush_empty hg h (.inl rfl) (start_bs hi.bs .micro) he
      unfold endBatch; split <;> exact this
    rw [run_eq, step_sync, interp_seqE, interp_perform, idle _ t1 (ee.trans he)]
    simp only [seqO, Option.bind_some, ee.trans he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, t2]; rfl

/-- **req batch.depth-exceeded**, for the operation: effects that keep invalidating each other or themselves
  (`Unsettled`: before every round an effect is scheduled) end the flush, and the operation that performed it
  throws `effect_update_depth_exceeded`: `flushSync()` throws it, the promise of `tick()` is rejected with it,
  and it is an uncaught exception of the microtask (`How.obs`). Whether boundaries handled the error below the
  hard limit does not matter. Afterwards nothing is scheduled. -/
theorem depth_thrown {st : BS V X R} (hi : Idle g st) (ht : st.tasks = []) (hr : Returns g .flush (startBatch st)) (hu : Unsettled g (startBatch st)) (w : How) :
    ∃ s, (∃ n, ∀ fuel, n ≤ fuel → runOp g fuel (.flush w) st = some (s, w.obs (some .depth))) ∧ .exceeded ∈ s.log ∧ s.m.sched = [] := by
  have hs : st.m.sched ≠ [] := by
    have := hu.pending _ (.refl _)
    unfold startBatch at this; split at this <;> exact this
  obtain ⟨s, h, h2, _⟩ := sync_ends hg hi ht hs hr
  obtain ⟨k1, k2, k3⟩ := never_settles hg (start_bs hi.bs .micro) hu h
  have go : ∀ s1 : BS V X R, run g w.task (w.start st) = some s1 → s1.err = some .depth → s1.log = s.log → s1.m.sched = [] →
      ∃ s, (∃ n, ∀ fuel, n ≤ fuel → runOp g fuel (.flush w) st = some (s, w.obs (some .depth))) ∧ .exceeded ∈ s.log ∧ s.m.sched = [] := by
    intro s1 h1 he hl hq
    obtain ⟨n, hn⟩ := runOp_flush h1
    exact ⟨settleB s1, ⟨n, fun f hf => by rw [hn f hf, he]⟩, by show _ ∈ s1.log; rw [hl]; exact k2, hq⟩
  have hb := h2 (by rw [k1]; simp)
  have ee : (endBatch s).err = some .depth ∧ (endBatch s).log = s.log ∧ (endBatch s).m.sched = [] := by unfold endBatch; split <;> exact ⟨k1, rfl, k3⟩
  cases w with
  | micro => exact go s h k1 rfl k3
  | sync => exact go _ hb ee.1 ee.2.1 ee.2.2
  | tick => exact go _ hb ee.1 ee.2.1 ee.2.2

omit hg in
/-- **req reactivity.inv.termination** (last sentence): if a function that a flush calls never returns, the flush does
  not end. -/
theorem endless {t : T V X} {st st' : BS V X R} {p : BP V X} (hp : Path g Outside (t, st) (.exec p, st')) (hn : run g (.exec p) st' = none) :
    run g t st = none := path_none g hp hn

omit hg in
/-- So `Returns` is exactly what the end of a flush needs (with `flush_total`). -/
theorem returns_of {t : T V X} {st s : BS V X R} (h : run g t st = some s) : Returns g t st := by
  intro p st' hp
  cases hn : run g (.exec p) st' with
  | some s => exact ⟨s, rfl⟩
  | none => rw [endless hp hn] at h; cases h

/-- The calls of a function that may not return: the creation of an effect and `flushSync()`. -/
def Within : T V X → T V X → Prop := fun a _ => ∃ p, a = .exec p

/-- A function of an effect returns or throws if the creations of effects and the calls of `flushSync()` that
  it makes do; its reads, writes and destructions always end. So `Returns` excludes only effects that create effects
  without bound, and endless nested flushes. -/
theorem function_total (p : BP V X) : ∀ {st : BS V X R}, Bs g st → st.m.stk ≠ [] →
    (∀ t' st', Path g Within (.exec p, st) (t', st') → (t' = .sync ∨ ∃ a c, t' = .spawn a c) → ∃ s, run g t' st' = some s) →
    ∃ s, run g (.exec p) st = some s := by
  -- the rest of a function after one of its operations
  have next : ∀ {q p : BP V X} {st st1 : BS V X R}, (∀ {st : BS V X R}, Bs g st → st.m.stk ≠ [] →
        (∀ t' st', Path g Within (.exec q, st) (t', st') → (t' = .sync ∨ ∃ a c, t' = .spawn a c) → ∃ s, run g t' st' = some s) → ∃ s, run g (.exec q) st = some s) →
      (∀ t' st', Path g Within (.exec p, st) (t', st') → (t' = .sync ∨ ∃ a c, t' = .spawn a c) → ∃ s, run g t' st' = some s) →
      (perform (.exec q) st1).All (fun t' st' => Bs g st' → Pre t' st' → DCall g (.exec p, st) (t', st') → ∃ s, run g t' st' = some s)
        (fun t st s => run g t st = some s ∧ Post g t st s ∧ Bs g st ∧ Pre t st) (fun _ => True) := fun ih h =>
    ⟨fun hb hp hd => ih hb hp (fun t' st' hp' ht => h t' st' (.step ⟨_, rfl⟩ hd hp') ht), fun _ _ => trivial⟩
  induction p with
  | ret td tx =>
    intro st hb hs h
    refine total_of hg hb hs ?_
    have dt : ∀ (x : Err X) (a : Option Nat) (st1 : BS V X R), (perform (.invoke x a) st1).All (fun t' st' => Bs g st' → Pre t' st' → DCall g (.exec (.ret td tx), st) (t', st') → ∃ s, run g t' st' = some s)
        (fun t st s => run g t st = some s ∧ Post g t st s ∧ Bs g st ∧ Pre t st) (fun _ => True) := fun x a st1 =>
      ⟨fun hb hp _ => destruction_total hg hb hp (by trivial), fun _ _ => trivial⟩
    rw [step_ret]; repeat' split
    all_goals first | trivial | exact dt _ _ _
  | throw x =>
    intro st hb hs h
    refine total_of hg hb hs ?_
    rw [step_throw]; repeat' split
    all_goals first | trivial | exact ⟨fun hb hp _ => destruction_total hg hb hp (by trivial), fun _ _ => trivial⟩
  | read s k ih => intro st hb hs h; refine total_of hg hb hs ?_; rw [step_read]; exact next (ih _) h
  | readU s k ih => intro st hb hs h; refine total_of hg hb hs ?_; rw [step_readU]; exact next (ih _) h
  | write i v n ih => intro st hb hs h; refine total_of hg hb hs ?_; rw [step_write]; exact next ih h
  | assign d v n ih => intro st hb hs h; refine total_of hg hb hs ?_; rw [step_assign]; exact next ih h
  | spawn t k ih =>
    intro st hb hs h; refine total_of hg hb hs ?_; rw [step_exec_spawn, all_bind]
    exact ⟨fun _ _ hd => h _ _ (.step ⟨_, rfl⟩ hd (.refl _)) (.inr ⟨_, _, rfl⟩), fun s _ => next (ih _) h⟩
  | destroy e k ih =>
    intro st hb hs h; refine total_of hg hb hs ?_; rw [step_exec_destroy, all_bind]
    exact ⟨fun hb hp _ => destruction_total hg hb hp (by trivial), fun s _ => next (ih _) h⟩
  | flush k ih =>
    intro st hb hs h; refine total_of hg hb hs ?_; rw [step_exec_flush, all_bind]
    exact ⟨fun _ _ hd => h _ _ (.step ⟨_, rfl⟩ hd (.refl _)) (.inl rfl), fun s _ => next (ih _) h⟩

end SvelteReactivity.Pkg07Reactivity04
