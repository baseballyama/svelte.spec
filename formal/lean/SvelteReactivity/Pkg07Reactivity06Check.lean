/-
  Annex D.1, package 07-reactivity-06: the check of the dependencies of a `maybe-dirty` reaction, and
  the evaluations that it makes.

  `bring` brings the deriveds of a list of dependencies up to date, in the order of the list. IsDirty
  (sec-isdirty) brings up to date the dependencies up to the first one whose version differs, in the
  order in which they are recorded, and no other (`checkAt_split`: reactivity.derived.check-order); it
  answers true exactly when some dependency, brought up to date, has a version other than the recorded
  one (`checkAt_iff`: reactivity.derived.maybe-dirty-check). A derived whose source changed is
  evaluated, once, when one of its dependents is checked (`bring_evaluates`:
  reactivity.derived.evaluated-by-dependents), and a derived that no reaction has recorded, and that
  is not itself read, is not evaluated (`upd_unread`: reactivity.derived.unread-not-evaluated).

  Clause references: sec-isdirty, sec-updatederived, sec-executederived, sec-get,
  sec-commitdependencies.
-/
import SvelteReactivity.Pkg07Reactivity06Ops

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section
variable (g : Graph V) (σ : Src V)

/-- Bring the deriveds of `l` up to date (sec-updatederived), in the order of `l`. -/
def bring (stk : Stk) (l : List (Dep V)) (ds : DSt V) : DSt V :=
  l.foldl (fun a d => match d.sig with
    | .src _ => a
    | .der j => upd g σ stk j a) ds

theorem bring_append (stk : Stk) (l l' : List (Dep V)) (ds : DSt V) :
    bring g σ stk (l ++ l') ds = bring g σ stk l' (bring g σ stk l ds) := by
  unfold bring; rw [List.foldl_append]

/-- Step 4.b of IsDirty (sec-isdirty), with the runs in progress `stk`. -/
def checkAt (stk : Stk) : List (Dep V) → DSt V → Bool × DSt V
  | [], ds => (false, ds)
  | d :: rest, ds =>
    match d.sig with
    | .src i => if σ.ver i = d.ver then checkAt stk rest ds else (true, ds)
    | .der j =>
      let ds' := upd g σ stk j ds
      if ds'.ver j = d.ver then checkAt stk rest ds' else (true, ds')

omit g in
/-- Whether a derived is up to date does not depend on the statuses. -/
theorem OK.status {σ : Src V} {ds : DSt V} {x : Nat} (h : OK σ ds x) (f : Nat → Status) :
    OK σ { ds with status := f } x :=
  OK.keep (ds := ds) (ds' := { ds with status := f }) (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) h

/-- The check of an effect is `checkAt` with no run in progress. -/
theorem checkDepsTop_eq : ∀ (l : List (Dep V)) (ds : DSt V), checkDepsTop g σ l ds = checkAt g σ [] l ds
  | [], _ => rfl
  | d :: rest, ds => by
    unfold checkDepsTop checkAt
    split
    · rename_i i h; simp only [h]; split
      · exact checkDepsTop_eq rest ds
      · rfl
    · rename_i j h; simp only [h]; split
      · exact checkDepsTop_eq rest _
      · rfl

/-- The check of a derived `k`, whose dependencies have smaller numbers, is `checkAt` too. -/
theorem checkDeps_eq (k : Nat) (stk : Stk) : ∀ (l : List (Dep V)) (ds : DSt V),
    (∀ d ∈ l, ∀ j, d.sig = .der j → j < k) →
    checkDeps σ k (fun stk' j _ ds' => upd g σ stk' j ds') stk l ds = checkAt g σ stk l ds
  | [], _, _ => rfl
  | d :: rest, ds, h => by
    have h' : ∀ d ∈ rest, ∀ j, d.sig = .der j → j < k := fun d' hd' => h d' (List.mem_cons_of_mem _ hd')
    unfold checkDeps checkAt
    split
    · rename_i i hs; simp only [hs]; split
      · exact checkDeps_eq k stk rest ds h'
      · rfl
    · rename_i j hs; simp only [hs]
      rw [dite_eq_left (h d (List.mem_cons_self ..) j hs)]
      split
      · exact checkDeps_eq k stk rest _ h'
      · rfl

variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

/-- What bringing a list up to date guarantees. `P` are the deriveds that a read in progress has just
  connected (sec-get); they come after those of the list. -/
theorem bring_ok (stk : Stk) (P : Nat → Prop) : ∀ (l : List (Dep V)) (ds : DSt V),
    (∀ d ∈ l, ∀ j, d.sig = .der j → ∀ p, P p → j ≤ p) → Good g σ ds → ConnP P ds →
    Good g σ (bring g σ stk l ds) ∧ ConnP P (bring g σ stk l ds) ∧ (∃ b, Frame σ b ds (bring g σ stk l ds)) ∧
    Op g σ ds (bring g σ stk l ds) ∧ ∀ d ∈ l, ∀ j, d.sig = .der j → OK σ (bring g σ stk l ds) j
  | [], ds, _, hg, hp => ⟨hg, hp, ⟨0, Frame.refl _ _ _⟩, Op.refl ds, fun d hd => by simp at hd⟩
  | d :: rest, ds, hl, hg, hp => by
    have hl' := fun d' (hd' : d' ∈ rest) => hl d' (List.mem_cons_of_mem _ hd')
    have e : bring g σ stk (d :: rest) ds = bring g σ stk rest (bring g σ stk [d] ds) :=
      bring_append g σ stk [d] rest ds
    rw [e]
    cases hs : d.sig with
    | src i =>
      have e1 : bring g σ stk [d] ds = ds := by simp [bring, hs]
      rw [e1]
      obtain ⟨a, b, c, o, f⟩ := bring_ok stk P rest ds hl' hg hp
      refine ⟨a, b, c, o, fun d' hd' j hj => ?_⟩
      rcases List.mem_cons.mp hd' with h | h
      · subst h; rw [hs] at hj; cases hj
      · exact f d' h j hj
    | der m =>
      have e1 : bring g σ stk [d] ds = upd g σ stk m ds := by simp [bring, hs]
      rw [e1]
      have hPm := hl d (List.mem_cons_self ..) m hs
      obtain ⟨g1, o1, f1, _, _, _, p1, _⟩ := upd_ok hgr hrm stk m ds P hg hp hPm
      obtain ⟨a, b, ⟨n, c⟩, o, f⟩ := bring_ok stk P rest _ hl' g1 p1
      refine ⟨a, b, ⟨max (m + 1) n, (f1.mono (Nat.le_max_left ..)).trans (c.mono (Nat.le_max_right ..))⟩,
        (upd_op g σ hgr hrm stk m ds P hg hp hPm).trans o, fun d' hd' j hj => ?_⟩
      rcases List.mem_cons.mp hd' with h | h
      · subst h; rw [hs] at hj; cases hj; exact OK.keep c.ok o1
      · exact f d' h j hj

/-- **The check goes in the recorded order and stops at the first change**
  (reactivity.derived.check-order). If the check finds a change, the list is `pre ++ d :: post`
  where the check brought up to date exactly the dependencies `pre ++ [d]`, in this order: those of
  `pre` have the recorded versions, `d` has another one, and nothing was done for those of `post`. If it
  finds none, it brought up to date all of them, in order, and all have the recorded versions. -/
theorem checkAt_split (stk : Stk) (P : Nat → Prop) : ∀ (l : List (Dep V)) (ds : DSt V),
    (∀ d ∈ l, ∀ j, d.sig = .der j → ∀ p, P p → j ≤ p) → Good g σ ds → ConnP P ds →
    ((checkAt g σ stk l ds).1 = true → ∃ pre d post, l = pre ++ d :: post ∧
      (checkAt g σ stk l ds).2 = bring g σ stk (pre ++ [d]) ds ∧
      (∀ p ∈ pre, curVer σ (checkAt g σ stk l ds).2 p.sig = p.ver) ∧
      curVer σ (checkAt g σ stk l ds).2 d.sig ≠ d.ver) ∧
    ((checkAt g σ stk l ds).1 = false → (checkAt g σ stk l ds).2 = bring g σ stk l ds ∧
      ∀ p ∈ l, curVer σ (checkAt g σ stk l ds).2 p.sig = p.ver)
  | [], ds, _, _, _ => ⟨fun h => by simp [checkAt] at h, fun _ => ⟨rfl, fun p hp => by simp at hp⟩⟩
  | d :: rest, ds, hl, hg, hp => by
    have hl' := fun d' (hd' : d' ∈ rest) => hl d' (List.mem_cons_of_mem _ hd')
    cases hs : d.sig with
    | src i =>
      have e : checkAt g σ stk (d :: rest) ds = if σ.ver i = d.ver then checkAt g σ stk rest ds else (true, ds) := by
        conv => lhs; unfold checkAt
        rw [hs]
      have eb : ∀ l', bring g σ stk (d :: l') ds = bring g σ stk l' ds := fun l' => by simp [bring, hs]
      rw [e]
      split
      · rename_i hv
        obtain ⟨h1, h2⟩ := checkAt_split stk P rest ds hl' hg hp
        have hd : ∀ x : DSt V, curVer σ x d.sig = d.ver := fun x => by rw [hs]; exact hv
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨pre, d', post, r1, r2, r3, r4⟩ := h1 h
          refine ⟨d :: pre, d', post, by rw [r1]; rfl, by rw [r2]; exact (eb _).symm, fun p hp' => ?_, r4⟩
          rcases List.mem_cons.mp hp' with h' | h'
          · subst h'; exact hd _
          · exact r3 p h'
        · obtain ⟨r1, r2⟩ := h2 h
          refine ⟨by rw [r1]; exact (eb _).symm, fun p hp' => ?_⟩
          rcases List.mem_cons.mp hp' with h' | h'
          · subst h'; exact hd _
          · exact r2 p h'
      · rename_i hv
        refine ⟨fun _ => ⟨[], d, rest, rfl, by simp [bring, hs], fun p hp' => by simp at hp', ?_⟩, fun h => by simp at h⟩
        rw [hs]; exact hv
    | der j =>
      have e : checkAt g σ stk (d :: rest) ds = if (upd g σ stk j ds).ver j = d.ver then
          checkAt g σ stk rest (upd g σ stk j ds) else (true, upd g σ stk j ds) := by
        conv => lhs; unfold checkAt
        rw [hs]
      have eb : ∀ l', bring g σ stk (d :: l') ds = bring g σ stk l' (upd g σ stk j ds) := fun l' => by simp [bring, hs]
      obtain ⟨g1, o1, f1, _, _, _, p1, _⟩ := upd_ok hgr hrm stk j ds P hg hp (hl d (List.mem_cons_self ..) j hs)
      rw [e]
      split
      · rename_i hv
        obtain ⟨h1, h2⟩ := checkAt_split stk P rest _ hl' g1 p1
        -- `d` is up to date, so it keeps its version
        have hd : ∀ m, (∀ x ∈ m, x ∈ rest) → curVer σ (bring g σ stk m (upd g σ stk j ds)) d.sig = d.ver := by
          intro m hm
          obtain ⟨_, _, ⟨n, c⟩, _⟩ := bring_ok g σ hgr hrm stk P m _ (fun d' hd' => hl' d' (hm d' hd')) g1 p1
          rw [hs]; exact (c.ok j o1).2.1.trans hv
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨pre, d', post, r1, r2, r3, r4⟩ := h1 h
          refine ⟨d :: pre, d', post, by rw [r1]; rfl, by rw [r2]; exact (eb _).symm, fun p hp' => ?_, r4⟩
          rcases List.mem_cons.mp hp' with h' | h'
          · subst h'; rw [r2]; refine hd _ (fun x hx => ?_)
            rw [r1]; rcases List.mem_append.mp hx with h | h
            · exact List.mem_append_left _ h
            · rw [List.mem_singleton] at h; subst h; simp
          · exact r3 p h'
        · obtain ⟨r1, r2⟩ := h2 h
          refine ⟨by rw [r1]; exact (eb _).symm, fun p hp' => ?_⟩
          rcases List.mem_cons.mp hp' with h' | h'
          · subst h'; rw [r1]; exact hd _ (fun _ h => h)
          · exact r2 p h'
      · rename_i hv
        refine ⟨fun _ => ⟨[], d, rest, rfl, by simp [bring, hs], fun p hp' => by simp at hp', ?_⟩, fun h => by simp at h⟩
        rw [hs]; exact hv

/-- A version that differs from a recorded one keeps differing: a new version is greater. -/
theorem Op.differs {a b : DSt V} (h : Op g σ a b) {s : Sig} {n : Nat} (hn : n ≤ a.wv)
    (hd : curVer σ a s ≠ n) : curVer σ b s ≠ n := by
  rcases h.cur s with e | e
  · rw [e]; exact hd
  · omega

/-- **The check answers true exactly when a dependency, brought up to date, has another version**
  (reactivity.derived.maybe-dirty-check). -/
theorem checkAt_iff (stk : Stk) (P : Nat → Prop) (l : List (Dep V)) (ds : DSt V)
    (hl : ∀ d ∈ l, ∀ j, d.sig = .der j → ∀ p, P p → j ≤ p) (hv : ∀ d ∈ l, d.ver ≤ ds.wv)
    (hg : Good g σ ds) (hp : ConnP P ds) :
    (checkAt g σ stk l ds).1 = true ↔ ∃ d ∈ l, curVer σ (bring g σ stk l ds) d.sig ≠ d.ver := by
  obtain ⟨h1, h2⟩ := checkAt_split g σ hgr hrm stk P l ds hl hg hp
  constructor
  · intro h
    obtain ⟨pre, d, post, r1, r2, _, r4⟩ := h1 h
    have hd : d ∈ l := by rw [r1]; simp
    refine ⟨d, hd, ?_⟩
    have hsub : ∀ x ∈ pre ++ [d], x ∈ l := fun x hx => by
      rw [r1]; rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton] at h; subst h; simp
    obtain ⟨g1, p1, _, o1, _⟩ := bring_ok g σ hgr hrm stk P (pre ++ [d]) ds (fun x hx => hl x (hsub x hx)) hg hp
    obtain ⟨_, _, _, o2, _⟩ := bring_ok g σ hgr hrm stk P post _
      (fun x hx => hl x (by rw [r1]; simp [hx])) g1 p1
    have e : bring g σ stk l ds = bring g σ stk post (bring g σ stk (pre ++ [d]) ds) := by
      rw [← bring_append, r1]; simp
    rw [e]
    rw [r2] at r4
    exact o2.differs g σ hgr hrm (Nat.le_trans (hv d hd) o1.wv) r4
  · intro ⟨d, hd, hne⟩
    cases hb : (checkAt g σ stk l ds).1
    · obtain ⟨r1, r2⟩ := h2 hb
      rw [← r1] at hne; exact absurd (r2 d hd) hne
    · rfl

/-! ### Evaluations -/

/-- A derived whose source has another version than the one that its last evaluation read, or that has
  never been evaluated. -/
def SrcStale (ds : DSt V) (k : Nat) : Prop :=
  ds.val k = none ∨ ∃ d ∈ ds.deps k, ∃ i, d.sig = .src i ∧ σ.ver i ≠ d.ver

omit hgr hrm in
theorem SrcStale.not_ok {ds : DSt V} {k : Nat} (h : SrcStale σ ds k) : ¬ OK σ ds k := by
  refine Stale.not_ok (h.imp id ?_)
  rintro ⟨d, hd, i, hi, hne⟩
  exact ⟨d, hd, by rw [hi]; exact hne⟩

/-- **UpdateDerived evaluates a derived at most once, and evaluates `k` exactly when it is stale**: when
  IsDirty answers true for it (sec-updatederived). -/
theorem upd_runs (stk : Stk) (k : Nat) (ds : DSt V) (P : Nat → Prop) (hg : Good g σ ds) (hp : ConnP P ds)
    (hP : ∀ p, P p → k ≤ p) :
    (upd g σ stk k ds).runs k = if (isDirtyDer σ k (fun stk' j _ ds' => upd g σ stk' j ds') stk ds).1 = true
      then ds.runs k + 1 else ds.runs k := by
  have hrec : RecOK g σ k (fun stk' j _ ds' => upd g σ stk' j ds') :=
    fun stk' j _ ds' P' hg' hc' hP' => upd_ok hgr hrm stk' j ds' P' hg' hc' hP'
  rw [upd_eq]
  unfold updStep
  obtain ⟨g1, _, k1, _, p1, _, _, _⟩ := isDirtyDer_ok hrec stk P hP ds hg hp
  dsimp only
  split
  · unfold executeDer
    dsimp only
    obtain ⟨_, f2, _⟩ := runProg_ok hrec stk P hP (g.fn k) [] _ (hgr k) g1 p1 (fun d hd => by simp at hd)
      (fun _ d hd => by simp at hd)
    rw [(commitDer_value g stk k _ _ _).2.2.2.1, fset_same, (f2.above k (Nat.le_refl k)).1.2.2.2, k1.2.2.2]
  · exact k1.2.2.2

/-- **A derived whose source changed is evaluated when a reaction that depends on it is checked, once**
  (reactivity.derived.evaluated-by-dependents): bringing the dependencies `l` up to date evaluates
  each derived of `l` that is stale by a source exactly once, also when several of the others read it. -/
theorem bring_evaluates (stk : Stk) (P : Nat → Prop) (k : Nat) : ∀ (l : List (Dep V)) (ds : DSt V),
    (∀ d ∈ l, ∀ j, d.sig = .der j → ∀ p, P p → j ≤ p) → Good g σ ds → ConnP P ds → SrcStale σ ds k →
    Sig.der k ∈ sigs l → (bring g σ stk l ds).runs k = ds.runs k + 1
  | [], _, _, _, _, _, hk => by simp [sigs] at hk
  | d :: rest, ds, hl, hg, hp, hst, hk => by
    have hl' := fun d' (hd' : d' ∈ rest) => hl d' (List.mem_cons_of_mem _ hd')
    have e : bring g σ stk (d :: rest) ds = bring g σ stk rest (bring g σ stk [d] ds) :=
      bring_append g σ stk [d] rest ds
    have hl1 : ∀ d' ∈ [d], ∀ j, d'.sig = .der j → ∀ p, P p → j ≤ p := fun d' hd' => by
      rw [List.mem_singleton] at hd'; subst hd'; exact hl _ (List.mem_cons_self ..)
    obtain ⟨g1, p1, ⟨_, f1⟩, _, o1⟩ := bring_ok g σ hgr hrm stk P [d] ds hl1 hg hp
    obtain ⟨_, _, ⟨_, f2⟩, _⟩ := bring_ok g σ hgr hrm stk P rest _ hl' g1 p1
    rw [e]
    by_cases hr : (bring g σ stk [d] ds).runs k = ds.runs k
    · -- not evaluated yet: still stale, and in the rest of the list
      have hkp := (f1.runs k).2.2.2 hr
      have hst1 : SrcStale σ (bring g σ stk [d] ds) k := by
        rcases hst with h | ⟨d', hd', i, hi, hne⟩
        · exact Or.inl (by rw [hkp.1]; exact h)
        · exact Or.inr ⟨d', by rw [hkp.2.2.1]; exact hd', i, hi, hne⟩
      have hk' : Sig.der k ∈ sigs rest := by
        simp only [sigs, List.map_cons, List.mem_cons] at hk
        rcases hk with hk | hk
        · exact absurd (o1 d (List.mem_singleton.mpr rfl) k hk.symm) (hst1.not_ok σ)
        · exact hk
      rw [bring_evaluates stk P k rest _ hl' g1 p1 hst1 hk', hr]
    · have b1 := f1.runs k
      rw [(f2.ok k (b1.2.2.1 hr)).2.2.2]
      omega

end

/-! ### What nothing reads is not evaluated -/

section
variable (g : Graph V) (σ : Src V)

/-- No derived has `k` among its dependencies. -/
def NoReader (k : Nat) (ds : DSt V) : Prop := ∀ x, Sig.der k ∉ sigs (ds.deps x)

/-- After an operation on a state in which no derived has `k` as a dependency: `k` was not evaluated
  and still has no reader, or some derived read it, and is up to date with it as a dependency. -/
def UnQ (k : Nat) (ds ds' : DSt V) : Prop :=
  (ds'.runs k = ds.runs k ∧ NoReader k ds') ∨ ∃ x, Sig.der k ∈ sigs (ds'.deps x) ∧ OK σ ds' x

variable {σ}

theorem UnQ.ofLinks {k : Nat} {a b : DSt V} (h : LinkStep σ a b) (ha : NoReader k a) : UnQ σ k a b := by
  obtain ⟨_, _, h3, _, h5⟩ := h.links
  exact Or.inl ⟨by rw [h5], fun x => by rw [h3]; exact ha x⟩

theorem UnQ.trans {k n : Nat} {a b c : DSt V} (h1 : UnQ σ k a b) (h2 : NoReader k b → UnQ σ k b c)
    (hf : Frame σ n b c) : UnQ σ k a c := by
  rcases h1 with ⟨r, h⟩ | ⟨x, hx, ho⟩
  · exact (h2 h).imp (fun h' => ⟨h'.1.trans r, h'.2⟩) id
  · exact Or.inr ⟨x, by rw [(hf.ok x ho).2.2.1]; exact hx, OK.keep hf.ok ho⟩

variable (σ)
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

theorem upd_unQ (stk : Stk) (k x : Nat) (hkx : k ≠ x) (ds : DSt V) (P : Nat → Prop) (hg : Good g σ ds)
    (hp : ConnP P ds) (hP : ∀ p, P p → x ≤ p) (hn : NoReader k ds) : UnQ σ k ds (upd g σ stk x ds) := by
  have hrec : RecOK g σ x (fun stk' j _ ds' => upd g σ stk' j ds') :=
    fun stk' j _ ds' P' hg' hc' hP' => upd_ok hgr hrm stk' j ds' P' hg' hc' hP'
  have hrel : ∀ stk' j, j < x → k ≠ j → ∀ ds' (P' : Nat → Prop), Good g σ ds' → ConnP P' ds' →
      (∀ p, P' p → j ≤ p) → NoReader k ds' → UnQ σ k ds' (upd g σ stk' j ds') :=
    fun stk' j hj hkj ds' P' hg' hc' hP' hn' => upd_unQ stk' k j hkj ds' P' hg' hc' hP' hn'
  have hok := (upd_ok hgr hrm stk x ds P hg hp hP).2.1
  rw [upd_eq] at hok ⊢
  generalize hh : (fun stk' j (_ : j < x) ds' => upd g σ stk' j ds') = rec at hrec hok ⊢
  have hrel : ∀ stk' j (h : j < x), k ≠ j → ∀ ds' (P' : Nat → Prop), Good g σ ds' → ConnP P' ds' →
      (∀ p, P' p → j ≤ p) → NoReader k ds' → UnQ σ k ds' (rec stk' j h ds') := by subst hh; exact hrel
  clear hh
  have hcheck : ∀ (l : List (Dep V)) ds, (∀ d ∈ l, ∀ j, d.sig = .der j → j < x) → Sig.der k ∉ sigs l →
      Good g σ ds → ConnP P ds → NoReader k ds → UnQ σ k ds (checkDeps σ x rec stk l ds).2 := by
    intro l
    induction l with
    | nil => intro ds _ _ _ _ hn; exact Or.inl ⟨rfl, hn⟩
    | cons d rest ih =>
      intro ds hb hkl hg hp hn
      have hb' : ∀ d ∈ rest, ∀ j, d.sig = .der j → j < x := fun d' hd' => hb d' (List.mem_cons_of_mem _ hd')
      simp only [sigs, List.map_cons, List.mem_cons, not_or] at hkl
      unfold checkDeps
      split
      · split
        · exact ih ds hb' hkl.2 hg hp hn
        · exact Or.inl ⟨rfl, hn⟩
      · rename_i j hs
        have hj := hb d (List.mem_cons_self ..) j hs
        rw [dite_eq_left hj]
        have hP' : ∀ p, P p → j ≤ p := fun p h => by have := hP p h; omega
        have hkj : k ≠ j := fun e => hkl.1 (by rw [hs, e])
        have r1 := hrel stk j hj hkj ds P hg hp hP' hn
        obtain ⟨g1, _, _, _, _, _, p1, _⟩ := hrec stk j hj ds P hg hp hP'
        dsimp only
        split
        · obtain ⟨_, f2, _⟩ := checkDeps_ok hrec stk P hP rest _ hb' g1 p1
          exact r1.trans (ih _ hb' hkl.2 g1 p1) f2
        · exact r1
  have hdirty : UnQ σ k ds (isDirtyDer σ x rec stk ds).2 := by
    unfold isDirtyDer
    split
    · exact Or.inl ⟨rfl, hn⟩
    · exact Or.inl ⟨rfl, hn⟩
    · split
      · exact Or.inl ⟨rfl, hn⟩
      · have r1 := hcheck (ds.deps x) ds (hg.below x) (hn x) hg hp hn
        dsimp only
        split
        · exact r1
        · rcases r1 with ⟨a, b⟩ | ⟨y, a, b⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr ⟨y, a, OK.status b _⟩
  have hget : ∀ stk' s ds, s ≠ .der k → (∀ j, s = .der j → j < x) → Good g σ ds → ConnP P ds → NoReader k ds →
      UnQ σ k ds (getBelow σ x rec stk' s ds).1 := by
    intro stk' s ds hsk hs hg hp hn
    cases s with
    | src i => exact Or.inl ⟨rfl, hn⟩
    | der j =>
      have hj := hs j rfl
      have hkj : k ≠ j := fun e => hsk (by rw [e])
      simp only [getBelow, hj, dite_true, connGet_eq]
      have hPj : ∀ p, P p → j ≤ p := fun p h => by have := hP p h; omega
      split
      · have p1 := setConn_connP hp j
        have r2 := hrel stk' j hj hkj (setConn ds j) (fun x => P x ∨ x = j) (setConn_good hg j) p1
          (fun p h => h.elim (hPj p) (fun e => Nat.le_of_eq e.symm)) hn
        obtain ⟨g2, _⟩ := hrec stk' j hj (setConn ds j) (fun x => P x ∨ x = j) (setConn_good hg j) p1
          (fun p h => h.elim (hPj p) (fun e => Nat.le_of_eq e.symm))
        split
        · exact UnQ.trans (a := ds) (b := rec stk' j hj (setConn ds j)) r2 (UnQ.ofLinks (LinkStep.recon _ j))
            (recon_spec _ g2.below j).1.frame
        · exact r2
      · exact hrel stk' j hj hkj ds P hg hp hPj hn
  -- a run that reads `k` records it
  have hprog : ∀ (p : Prog V) (acc : List (Dep V)) ds, p.Below x → Good g σ ds → ConnP P ds → NoReader k ds →
      UnQ σ k ds (runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) p acc ds).1 ∨
      Sig.der k ∈ sigs (runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) p acc ds).2.2 := by
    intro p
    induction p with
    | pure v => intro acc ds _ _ _ hn; exact Or.inl (Or.inl ⟨rfl, hn⟩)
    | read s kp ih =>
      intro acc ds hb hg hp hn
      obtain ⟨hbs, hbk⟩ := hb
      have grow : ∀ (p : Prog V) (acc : List (Dep V)) ds, ∀ t ∈ sigs acc,
          t ∈ sigs (runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) p acc ds).2.2 := by
        intro p
        induction p with
        | pure v => intro acc ds t ht; exact ht
        | read s kp ih =>
          intro acc ds t ht
          simp only [runProg]
          exact ih _ _ _ t (by rw [sigs_record]; exact mem_addNew.mpr (Or.inl ht))
      obtain ⟨g1, f1, _, p1, _⟩ := getBelow_ok hrec ((sigs acc ++ [s]) :: stk) P hP s hbs ds hg hp
      simp only [runProg]
      by_cases hsk : s = .der k
      · right
        exact grow _ _ _ _ (by rw [sigs_record]; exact mem_addNew.mpr (Or.inr hsk.symm))
      · have r1 := hget ((sigs acc ++ [s]) :: stk) s ds hsk hbs hg hp hn
        rcases r1 with ⟨r, hn1⟩ | ⟨y, hy, ho⟩
        · rcases ih _ (record acc s (curVer σ (getBelow σ x rec ((sigs acc ++ [s]) :: stk) s ds).1 s)
            (getBelow σ x rec ((sigs acc ++ [s]) :: stk) s ds).2) _ (hbk _) g1 p1 hn1 with h | h
          · exact Or.inl (h.imp (fun h' => ⟨h'.1.trans r, h'.2⟩) id)
          · exact Or.inr h
        · -- some derived has recorded `k`, and keeps it
          left; right
          have fr : ∀ (p : Prog V) (acc : List (Dep V)) ds, p.Below x → Good g σ ds → ConnP P ds →
              Frame σ x ds (runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) p acc ds).1 := by
            intro p
            induction p with
            | pure v => intro acc ds _ _ _; exact Frame.refl _ _ _
            | read s kp ih =>
              intro acc ds hb hg hp
              obtain ⟨g1, f1, _, p1, _⟩ := getBelow_ok hrec ((sigs acc ++ [s]) :: stk) P hP s hb.1 ds hg hp
              simp only [runProg]
              exact f1.trans (ih _ _ _ (hb.2 _) g1 p1)
          have f2 := fr (kp (getBelow σ x rec ((sigs acc ++ [s]) :: stk) s ds).2)
            (record acc s (curVer σ (getBelow σ x rec ((sigs acc ++ [s]) :: stk) s ds).1 s)
              (getBelow σ x rec ((sigs acc ++ [s]) :: stk) s ds).2) _ (hbk _) g1 p1
          exact ⟨y, by rw [(f2.ok y ho).2.2.1]; exact hy, OK.keep f2.ok ho⟩
  unfold updStep at hok ⊢
  obtain ⟨g1, _, _, _, p1, _, st1, _⟩ := isDirtyDer_ok hrec stk P hP ds hg hp
  dsimp only at hok ⊢
  split at hok
  · rename_i hb
    rw [ite_eq_left hb]
    have hs := st1 hb
    generalize (isDirtyDer σ x rec stk ds).2 = ds1 at g1 p1 hs hdirty hok ⊢
    unfold executeDer at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨_, f2, _⟩ := runProg_ok hrec stk P hP (g.fn x) [] ds1 (hgr x) g1 p1 (fun d hd => by simp at hd)
      (fun _ d hd => by simp at hd)
    have hs2 := (Stale.frame g1 f2 (Nat.le_refl x) hs).not_ok
    -- the state when the run of `x` ends
    have hrun : UnQ σ k ds (runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) (g.fn x) [] ds1).1 ∨
        Sig.der k ∈ sigs (runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) (g.fn x) [] ds1).2.2 := by
      rcases hdirty with ⟨r, hn1⟩ | ⟨y, hy, ho⟩
      · exact (hprog (g.fn x) [] ds1 (hgr x) g1 p1 hn1).imp (fun h => h.imp (fun h' => ⟨h'.1.trans r, h'.2⟩) id) id
      · exact Or.inl (Or.inr ⟨y, by rw [(f2.ok y ho).2.2.1]; exact hy, OK.keep f2.ok ho⟩)
    generalize runProg σ (fun acc s => getBelow σ x rec ((sigs acc ++ [s]) :: stk) s) (g.fn x) [] ds1 = r at hrun hs2 hok ⊢
    obtain ⟨c1, _, _, c4, c5⟩ := commitDer_value g stk x r.2.2 r.2.1 r.1
    by_cases hka : Sig.der k ∈ sigs r.2.2
    · exact Or.inr ⟨x, by rw [c5, fset_same]; exact hka, hok⟩
    · rcases hrun.resolve_right hka with ⟨h1, h2⟩ | ⟨y, hy, ho⟩
      · refine Or.inl ⟨by rw [c4, fset_ne _ _ hkx]; exact h1, fun z => ?_⟩
        rw [c5]
        by_cases hz : z = x
        · subst hz; rw [fset_same]; exact hka
        · rw [fset_ne _ _ hz]; exact h2 z
      · have hyx : y ≠ x := fun e => hs2 (e ▸ ho)
        refine Or.inr ⟨y, by rw [c5, fset_ne _ _ hyx]; exact hy, OK.after hok (fun z hz => ?_) hs2 ho⟩
        exact ⟨(c1 z hz).1, (c1 z hz).2, by rw [c5, fset_ne _ _ hz], by rw [c4, fset_ne _ _ hz]⟩
  · rename_i hb
    rw [ite_eq_right hb]; exact hdirty
termination_by x

/-- **A derived that nothing reads is not evaluated** (reactivity.derived.unread-not-evaluated): if no
  derived has `k` as a dependency before UpdateDerived of another derived, nor after it, `k` was not
  evaluated. -/
theorem upd_unread (stk : Stk) (k x : Nat) (hkx : k ≠ x) (ds : DSt V) (P : Nat → Prop) (hg : Good g σ ds)
    (hp : ConnP P ds) (hP : ∀ p, P p → x ≤ p) (hn : NoReader k ds) (hn' : NoReader k (upd g σ stk x ds)) :
    (upd g σ stk x ds).runs k = ds.runs k :=
  (upd_unQ g σ hgr hrm stk k x hkx ds P hg hp hP hn).elim (·.1) (fun ⟨y, hy, _⟩ => absurd hy (hn' y))

/-- The same for a check of the dependencies `l`, none of which is `k`. -/
theorem bring_unQ (stk : Stk) (k : Nat) (P : Nat → Prop) : ∀ (l : List (Dep V)) (ds : DSt V),
    (∀ d ∈ l, ∀ j, d.sig = .der j → ∀ p, P p → j ≤ p) → Good g σ ds → ConnP P ds → Sig.der k ∉ sigs l →
    NoReader k ds → UnQ σ k ds (bring g σ stk l ds)
  | [], _, _, _, _, _, hn => Or.inl ⟨rfl, hn⟩
  | d :: rest, ds, hl, hg, hp, hk, hn => by
    have hl' := fun d' (hd' : d' ∈ rest) => hl d' (List.mem_cons_of_mem _ hd')
    simp only [sigs, List.map_cons, List.mem_cons, not_or] at hk
    have e : bring g σ stk (d :: rest) ds = bring g σ stk rest (bring g σ stk [d] ds) :=
      bring_append g σ stk [d] rest ds
    rw [e]
    cases hs : d.sig with
    | src i =>
      have e1 : bring g σ stk [d] ds = ds := by simp [bring, hs]
      rw [e1]; exact bring_unQ stk k P rest ds hl' hg hp hk.2 hn
    | der m =>
      have e1 : bring g σ stk [d] ds = upd g σ stk m ds := by simp [bring, hs]
      rw [e1]
      have hPm := hl d (List.mem_cons_self ..) m hs
      obtain ⟨g1, _, _, _, _, _, p1, _⟩ := upd_ok hgr hrm stk m ds P hg hp hPm
      obtain ⟨_, _, ⟨_, c⟩, _⟩ := bring_ok g σ hgr hrm stk P rest _ hl' g1 p1
      exact (upd_unQ g σ hgr hrm stk k m (fun e => hk.1 (by rw [hs, e])) ds P hg hp hPm hn).trans
        (bring_unQ stk k P rest _ hl' g1 p1 hk.2) c

end

end SvelteReactivity.Pkg07Reactivity06
