/-
  Annex D.1, package 06-props-08: what InspectSnapshot (sec-evaluateinspect) reads and returns.

  `cloneC_reads`: Clone is a depth-first search. When it completes, every array and plain object
  that it entered has been read completely (`Ent`): of an array, `length` and every index below it,
  present or not; of a plain object, [[Version]] and every own String property; and its copy
  holds, for each of these properties, the image (`Img`) of its value. The values that a
  property holds are entered in turn, so this extends to any depth (`Reach`, `covered`).

  The proof uses the description of the reads of state proxies of
  `Pkg14ElementDirectives06Reads.lean` (`Wp`, `Ok`, `Later`).

  Clause references: sec-evaluateinspect, sec-snapshot-clone, sec-stateproxyget, sec-stateproxyhas,
  sec-stateproxyownkeys.
-/
import SvelteReactivity.Pkg06Props08Reqs
import SvelteReactivity.Pkg14ElementDirectives06Deep

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg14ElementDirectives06

variable {P : Type} [DecidableEq P] (E : Env P)

/-! ### Getters -/

/-- `g` is a getter that a property read can call: that of an own or an inherited accessor property of an object of
  the memory `os` or of an object outside it (sec-stateproxyget). -/
def IsGetter (os : List (HObj P)) (g : Nat) : Prop :=
  ∃ t k s e c, tGop E os t k = some (.acc (some g) s e c) ∨ tInh E os t k = some (.acc (some g) s e c)

/-- The getters of the objects only read (step 6 of sec-stateproxyget): they perform no Set, whether they
  complete or throw, the memory that they leave is a later one, and they return no state proxy that
  does not exist. It says nothing about the other functions of the program: a callback, for
  example, may do anything. -/
def GettersRead (os : List (HObj P)) : Prop := ∀ g, IsGetter E os g → ∀ v (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P),
  h.objs = os → Ok E σ h → Here E h v →
  Wp eq σ (E.fns g v []) h (fun res _ => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x)

/-- If all the functions of the program only read, the getters do. -/
theorem gettersRead_of_envReads {E : Env P} (hF : EnvReads E) (os : List (HObj P)) : GettersRead E os :=
  fun g _ v eq σ h _ o hv => hF g v [] eq σ h o hv

/-! ### The properties that a value holds -/

/-- The property `k` of `v` holds the value `x`: in its source, or in the target if it has no source; not
  the result of a getter (sec-stateproxyget). -/
def Holds (σ : Nat → SV P) (h : H P) (v : XJ P) (k : PKey) (x : XJ P) : Prop :=
  match proxyOf E v with
  | some i => ∃ r, prxAt h i = some r ∧ (match srcOf r.sources k with
    | some s => valOf σ h s = .js x
    | none => ∃ w e c, tGop E h.objs r.target k = some (.data x w e c))
  | none => ∃ w e c, tGop E h.objs v k = some (.data x w e c)

/-- If `v` is a state proxy and `k` a property that has a source or can have one, its source is among `T`. -/
def KRead (σ : Nat → SV P) (h : H P) (T : List Nat) (v : XJ P) (k : PKey) : Prop :=
  ∀ i r, proxyOf E v = some i → prxAt h i = some r →
    (StateExt.tracked E h.objs r.target k = true ∨ ∃ s, srcOf r.sources k = some s ∧ valOf σ h s ≠ .missing) →
    ∃ s, srcOf r.sources k = some s ∧ s ∈ T

/-- The same also for a key that the proxy does not have: it has a source, which is among `T`, so adding
  the property changes that source (sec-stateproxyhas). -/
def KAll (h : H P) (T : List Nat) (v : XJ P) (k : PKey) : Prop :=
  ∀ i r, proxyOf E v = some i → prxAt h i = some r →
    (tHas E h.objs r.target k = false ∨ StateExt.tracked E h.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) →
    ∃ s, srcOf r.sources k = some s ∧ s ∈ T

variable {E} {σ : Nat → SV P}

theorem KAll.read {h : H P} {T : List Nat} {v : XJ P} {k : PKey} (a : KAll E h T v k) : KRead E σ h T v k := by
  intro i r hi hr hs
  refine a i r hi hr (Or.inr ?_)
  rcases hs with hs | ⟨s, hs, _⟩
  · exact Or.inl hs
  · exact Or.inr (by rw [hs]; rfl)

theorem KRead.later {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T') {v : XJ P} (hv : Here E h v)
    {k : PKey} (d : KRead E σ h T v k) : KRead E σ h' T' v k := by
  intro i r' hi hr' hs
  obtain ⟨r, hr⟩ := hv i hi
  have ht := (a.same hr hr').1
  rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
  · obtain ⟨s', h4, h5⟩ := d i r hi hr (by
      rcases hs with hs | ⟨s2, hs, hv2⟩
      · rw [ht, a.objs] at hs; exact Or.inl hs
      · rw [h2] at hs; cases hs; exact Or.inr ⟨s, h1, by rw [← h3]; exact hv2⟩)
    exact ⟨s', by rw [h2, ← h1]; exact h4, hTT _ h5⟩
  · obtain ⟨s', h4, _⟩ := d i r hi hr (by
      rcases hs with hs | ⟨s2, hs, _⟩
      · rw [ht, a.objs] at hs; exact Or.inl hs
      · rw [h2] at hs; cases hs)
    rw [h1] at h4; cases h4
  · rcases h3 with ⟨h3, h4⟩ | ⟨_, h3⟩
    · rcases hs with hs | ⟨s2, hs, hv2⟩
      · rw [ht, a.objs] at hs
        obtain ⟨s', h4, _⟩ := d i r hi hr (Or.inl hs)
        rw [h1] at h4; cases h4
      · rw [h2] at hs; cases hs; exact absurd h3 hv2
    · obtain ⟨s', h4, _⟩ := d i r hi hr (Or.inl h3)
      rw [h1] at h4; cases h4

theorem KAll.later {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T') {v : XJ P} (hv : Here E h v)
    {k : PKey} (d : KAll E h T v k) : KAll E h' T' v k := by
  intro i r' hi hr' hs
  obtain ⟨r, hr⟩ := hv i hi
  have ht := (a.same hr hr').1
  rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
  · obtain ⟨s', h4, h5⟩ := d i r hi hr (Or.inr (Or.inr (by rw [h1]; rfl)))
    exact ⟨s', by rw [h2, ← h1]; exact h4, hTT _ h5⟩
  · rw [ht, a.objs, h2] at hs
    obtain ⟨s', h4, _⟩ := d i r hi hr (by rw [h1]; exact hs)
    rw [h1] at h4; cases h4
  · obtain ⟨s', h4, _⟩ := d i r hi hr (by
      rcases h3 with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3))
    rw [h1] at h4; cases h4

/-- Reads do not change what a property holds, once its source has been read. -/
theorem Holds.back {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T : List Nat} {v : XJ P} (hv : Here E h v) {k : PKey}
    (d : KRead E σ h T v k) {x : XJ P} (hx : Holds E σ h' v k x) : Holds E σ h v k x := by
  unfold Holds at hx ⊢
  split at hx
  · rename_i i hi
    obtain ⟨r', hr', hx⟩ := hx
    obtain ⟨r, hr⟩ := hv i hi
    have ht := (a.same hr hr').1
    refine ⟨r, hr, ?_⟩
    rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
    · simp only [h1]; simp only [h2, h3] at hx; exact hx
    · simp only [h1]; simp only [h2, ht, a.objs] at hx; exact hx
    · rcases h3 with ⟨h3, _⟩ | ⟨_, h3⟩
      · simp only [h2] at hx; rw [hx] at h3; cases h3
      · obtain ⟨s', h4, _⟩ := d i r hi hr (Or.inl h3)
        rw [h1] at h4; cases h4
  · rw [a.objs] at hx; exact hx

variable {eq : Nat → SV P → SV P → Bool}

/-- **StateProxyGet (sec-stateproxyget) during a run that only reads**, as in
  `Pkg14ElementDirectives06Reads.lean`, but with a hypothesis on the getters only. -/
theorem pget_reads (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) {h : H P} (o : Ok E σ h) (hos : h.objs = os) (i : Nat) (k : PKey) :
    Wp eq σ (pget E i k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧ KeyRead E σ i k res T) := by
  have dec : ∀ {h' : H P} {s : Nat}, Ok E σ h' → s < h'.nsrc → ∀ x h2, (.ok (decode (valOf σ h' s)) h' : Res P (XJ P)) = .ok x h2 → Here E h2 x := by
    intro h' s o' hs x h2 he
    cases he
    cases hv : valOf σ h' s with
    | js x => exact o'.vals s x hs hv
    | _ => intro j hj; cases hj
  cases hr : prxAt h i with
  | none =>
    refine Wp.run (r := .ok .undef h) (by simp [pget, hr, M.pure]) ⟨⟨⟨o, Later.refl E σ h⟩, fun x _ he => by cases he; intro j hj; cases hj⟩, fun r h2 => ?_⟩
    simp only [Res.mem] at h2; rw [hr] at h2; cases h2
  | some r =>
    cases hs : srcOf r.sources k with
    | some s =>
      refine Wp.congr (m' := M.bind (M.getS s) (fun v => M.pure (decode v))) (by simp only [pget, hr, hs]) ?_
      refine Wp.bind (Wp.getS o.untrack o.owned (Wp.pure ⟨⟨⟨o, Later.refl E σ h⟩, dec o ((o.srcs i r hr).2 _ (srcOf_mem' _ _ _ hs))⟩, fun r2 h2 => ?_⟩))
      simp only [Res.mem] at h2; rw [hr] at h2; cases h2
      exact Or.inl ⟨s, hs, by simp, rfl⟩
    | none =>
      by_cases hc : tHas E h.objs r.target k = false ∨ StateExt.tracked E h.objs r.target k = true
      · refine Wp.congr (m' := M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init =>
          M.bind (createProp i k init) (fun s => M.bind (M.getS s) (fun v => M.pure (decode v))))) ?_ ?_
        · have hc' : (!tHas E h.objs r.target k || StateExt.tracked E h.objs r.target k) = true := by
            rcases hc with hc | hc <;> simp [hc]
          simp only [pget, hr, hs, hc', ↓reduceIte]
        · obtain ⟨v, h1, e1, o1, l1, r1, c1, w1⟩ := initial_run o hr hT k hc
          rw [← l1.objs] at c1
          obtain ⟨h2, e2, o2, l2, r2, v2, n2⟩ := createProp_run o1 r1 k v c1 w1
          refine Wp.bind (Wp.run e1 (Wp.bind (Wp.run e2 (Wp.bind (Wp.getS o2.untrack o2.owned (Wp.pure ⟨⟨⟨o2, l1.trans E o1 l2⟩, dec o2 (by rw [n2]; exact Nat.lt_succ_self _)⟩, fun r3 h3 => ?_⟩))))))
          simp only [Res.mem] at h3; rw [r2] at h3; cases h3
          exact Or.inl ⟨h1.nsrc, by simp only [srcOf_app, hs, srcOf, ↓reduceIte], by simp, rfl⟩
      · have h1 : tHas E h.objs r.target k = true := by cases hh : tHas E h.objs r.target k <;> simp [hh] at hc ⊢
        have h2 : StateExt.tracked E h.objs r.target k = false := by cases hh : StateExt.tracked E h.objs r.target k <;> simp [hh] at hc ⊢
        refine Wp.congr (m' := tGet E r.target k (.prx i)) (by simp [pget, hr, hs, h1, h2]) ?_
        have fin : ∀ (res : Res P (XJ P)) (T : List Nat), ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) →
            (∀ x w e c, tGop E h.objs r.target k = some (.data x w e c) → res = .ok x res.mem) →
            ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧ KeyRead E σ i k res T := by
          intro res T hol' hx
          have hol := hol'.1
          refine ⟨hol', fun r2 hr2 => Or.inr ?_⟩
          have ht := (hol.2.same hr hr2).1
          rcases hol.2.src o hr hr2 k with ⟨s, a1, _⟩ | ⟨_, a2⟩ | ⟨_, s, _, a3⟩
          · rw [hs] at a1; cases a1
          · rw [ht, hol.2.objs]; exact ⟨a2, h2, hx⟩
          · rcases a3 with ⟨_, a3⟩ | ⟨_, a3⟩
            · rw [h1] at a3; cases a3
            · rw [h2] at a3; cases a3
        have call : ∀ d : Option (Desc P), (∀ x w e c, d = some (.data x w e c) → Here E h x) → (∀ x w e c, tGop E h.objs r.target k = some (.data x w e c) → d = some (.data x w e c)) →
            (∀ g s e c, d = some (.acc (some g) s e c) → IsGetter E os g) →
            Wp eq σ (match d with
              | some (.data v _ _ _) => M.pure v
              | some (.acc (some g) _ _ _) => E.fns g (.prx i) []
              | _ => M.pure .undef) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧ KeyRead E σ i k res T) := by
          intro d hw hd hg
          split
          · refine Wp.pure (fin _ _ ⟨⟨o, Later.refl E σ h⟩, fun x h2 he => by cases he; exact hw _ _ _ _ rfl⟩ (fun x w e c hx => ?_))
            have := hd _ _ _ _ hx; cases this; rfl
          · exact (hF _ (hg _ _ _ _ rfl) _ eq σ h hos o (fun j hj => by cases hj; exact ⟨r, hr⟩)).mono (fun res T hq => fin res T hq (fun x w e c hx => by have := hd _ _ _ _ hx; cases this))
          · rename_i n1 n2
            exact Wp.pure (fin _ _ ⟨⟨o, Later.refl E σ h⟩, fun x h2 he => by cases he; intro j hj; cases hj⟩ (fun x w e c hx => absurd (hd _ _ _ _ hx) (n1 _ _ _ _)))
        cases hd : tGop E h.objs r.target k with
        | some d => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (some d) (fun x w e c he => by cases he; exact o.objs _ _ _ _ _ _ hd) (fun x w e c hx => by rw [← hd]; exact hx) (fun g s e c he => by cases he; exact ⟨_, _, _, _, _, Or.inl (by rw [← hos]; exact hd)⟩))
        | none => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (tInh E h.objs r.target k) (fun x w e c he => o.inh _ _ _ _ _ _ he) (fun x w e c hx => by rw [hd] at hx; cases hx) (fun g s e c he => ⟨_, _, _, _, _, Or.inr (by rw [← hos]; exact he)⟩))

/-- [[Get]] during a run that only reads: the source of the property has been read, and the value that the
  property holds is the result. -/
theorem vGet_holds (hT : TLaws E.T) {os : List (HObj P)} (hF : GettersRead E os) {h : H P} (o : Ok E σ h) (hos : h.objs = os) (v : XJ P) (hv : Here E h v) (k : PKey) :
    Wp eq σ (vGet E v k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, Holds E σ res.mem v k x → res = .ok x res.mem) ∧ KRead E σ res.mem T v k) := by
  cases hi : proxyOf E v with
  | some i =>
    refine Wp.congr (m' := pget E i k) (by simp only [vGet, hi]) ((Pkg06Props08.pget_reads hT hF o hos i k).mono (fun res T ⟨h1, h2⟩ => ⟨h1, fun x hx => ?_, fun j r hj hr hs => ?_⟩))
    · simp only [Holds, hi] at hx
      obtain ⟨r, hr, hx⟩ := hx
      rcases h2 r hr with ⟨s, h3, _, h4⟩ | ⟨h3, _, h4⟩
      · simp only [h3] at hx; rw [hx] at h4; exact h4
      · simp only [h3] at hx; obtain ⟨w, e, c, hx⟩ := hx; exact h4 x w e c hx
    · rw [hi] at hj; cases hj
      rcases h2 r hr with ⟨s, h3, h4, _⟩ | ⟨h3, h4, _⟩
      · exact ⟨s, h3, h4⟩
      · rw [h3, h4] at hs
        rcases hs with hs | ⟨_, hs, _⟩ <;> cases hs
  | none =>
    have kr : ∀ (h' : H P) T, KRead E σ h' T v k := fun h' T i r hj => by rw [hi] at hj; cases hj
    have triv : ∀ (x0 : XJ P), Here E h x0 → (∀ x, Holds E σ h v k x → x = x0) → Wp eq σ (M.pure x0) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, Holds E σ res.mem v k x → res = .ok x res.mem) ∧ KRead E σ res.mem T v k) :=
      fun x0 h0 hx => Wp.pure ⟨⟨⟨o, Later.refl E σ h⟩, fun x h' he => by cases he; exact h0⟩, fun x hp => by rw [hx x hp]; rfl, kr _ _⟩
    have undef : (∀ x, ¬ Holds E σ h v k x) → _ := fun hn => triv .undef (fun j hj => by cases hj) (fun x hx => absurd hx (hn x))
    have obj : vGet E v k = tGet E v k v → Wp eq σ (vGet E v k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, Holds E σ res.mem v k x → res = .ok x res.mem) ∧ KRead E σ res.mem T v k) := by
      intro he
      rw [he]
      have pv : ∀ x, Holds E σ h v k x → ∃ w e c, tGop E h.objs v k = some (.data x w e c) := fun x hx => by
        simp only [Holds, hi] at hx; exact hx
      have call : ∀ d : Option (Desc P), (∀ x w e c, d = some (.data x w e c) → Here E h x) → (∀ x, Holds E σ h v k x → ∃ w e c, d = some (.data x w e c)) →
          (∀ g s e c, d = some (.acc (some g) s e c) → IsGetter E os g) →
          Wp eq σ (match d with
            | some (.data v _ _ _) => M.pure v
            | some (.acc (some g) _ _ _) => E.fns g v []
            | _ => M.pure .undef) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, Holds E σ res.mem v k x → res = .ok x res.mem) ∧ KRead E σ res.mem T v k) := by
        intro d hw hd hg
        split
        · exact triv _ (hw _ _ _ _ rfl) (fun x hx => by obtain ⟨w, e, c, h1⟩ := hd x hx; cases h1; rfl)
        · refine (hF _ (hg _ _ _ _ rfl) _ eq σ h hos o hv).mono (fun res T hq => ⟨hq, fun x hx => ?_, kr _ _⟩)
          have hx' : Holds E σ h v k x := by
            simp only [Holds, hi] at hx ⊢; rw [hq.1.2.objs] at hx; exact hx
          obtain ⟨w, e, c, h1⟩ := hd x hx'; cases h1
        · rename_i n1 n2
          exact undef (fun x hx => by obtain ⟨w, e, c, h1⟩ := hd x hx; exact n1 _ _ _ _ h1)
      cases hd : tGop E h.objs v k with
      | some d => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (some d) (fun x w e c he => by cases he; exact o.objs _ _ _ _ _ _ hd) (fun x hx => by rw [← hd]; exact pv x hx) (fun g s e c he => by cases he; exact ⟨_, _, _, _, _, Or.inl (by rw [← hos]; exact hd)⟩))
      | none => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (tInh E h.objs v k) (fun x w e c he => o.inh _ _ _ _ _ _ he) (fun x hx => by obtain ⟨w, e, c, h1⟩ := pv x hx; rw [hd] at h1; cases h1) (fun g s e c he => ⟨_, _, _, _, _, Or.inr (by rw [← hos]; exact he)⟩))
    cases v with
    | ext a => exact obj (by simp only [vGet, hi])
    | ho a => exact obj (by simp only [vGet, hi])
    | _ => exact Wp.congr (m' := M.pure .undef) (by simp only [vGet, hi]; rfl) (undef (fun x hx => by simp only [Holds, hi, tGop] at hx; obtain ⟨_, _, _, h1⟩ := hx; cases h1))

/-- [[HasProperty]] during a run of a reaction: the source of the key, also of an absent one, has been read,
  and a property that holds a value is present (sec-stateproxyhas). -/
theorem vHas_holds (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) (k : PKey) :
    Wp eq σ (vHas E v k) h (fun res T => ∃ b h', res = .ok b h' ∧ Ok E σ h' ∧ Later E σ h h' ∧ KAll E h' T v k ∧
      ∀ x, Holds E σ h' v k x → b = true) := by
  cases hi : proxyOf E v with
  | none =>
    refine Wp.run (r := .ok (tHas E h.objs v k) h) (by simp only [vHas, hi, M.pure]) ⟨_, h, rfl, o, Later.refl E σ h, fun i r hj => (by rw [hi] at hj; cases hj), fun x hx => ?_⟩
    simp only [Holds, hi] at hx
    obtain ⟨w, e, c, hx⟩ := hx
    exact tHas_of_gop E hT h v k _ hx
  | some i =>
    obtain ⟨r, hr⟩ := hv i hi
    refine Wp.congr (m' := phas E i k) (by simp only [vHas, hi]) ?_
    have hold : ∀ {h' : H P} {r' : PR P}, prxAt h' i = some r' → ∀ x, Holds E σ h' v k x →
        (match srcOf r'.sources k with | some s => valOf σ h' s = .js x | none => ∃ w e c, tGop E h'.objs r'.target k = some (.data x w e c)) := by
      intro h' r' hr' x hx
      simp only [Holds, hi] at hx
      obtain ⟨r2, h2, hx⟩ := hx
      rw [hr'] at h2; cases h2; exact hx
    cases hs : srcOf r.sources k with
    | some s =>
      refine Wp.congr (m' := M.bind (M.bind (M.peekS s) (fun v => M.pure (decide (v ≠ .missing) || tHas E h.objs r.target k)))
        (fun has => M.bind (M.pure s) (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))))) ?_ ?_
      · simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ↓reduceIte]
      · refine Wp.bind (Wp.bind (Wp.peekS (Wp.pure (Wp.bind (Wp.pure (Wp.bind (Wp.getS o.untrack o.owned (Wp.pure ⟨_, h, rfl, o, Later.refl E σ h, fun j r2 hj h2 _ => ?_, fun x hx => ?_⟩))))))))
        · rw [hi] at hj; cases hj; rw [hr] at h2; cases h2; exact ⟨s, hs, by simp⟩
        · have := hold hr x hx
          simp only [hs, valOf] at this
          simp [this]
    | none =>
      by_cases hc : (inReaction h && (!tHas E h.objs r.target k || StateExt.tracked E h.objs r.target k)) = true
      · refine Wp.congr (m' := M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init)) (fun s =>
          M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else tHas E h.objs r.target k)))) ?_ ?_
        · simp only [phas, hr, hs, M.bind, M.pure, Prg.bind, Option.isSome_none, Bool.false_or, hc, ↓reduceIte]
        · have hc2 : tHas E h.objs r.target k = false ∨ StateExt.tracked E h.objs r.target k = true := by
            cases hh : tHas E h.objs r.target k <;> simp [hh] at hc ⊢; exact hc.2
          obtain ⟨v0, h1, e1, o1, l1, r1, c1, w1⟩ := initial_run o hr hT k hc2
          have c0 := c1
          rw [← l1.objs] at c1
          obtain ⟨h2, e2, o2, l2, r2, v2, _⟩ := createProp_run o1 r1 k v0 c1 w1
          have hs2 : srcOf (r.sources ++ [(k, h1.nsrc)]) k = some h1.nsrc := by simp only [srcOf_app, hs, srcOf, ↓reduceIte]
          refine Wp.bind (Wp.bind (Wp.run e1 (Wp.run e2 (Wp.bind (Wp.getS o2.untrack o2.owned (Wp.pure ⟨_, h2, rfl, o2, l1.trans E o1 l2, fun j r3 hj h3 _ => ?_, fun x hx => ?_⟩))))))
          · rw [hi] at hj; cases hj; rw [r2] at h3; cases h3
            exact ⟨h1.nsrc, hs2, by simp⟩
          · have := hold r2 x hx
            simp only [hs2] at this
            rw [v2] at this
            rcases c0 with ⟨c0, _⟩ | ⟨_, c0⟩
            · rw [this] at c0; cases c0
            · obtain ⟨y, e, c, hd⟩ := tracked_desc c0
              have ht := tHas_of_gop E hT h r.target k _ hd
              have hv0 : M.resolve h2 h1.nsrc (σ h1.nsrc) = v0 := v2
              simp [hv0, this, ht]
      · have hc' : tHas E h.objs r.target k = true ∧ StateExt.tracked E h.objs r.target k = false := by
          rw [o.rx, Bool.true_and] at hc
          cases hh : tHas E h.objs r.target k <;> cases ht : StateExt.tracked E h.objs r.target k <;> simp [hh, ht] at hc ⊢
        refine Wp.run (r := .ok (tHas E h.objs r.target k) h) ?_ ⟨_, h, rfl, o, Later.refl E σ h, fun j r2 hj h2 h4 => ?_, fun _ _ => hc'.1⟩
        · simp only [phas, hr, hs, M.bind, M.pure, Prg.bind, Option.isSome_none, Bool.false_or, hc, Bool.false_eq_true, ↓reduceIte]
        · rw [hi] at hj; cases hj; rw [hr] at h2; cases h2
          simp [hc'.1, hc'.2, hs] at h4

theorem Wp.and {α : Type} {m : M P α} {h : H P} {Q R : Res P α → List Nat → Prop} (a : Wp eq σ m h Q) (b : Wp eq σ m h R) :
    Wp eq σ m h (fun r T => Q r T ∧ R r T) := ⟨a.1, a.2, b.2⟩

/-! ### What a copy may contain -/

variable (E) in
/-- [[HasProperty]] of `v` for the key `k` (sec-stateproxyhas): its source is not `~missing~`, or it has no
  source and the target has the property. -/
def Present (σ : Nat → SV P) (h : H P) (v : XJ P) (k : PKey) : Prop :=
  match proxyOf E v with
  | some i => ∃ r, prxAt h i = some r ∧ (match srcOf r.sources k with
    | some s => valOf σ h s ≠ .missing
    | none => tHas E h.objs r.target k = true)
  | none => tHas E h.objs v k = true

theorem Present.fwd {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {v : XJ P} {k : PKey} (d : Present E σ h v k) : Present E σ h' v k := by
  unfold Present at d ⊢
  split at d
  · obtain ⟨r, hr, d⟩ := d
    obtain ⟨r', hr', ht, _⟩ := a.prx _ r hr
    refine ⟨r', hr', ?_⟩
    rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
    · simp only [h1] at d; simp only [h2, h3]; exact d
    · simp only [h1] at d; simp only [h2, ht, a.objs]; exact d
    · simp only [h1] at d
      rcases h3 with ⟨_, h3⟩ | ⟨h3, _⟩
      · rw [d] at h3; cases h3
      · simp only [h2]; exact h3
  · rw [a.objs]; exact d

/-- [[HasProperty]] is true only for a property that is present: a hole stays a hole (sec-stateproxyhas). -/
theorem vHas_present (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) (k : PKey) :
    Wp eq σ (vHas E v k) h (fun res _ => ∀ b h', res = .ok b h' → b = true → Present E σ h' v k) := by
  cases hi : proxyOf E v with
  | none =>
    refine Wp.run (r := .ok (tHas E h.objs v k) h) (by simp only [vHas, hi, M.pure]) (fun b h' he hb => ?_)
    cases he; simp only [Present, hi]; exact hb
  | some i =>
    obtain ⟨r, hr⟩ := hv i hi
    refine Wp.congr (m' := phas E i k) (by simp only [vHas, hi]) ?_
    cases hs : srcOf r.sources k with
    | some s =>
      refine Wp.congr (m' := M.bind (M.bind (M.peekS s) (fun v => M.pure (decide (v ≠ .missing) || tHas E h.objs r.target k)))
        (fun has => M.bind (M.pure s) (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))))) ?_ ?_
      · simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ↓reduceIte]
      · refine Wp.bind (Wp.bind (Wp.peekS (Wp.pure (Wp.bind (Wp.pure (Wp.bind (Wp.getS o.untrack o.owned (Wp.pure (fun b h' he hb => ?_)))))))))
        cases he
        simp only [Present, hi]
        refine ⟨r, hr, ?_⟩
        simp only [hs]
        intro hm
        have hm' : M.resolve h s (σ s) = .missing := hm
        rw [ite_eq_left hm'] at hb; cases hb
    | none =>
      by_cases hc : (inReaction h && (!tHas E h.objs r.target k || StateExt.tracked E h.objs r.target k)) = true
      · refine Wp.congr (m' := M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init)) (fun s =>
          M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else tHas E h.objs r.target k)))) ?_ ?_
        · simp only [phas, hr, hs, M.bind, M.pure, Prg.bind, Option.isSome_none, Bool.false_or, hc, ↓reduceIte]
        · have hc2 : tHas E h.objs r.target k = false ∨ StateExt.tracked E h.objs r.target k = true := by
            cases hh : tHas E h.objs r.target k <;> simp [hh] at hc ⊢; exact hc.2
          obtain ⟨v0, h1, e1, o1, l1, r1, c1, w1⟩ := initial_run o hr hT k hc2
          rw [← l1.objs] at c1
          obtain ⟨h2, e2, o2, l2, r2, v2, _⟩ := createProp_run o1 r1 k v0 c1 w1
          have hs2 : srcOf (r.sources ++ [(k, h1.nsrc)]) k = some h1.nsrc := by simp only [srcOf_app, hs, srcOf, ↓reduceIte]
          refine Wp.bind (Wp.bind (Wp.run e1 (Wp.run e2 (Wp.bind (Wp.getS o2.untrack o2.owned (Wp.pure (fun b h' he hb => ?_)))))))
          cases he
          simp only [Present, hi]
          refine ⟨_, r2, ?_⟩
          simp only [hs2]
          intro hm
          have hm' : M.resolve h2 h1.nsrc (σ h1.nsrc) = .missing := hm
          rw [ite_eq_left hm'] at hb; cases hb
      · refine Wp.run (r := .ok (tHas E h.objs r.target k) h) ?_ (fun b h' he hb => ?_)
        · simp only [phas, hr, hs, M.bind, M.pure, Prg.bind, Option.isSome_none, Bool.false_or, hc, Bool.false_eq_true, ↓reduceIte]
        · cases he
          simp only [Present, hi]
          exact ⟨r, hr, by simp only [hs]; exact hb⟩

/-- StateProxyGetOwnProperty gives an enumerable descriptor only for an enumerable property
  (sec-stateproxygetownproperty). -/
theorem vGop_sound (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) (k : PKey) (hk : k.isStr = true) :
    Wp eq σ (vGop E v k) h (fun res _ => ∀ d h', res = .ok (some d) h' → enumerable d = true → EnumProp E σ h v k) := by
  cases hi : proxyOf E v with
  | none =>
    refine Wp.run (r := .ok (tGop E h.objs v k) h) (by simp only [vGop, hi, M.pure]) (fun d h' he hd => ?_)
    simp only [Res.ok.injEq] at he
    simp only [EnumProp, hi]; exact ⟨hk, d, he.1, hd⟩
  | some i =>
    refine Wp.congr (m' := pgop E i k) (by simp only [vGop, hi]) ?_
    unfold pgop
    simp only [M.bind_eq, M.pure_eq]
    refine Wp.bind ((phas_reads hT o i k).mono (fun r0 T0 ⟨⟨o1, l1⟩, _⟩ => ?_))
    cases r0 with
    | err e h1 => exact fun _ _ he => by cases he
    | ok b h1 =>
      simp only [Res.mem] at o1 l1
      refine Wp.bind (Wp.run (r := .ok h1 h1) rfl ?_)
      dsimp only
      cases hr1 : prxAt h1 i with
      | none => exact Wp.pure (fun _ _ he => by cases he)
      | some r1 =>
        dsimp only
        have back : EnumKey E σ h1 r1 k → EnumProp E σ h v k := fun hh => by
          obtain ⟨r, hr⟩ := hv i hi
          simp only [EnumProp, hi]
          exact ⟨r, hr, (EnumKey.iff hT o l1 hr hr1 k).mp hh⟩
        have fin : ∀ d, (∀ d', d = some d' → enumerable d' = true → EnumKey E σ h1 r1 k) →
            Wp eq σ (if E.inv.gop (tExt E r1.target) (tGop E h1.objs r1.target k) d = true then M.pure d else M.throw .typeError) h1
              (fun res _ => ∀ d h', res = .ok (some d) h' → enumerable d = true → EnumProp E σ h v k) := by
          intro d hd
          split
          · exact Wp.pure (fun d2 h' he hh => by simp only [Res.ok.injEq] at he; exact back (hd d2 he.1 hh))
          · exact Wp.throw (fun _ _ he => by cases he)
        cases hs : srcOf r1.sources k with
        | none =>
          refine Wp.bind (Wp.pure (fin _ (fun d' e1 e2 => ?_)))
          simp only [EnumKey, hs]; exact ⟨hk, d', e1, e2⟩
        | some s =>
          refine Wp.bind (Wp.getS o1.untrack o1.owned ?_)
          dsimp only
          change Wp eq σ (match valOf σ h1 s with | .missing => _ | v => _) h1 _
          split
          · exact Wp.bind (Wp.pure (fin _ (fun d' e1 _ => by cases e1)))
          · rename_i hv1
            have nm : valOf σ h1 s ≠ .missing := fun hh => hv1 hh
            split
            · rename_i hd
              refine Wp.bind (Wp.pure (fin _ (fun d' e1 e2 => ?_)))
              cases e1
              simp only [EnumKey, hs, hd]; exact ⟨hk, nm, e2⟩
            · rename_i hd
              refine Wp.bind (Wp.pure (fin _ (fun d' e1 e2 => ?_)))
              simp only [EnumKey, hs]
              exact ⟨hk, nm, trivial⟩

/-- EnumerableOwnProperties lists only enumerable String properties (sec-stateproxyownkeys). -/
theorem vKeys_sound (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) :
    Wp eq σ (vKeys E v) h (fun res _ => ∀ ks h', res = .ok ks h' → ∀ k ∈ ks, EnumProp E σ h v k) := by
  have go : ∀ (ks : List PKey) {h : H P}, Ok E σ h → Here E h v →
      Wp eq σ (vKeys.go E v ks) h (fun res _ => ∀ out h', res = .ok out h' → ∀ k ∈ out, EnumProp E σ h v k) := by
    intro ks
    induction ks with
    | nil => intro h o hv; unfold vKeys.go; exact Wp.pure (fun _ _ he => by cases he; intro k hk; cases hk)
    | cons k ks ih =>
      intro h o hv
      unfold vKeys.go
      split
      · rename_i hks
        simp only [M.bind_eq, M.pure_eq]
        refine Wp.bind ((Wp.and (vGop_reads hT o v k) (vGop_sound hT o v hv k hks)).mono (fun r0 T0 ⟨⟨⟨⟨o1, l1⟩, _⟩, _⟩, h1⟩ => ?_))
        cases r0 with
        | err e h' => exact fun _ _ he => by cases he
        | ok d h' =>
          simp only [Res.mem] at o1 l1
          refine Wp.bind ((ih o1 (hv.fwd E l1)).mono (fun r2 T2 h2 => ?_))
          cases r2 with
          | err e h'' => exact fun _ _ he => by cases he
          | ok rest h'' =>
            have more : ∀ k' ∈ rest, EnumProp E σ h v k' := fun k' hk' => (h2 rest h'' rfl k' hk').back hT o l1 hv
            dsimp only
            split
            · refine Wp.pure (fun out _ he k' hk' => ?_)
              cases he
              rcases List.mem_cons.mp hk' with rfl | hk'
              · exact h1 _ _ rfl rfl
              · exact more k' hk'
            · refine Wp.pure (fun out _ he k' hk' => ?_)
              cases he
              rcases List.mem_cons.mp hk' with rfl | hk'
              · exact h1 _ _ rfl rfl
              · exact more k' hk'
            · exact Wp.pure (fun out _ he k' hk' => by cases he; exact more k' hk')
      · exact ih o hv
  unfold vKeys
  simp only [M.bind_eq]
  refine Wp.bind ?_
  have own : Wp eq σ (vOwnKeys E v) h (fun res _ => Ok E σ res.mem ∧ Later E σ h res.mem) := by
    cases hi : proxyOf E v with
    | some i => exact Wp.congr (m' := pownKeys E i) (by simp only [vOwnKeys, hi]) ((pownKeys_reads hT o i).mono (fun _ _ h1 => h1.1))
    | none => exact Wp.run (r := .ok (tKeys E h.objs v) h) (by simp only [vOwnKeys, hi, M.pure]) ⟨o, Later.refl E σ h⟩
  refine own.mono (fun r0 T0 ⟨o1, l1⟩ => ?_)
  cases r0 with
  | err e h' => exact fun _ _ he => by cases he
  | ok ks h' =>
    simp only [Res.mem] at o1 l1
    exact (go ks o1 (hv.fwd E l1)).mono (fun r2 T2 h2 out h'' he k hk => (h2 out h'' he k hk).back hT o l1 hv)

end SvelteReactivity.Pkg06Props08
