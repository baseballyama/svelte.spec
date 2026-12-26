/-
  Annex D.1, package 14-element-directives-06: what DeepReadState (sec-deepreadstate) reads.

  `deep_covers`: a deep read that completes has read, with Get, the [[Version]] and the source of
  every own String property of every state proxy that it can reach: the value itself, or a
  property of an object that is not an array, and then, to any depth, the values that the
  enumerable properties hold (`Nested`). The proof is that of a depth-first search: every value of
  the list `visited` is read completely (`Done`), and each value of its properties is in the list.

  `deep_ignores`: a plain array, a function, an EventTarget and a primitive value are not read.

  Clause references: sec-deepreadstate, sec-deepread, use.update.deep.
-/
import SvelteReactivity.Pkg14ElementDirectives06Reads

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P] (E : Env P) (D : DOracle)

/-- `x` is the value of the enumerable String property `k` of the object `v`, held by a source or by the
  target: not the result of a getter. -/
def PropVal (σ : Nat → SV P) (h : H P) (v : XJ P) (k : PKey) (x : XJ P) : Prop :=
  match proxyOf E v with
  | some i => ∃ r, prxAt h i = some r ∧ EnumKey E σ h r k ∧
    match srcOf r.sources k with
    | some s => valOf σ h s = .js x
    | none => ∃ w e c, tGop E h.objs r.target k = some (.data x w e c)
  | none => k.isStr = true ∧ ∃ w c, tGop E h.objs v k = some (.data x w true c)

/-- `w` is `v` or a value nested in it at any depth, through objects that DeepRead enters. -/
inductive Nested (σ : Nat → SV P) (h : H P) (v : XJ P) : XJ P → Prop
  | self : Nested σ h v v
  | prop {w : XJ P} {k : PKey} {x : XJ P} : Nested σ h v w → skips E D h w = false → PropVal E σ h w k x → Nested σ h v x

/-- The enumerable String property `k` of `v` has been read by reads of the sources `T`, and its value is
  in `vis` if DeepRead enters it. -/
structure KeyDone (σ : Nat → SV P) (h : H P) (T : List Nat) (vis : List (XJ P)) (v : XJ P) (k : PKey) : Prop where
  val : ∀ x, PropVal E σ h v k x → skips E D h x = true ∨ x ∈ vis
  read : ∀ i r, proxyOf E v = some i → prxAt h i = some r → EnumKey E σ h r k →
    (StateExt.tracked E h.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) → ∃ s, srcOf r.sources k = some s ∧ s ∈ T

/-- The object `v` has been read completely. -/
structure Done (σ : Nat → SV P) (h : H P) (T : List Nat) (vis : List (XJ P)) (v : XJ P) : Prop where
  here : Here E h v
  own : ∀ i r, proxyOf E v = some i → prxAt h i = some r → r.version ∈ T ∧ ∀ k, KeyIn E σ h T r k
  key : ∀ k, KeyDone E D σ h T vis v k

variable {E D} {σ : Nat → SV P}

theorem skips_same {h h' : H P} (he : h'.objs = h.objs) (v : XJ P) : skips E D h' v = skips E D h v := by
  unfold skips; rw [he]

theorem KeyDone.later (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} {vis vis' : List (XJ P)}
    (hTT : ∀ s ∈ T, s ∈ T') (hv : ∀ x ∈ vis, x ∈ vis') {v : XJ P} {k : PKey} (hh : Here E h v) (d : KeyDone E D σ h T vis v k) :
    KeyDone E D σ h' T' vis' v k := by
  have mv : ∀ x, (skips E D h x = true ∨ x ∈ vis) → skips E D h' x = true ∨ x ∈ vis' := fun x hx => by
    rw [skips_same a.objs]; exact hx.imp id (hv x)
  refine ⟨fun x hx => mv x (d.val x ?_), fun i r' hi hr' hk hs => ?_⟩
  · unfold PropVal at hx ⊢
    split at hx
    · rename_i i hi
      obtain ⟨r', hr', hk', hx⟩ := hx
      obtain ⟨r, hr⟩ := hh i hi
      have hk := (EnumKey.iff hT o a hr hr' k).mp hk'
      have ht := (a.same hr hr').1
      refine ⟨r, hr, hk, ?_⟩
      rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
      · simp only [h1]; simp only [h2, h3] at hx; exact hx
      · simp only [h1]; simp only [h2, ht, a.objs] at hx; exact hx
      · rcases h3 with ⟨h3, _⟩ | ⟨_, h3⟩
        · simp only [h2] at hx; rw [hx] at h3; cases h3
        · obtain ⟨s', h4, _⟩ := d.read i r hi hr hk (Or.inl h3)
          rw [h1] at h4; cases h4
    · rename_i hi; rw [a.objs] at hx; exact hx
  · obtain ⟨r, hr⟩ := hh i hi
    have hk0 := (EnumKey.iff hT o a hr hr' k).mp hk
    have ht := (a.same hr hr').1
    rcases a.src o hr hr' k with ⟨s, h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
    · obtain ⟨s', h4, h5⟩ := d.read i r hi hr hk0 (Or.inr (by rw [h1]; rfl))
      exact ⟨s', by rw [h2, ← h1]; exact h4, hTT _ h5⟩
    · rw [h2, ht, a.objs] at hs
      obtain ⟨s', h4, _⟩ := d.read i r hi hr hk0 (by rw [h1]; exact hs)
      rw [h1] at h4; cases h4
    · rcases h3 with ⟨h3, _⟩ | ⟨_, h3⟩
      · unfold EnumKey at hk; simp only [h2] at hk; exact absurd h3 hk.2.1
      · obtain ⟨s', h4, _⟩ := d.read i r hi hr hk0 (Or.inl h3)
        rw [h1] at h4; cases h4

theorem Done.later (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} {vis vis' : List (XJ P)}
    (hTT : ∀ s ∈ T, s ∈ T') (hv : ∀ x ∈ vis, x ∈ vis') {v : XJ P} (d : Done E D σ h T vis v) : Done E D σ h' T' vis' v := by
  refine ⟨d.here.fwd E a, fun i r' hi hr' => ?_, fun k => (d.key k).later hT o a hTT hv d.here⟩
  obtain ⟨r, hr⟩ := d.here i hi
  obtain ⟨h1, h2⟩ := d.own i r hi hr
  exact ⟨by rw [(a.same hr hr').2]; exact hTT _ h1, fun k => (h2 k).later hT o a hr hr' hTT⟩

variable {eq : Nat → SV P → SV P → Bool}

/-- [[Get]] of a value during a run that only reads: afterwards the property has been read. -/
theorem vGet_reads (hT : TLaws E.T) (hF : EnvReads E) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) (k : PKey) :
    Wp eq σ (vGet E v k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, PropVal E σ res.mem v k x → res = .ok x res.mem) ∧
      (∀ i r, proxyOf E v = some i → prxAt res.mem i = some r → EnumKey E σ res.mem r k →
        (StateExt.tracked E res.mem.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) → ∃ s, srcOf r.sources k = some s ∧ s ∈ T)) := by
  cases hi : proxyOf E v with
  | some i =>
    refine Wp.congr (m' := pget E i k) (by simp only [vGet, hi]) ((pget_reads hT hF o i k).mono (fun res T ⟨h1, h2⟩ => ⟨h1, fun x hx => ?_, fun j r hj hr hk hs => ?_⟩))
    · simp only [PropVal, hi] at hx
      obtain ⟨r, hr, _, hx⟩ := hx
      rcases h2 r hr with ⟨s, h3, _, h4⟩ | ⟨h3, _, h4⟩
      · simp only [h3] at hx; rw [hx] at h4; exact h4
      · simp only [h3] at hx; obtain ⟨w, e, c, hx⟩ := hx; exact h4 x w e c hx
    · cases hj
      rcases h2 r hr with ⟨s, h3, h4, _⟩ | ⟨h3, h4, _⟩
      · exact ⟨s, h3, h4⟩
      · rw [h3, h4] at hs; simp at hs
  | none =>
    have triv : ∀ (x0 : XJ P), Here E h x0 → (∀ x, PropVal E σ h v k x → x = x0) → Wp eq σ (M.pure x0) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, PropVal E σ res.mem v k x → res = .ok x res.mem) ∧
      (∀ i r, none = some i → prxAt res.mem i = some r → EnumKey E σ res.mem r k →
        (StateExt.tracked E res.mem.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) → ∃ s, srcOf r.sources k = some s ∧ s ∈ T)) :=
      fun x0 h0 hx => Wp.pure ⟨⟨⟨o, Later.refl E σ h⟩, fun x h' he => by cases he; exact h0⟩, fun x hp => by rw [hx x hp]; rfl, fun i r hj => by cases hj⟩
    have undef : (∀ x, ¬ PropVal E σ h v k x) → _ := fun hn => triv .undef (fun j hj => by cases hj) (fun x hx => absurd hx (hn x))
    have obj : vGet E v k = tGet E v k v → Wp eq σ (vGet E v k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, PropVal E σ res.mem v k x → res = .ok x res.mem) ∧
      (∀ i r, none = some i → prxAt res.mem i = some r → EnumKey E σ res.mem r k →
        (StateExt.tracked E res.mem.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) → ∃ s, srcOf r.sources k = some s ∧ s ∈ T)) := by
      intro he
      rw [he]
      have pv : ∀ x, PropVal E σ h v k x → ∃ w c, tGop E h.objs v k = some (.data x w true c) := fun x hx => by
        simp only [PropVal, hi] at hx; exact hx.2
      have call : ∀ d : Option (Desc P), (∀ x w e c, d = some (.data x w e c) → Here E h x) → (∀ x, PropVal E σ h v k x → ∃ w c, d = some (.data x w true c)) →
          Wp eq σ (match d with
            | some (.data v _ _ _) => M.pure v
            | some (.acc (some g) _ _ _) => E.fns g v []
            | _ => M.pure .undef) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧
      (∀ x, PropVal E σ res.mem v k x → res = .ok x res.mem) ∧
      (∀ i r, none = some i → prxAt res.mem i = some r → EnumKey E σ res.mem r k →
        (StateExt.tracked E res.mem.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) → ∃ s, srcOf r.sources k = some s ∧ s ∈ T)) := by
        intro d hw hd
        split
        · exact triv _ (hw _ _ _ _ rfl) (fun x hx => by obtain ⟨w, c, h1⟩ := hd x hx; cases h1; rfl)
        · refine (hF _ _ _ eq σ h o hv).mono (fun res T hq => ⟨hq, fun x hx => ?_, fun i r hj => by cases hj⟩)
          have hx' : PropVal E σ h v k x := by
            simp only [PropVal, hi] at hx ⊢; rw [hq.1.2.objs] at hx; exact hx
          obtain ⟨w, c, h1⟩ := hd x hx'; cases h1
        · rename_i n1 n2
          exact undef (fun x hx => by obtain ⟨w, c, h1⟩ := hd x hx; exact n1 _ _ _ _ h1)
      cases hd : tGop E h.objs v k with
      | some d => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (some d) (fun x w e c he => by cases he; exact o.objs _ _ _ _ _ _ hd) (fun x hx => by rw [← hd]; exact pv x hx))
      | none => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (tInh E h.objs v k) (fun x w e c he => o.inh _ _ _ _ _ _ he) (fun x hx => by obtain ⟨w, c, h1⟩ := pv x hx; rw [hd] at h1; cases h1))
    cases v with
    | ext a => exact obj (by simp only [vGet, hi])
    | ho a => exact obj (by simp only [vGet, hi])
    | _ => exact Wp.congr (m' := M.pure .undef) (by simp only [vGet, hi]; rfl) (undef (fun x hx => by simp only [PropVal, hi, tGop] at hx; obtain ⟨_, _, _, h1⟩ := hx; cases h1))

/-! ### DeepRead -/

theorem Wp.tryM {α : Type} {m : M P α} {h : H P} {Q : Res P (Option α) → List Nat → Prop}
    (w : Wp eq σ m h (fun r T => match r with | .ok a h' => Q (.ok (some a) h') T | .err _ h' => Q (.ok none h') T)) :
    Wp eq σ (Pkg14ElementDirectives06.tryM m) h Q := by
  obtain ⟨w1, w2⟩ := w
  unfold Wp Pkg14ElementDirectives06.tryM
  rw [Prg.exec_bind, w1]
  revert w2
  generalize ((m h).exec eq σ).1 = r
  intro w2
  cases r with
  | ok a h' => exact ⟨rfl, by simpa [Prg.exec, gets, Prg.Act.tracked] using w2⟩
  | err e h' => exact ⟨rfl, by simpa [Prg.exec, gets, Prg.Act.tracked] using w2⟩

theorem callAll_reads (hF : EnvReads E) (v : XJ P) : ∀ (fs : List Nat) {h : H P}, Ok E σ h → Here E h v →
    Wp eq σ (callAll E v fs) h (fun res _ => ∃ h', res = .ok () h' ∧ Ok E σ h' ∧ Later E σ h h')
  | [], h, o, _ => Wp.pure ⟨h, rfl, o, Later.refl E σ h⟩
  | f :: fs, h, o, hv => by
    unfold callAll
    refine Wp.bind (Wp.tryM ((hF f v [] eq σ h o hv).mono (fun r T ⟨⟨o1, l1⟩, _⟩ => ?_)))
    have : Wp eq σ (callAll E v fs) r.mem (fun res _ => ∃ h', res = .ok () h' ∧ Ok E σ h' ∧ Later E σ h h') :=
      (callAll_reads hF v fs o1 (hv.fwd E l1)).mono (fun _ _ ⟨h', e, o2, l2⟩ => ⟨h', e, o2, l1.trans E o1 l2⟩)
    cases r <;> exact this

theorem forIn_reads (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) :
    Wp eq σ (forIn E D v) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ ks h', res = .ok ks h' → (∀ i r, proxyOf E v = some i → prxAt h' i = some r → r.version ∈ T ∧ ∀ k, KeyIn E σ h' T r k) ∧ ∀ k, EnumProp E σ h v k → k ∈ ks) := by
  unfold forIn
  refine Wp.bind ((vKeys_reads hT o v hv).mono (fun r T ⟨h1, h2⟩ => ?_))
  cases r with
  | err e h' => exact ⟨h1, fun _ _ he => by cases he⟩
  | ok ks h' =>
    refine Wp.pure ⟨h1, fun ks2 h2' he => ?_⟩
    cases he
    obtain ⟨h3, h4⟩ := h2 ks h' rfl
    exact ⟨fun i r hi hr => by rw [List.append_nil]; exact h3 i r hi hr, fun k hk => List.mem_append_left _ (h4 k hk)⟩

/-- What a completed DeepRead guarantees: `vis'` extends `vis`, the value is in it if it is an object
  that DeepRead enters, and what was added has been read completely. -/
def DeepPost (E : Env P) (D : DOracle) (σ : Nat → SV P) (h : H P) (v : XJ P) (vis : List (XJ P)) (res : Res P (List (XJ P))) (T : List Nat) : Prop :=
  (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ vis' h', res = .ok vis' h' →
    (∀ x ∈ vis, x ∈ vis') ∧ (skips E D h v = true ∨ v ∈ vis') ∧ ∀ w ∈ vis', w ∈ vis ∨ Done E D σ h' T vis' w

/-- Step 4 of sec-deepread. -/
theorem readKeys_reads (hT : TLaws E.T) (hF : EnvReads E) {rec : XJ P → List (XJ P) → M P (List (XJ P))}
    (hrec : ∀ (x : XJ P) (vis : List (XJ P)) (h : H P), Ok E σ h → Here E h x → Wp eq σ (rec x vis) h (DeepPost E D σ h x vis)) (v : XJ P) :
    ∀ (ks : List PKey) (vis : List (XJ P)) {h : H P}, Ok E σ h → Here E h v →
      Wp eq σ (readKeys E rec v ks vis) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ vis' h', res = .ok vis' h' →
        (∀ x ∈ vis, x ∈ vis') ∧ (∀ w ∈ vis', w ∈ vis ∨ Done E D σ h' T vis' w) ∧ ∀ k ∈ ks, KeyDone E D σ h' T vis' v k)
  | [], vis, h, o, _ => Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun vis' h' he => by
      cases he; exact ⟨fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hk => by cases hk⟩⟩
  | k :: ks, vis, h, o, hv => by
    unfold readKeys
    refine Wp.bind (Wp.tryM ((vGet_reads hT hF o v hv k).mono (fun r T ⟨⟨⟨o1, l1⟩, hx⟩, h1, h2⟩ => ?_)))
    -- what happens after the recursive read, which gives `vis1`
    have rest : ∀ (h2' : H P) (vis1 : List (XJ P)) (T1 : List Nat), Ok E σ h2' → Later E σ r.mem h2' → (∀ x ∈ vis, x ∈ vis1) →
        (∀ w ∈ vis1, w ∈ vis ∨ Done E D σ h2' T1 vis1 w) → (∀ x, PropVal E σ r.mem v k x → skips E D r.mem x = true ∨ x ∈ vis1) →
        Wp eq σ (readKeys E rec v ks vis1) h2' (fun res T' => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ vis' h', res = .ok vis' h' →
          (∀ x ∈ vis, x ∈ vis') ∧ (∀ w ∈ vis', w ∈ vis ∨ Done E D σ h' (T ++ (T1 ++ T')) vis' w) ∧ ∀ k' ∈ k :: ks, KeyDone E D σ h' (T ++ (T1 ++ T')) vis' v k') := by
      intro h2' vis1 T1 o2 l2 hs hd hk
      have l12 := l1.trans E o1 l2
      refine (readKeys_reads hT hF hrec v ks vis1 o2 (hv.fwd E l12)).mono (fun res T' ⟨⟨o3, l3⟩, h3⟩ => ⟨⟨o3, l12.trans E o2 l3⟩, fun vis' h' he => ?_⟩)
      obtain ⟨a1, a2, a3⟩ := h3 vis' h' he
      subst he
      simp only [Res.mem] at o3 l3
      refine ⟨fun x hx => a1 x (hs x hx), fun w hw => ?_, fun k' hk' => ?_⟩
      · rcases a2 w hw with hw | hw
        · rcases hd w hw with hw | hw
          · exact Or.inl hw
          · exact Or.inr (hw.later hT o2 l3 (fun s hs => by simp [hs]) a1)
        · exact Or.inr (hw.later hT o3 (Later.refl E σ h') (fun s hs => by simp [hs]) (fun _ hx => hx))
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · have : KeyDone E D σ r.mem T vis1 v k' := ⟨hk, h2⟩
          exact this.later hT o1 (l2.trans E o2 l3) (fun s hs => by simp [hs]) a1 (hv.fwd E l1)
        · exact (a3 k' hk').later hT o3 (Later.refl E σ h') (fun s hs => by simp [hs]) (fun _ hx => hx) (hv.fwd E (l12.trans E o2 l3))
    cases r with
    | err e h' =>
      refine Wp.bind (Wp.pure ((rest h' vis [] o1 (Later.refl E σ _) (fun _ hx => hx) (fun _ hx => Or.inl hx) (fun x hp => ?_)).mono (fun res T' hq => by simpa using hq)))
      cases h1 x hp
    | ok x h' =>
      refine Wp.bind ((hrec x vis h' o1 (hx x h' rfl)).mono (fun r2 T2 ⟨⟨o2, l2⟩, hd⟩ => ?_))
      cases r2 with
      | err e h'' => exact ⟨⟨o2, l1.trans E o1 l2⟩, fun _ _ he => by cases he⟩
      | ok vis1 h'' =>
        obtain ⟨b1, b2, b3⟩ := hd vis1 h'' rfl
        exact rest h'' vis1 T2 o2 l2 b1 b3 (fun y hy => by have := h1 y hy; cases this; exact b2)

theorem PropVal.enum {h : H P} {v : XJ P} {k : PKey} {x : XJ P} (hx : PropVal E σ h v k x) : EnumProp E σ h v k := by
  unfold PropVal at hx; unfold EnumProp
  split at hx
  · rename_i i hi; simp only [hi]; obtain ⟨r, h1, h2, _⟩ := hx; exact ⟨r, h1, h2⟩
  · rename_i hi; simp only [hi]; obtain ⟨h1, w, c, h2⟩ := hx; exact ⟨h1, _, h2, rfl⟩

theorem EnumProp.back (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {v : XJ P} {k : PKey} (hv : Here E h v)
    (hk : EnumProp E σ h' v k) : EnumProp E σ h v k := by
  unfold EnumProp at hk ⊢
  split at hk
  · rename_i i hi
    obtain ⟨r', h1, h2⟩ := hk
    obtain ⟨r, h3⟩ := hv i hi
    exact ⟨r, h3, (EnumKey.iff hT o a h3 h1 k).mp h2⟩
  · rw [a.objs] at hk; exact hk

/-- **DeepRead (sec-deepread) reads completely everything that it adds to `visited`.** -/
theorem deepRead_reads (hT : TLaws E.T) (hF : EnvReads E) : ∀ (n : Nat) (v : XJ P) (vis : List (XJ P)) (h : H P), Ok E σ h → Here E h v →
    Wp eq σ (deepRead E D n v vis) h (DeepPost E D σ h v vis) := by
  intro n
  have stop : ∀ (v : XJ P) (vis : List (XJ P)) (h : H P), Ok E σ h → (skips E D h v || decide (v ∈ vis)) = true →
      Wp eq σ (M.pure vis) h (DeepPost E D σ h v vis) := fun v vis h o hc =>
    Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun vis' h' he => by
      cases he; exact ⟨fun _ hx => hx, by simpa using hc, fun _ hw => Or.inl hw⟩⟩
  induction n with
  | zero =>
    intro v vis h o hv
    by_cases hc : (skips E D h v || decide (v ∈ vis)) = true
    · exact Wp.congr (by simp only [deepRead, hc, ↓reduceIte]) (stop v vis h o hc)
    · exact Wp.congr (m' := M.throw .rangeError) (by simp only [deepRead, hc, Bool.false_eq_true, ↓reduceIte])
        (Wp.throw ⟨⟨o, Later.refl E σ h⟩, fun _ _ he => by cases he⟩)
  | succ n ih =>
    intro v vis h o hv
    by_cases hc : (skips E D h v || decide (v ∈ vis)) = true
    · exact Wp.congr (by simp only [deepRead, hc, ↓reduceIte]) (stop v vis h o hc)
    refine Wp.congr (by simp only [deepRead, hc, Bool.false_eq_true, ↓reduceIte]; rfl) (Wp.bind ((callAll_reads hF v (timeFns D v) o hv).mono ?_))
    rintro _ T1 ⟨h1, rfl, o1, l1⟩
    have v1 := hv.fwd E l1
    refine Wp.bind ((forIn_reads (D := D) hT o1 v v1).mono (fun r2 T2 ⟨⟨o2, l2⟩, k2⟩ => ?_))
    have l12 := l1.trans E o1 l2
    cases r2 with
    | err e h' => exact ⟨⟨o2, l12⟩, fun _ _ he => by cases he⟩
    | ok ks h2 =>
      obtain ⟨k3, k4⟩ := k2 ks h2 rfl
      simp only [Res.mem] at o2 l2 l12
      refine Wp.bind ((readKeys_reads (D := D) hT hF ih v ks (vis ++ [v]) o2 (hv.fwd E l12)).mono (fun r3 T3 ⟨⟨o3, l3⟩, k5⟩ => ?_))
      have l123 := l12.trans E o2 l3
      cases r3 with
      | err e h' => exact ⟨⟨o3, l123⟩, fun _ _ he => by cases he⟩
      | ok vis' h3 =>
        obtain ⟨b1, b2, b3⟩ := k5 vis' h3 rfl
        simp only [Res.mem] at o3 l3 l123
        have v3 := hv.fwd E l123
        refine Wp.bind ((callAll_reads hF v (protoFns D v) o3 v3).mono ?_)
        rintro _ T4 ⟨h4, rfl, o4, l4⟩
        refine Wp.pure ⟨⟨o4, l123.trans E o3 l4⟩, fun vis2 h5 he => ?_⟩
        cases he
        refine ⟨fun x hx => b1 x (List.mem_append_left _ hx), Or.inr (b1 v (List.mem_append_right _ List.mem_cons_self)), fun w hw => ?_⟩
        rcases b2 w hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact Or.inl hw
          · rw [List.mem_singleton] at hw; subst hw
            refine Or.inr (Done.later hT o3 l4 (T := T2 ++ T3) (vis := vis') (fun s hs => ?_) (fun _ hx => hx) ⟨v3, fun i r hi hr => ?_, fun k => ?_⟩)
            · simp only [List.mem_append] at hs ⊢; rcases hs with hs | hs <;> simp [hs]
            · obtain ⟨r2, h2r⟩ := (hv.fwd E l12) i hi
              obtain ⟨c1, c2⟩ := k3 i r2 hi h2r
              exact ⟨by rw [(l3.same h2r hr).2]; exact List.mem_append_left _ c1,
                fun k => (c2 k).later hT o2 l3 h2r hr (fun s hs => List.mem_append_left _ hs)⟩
            · by_cases hk : EnumProp E σ h1 w k
              · exact (b3 k (k4 k hk)).later hT o3 (Later.refl E σ h3) (fun s hs => List.mem_append_right _ hs) (fun _ hx => hx) v3
              · have hn : ¬ EnumProp E σ h3 w k := fun hp => hk (hp.back hT o1 (l2.trans E o2 l3) v1)
                refine ⟨fun x hx => absurd hx.enum hn, fun i r hi hr hk' _ => absurd ?_ hn⟩
                unfold EnumProp; simp only [hi]; exact ⟨r, hr, hk'⟩
        · refine Or.inr (hw.later hT o3 l4 (fun s hs => ?_) (fun _ hx => hx))
          simp [hs]

/-! ### DeepReadState -/

/-- `x` and everything nested in it has been read. -/
def Full (E : Env P) (D : DOracle) (σ : Nat → SV P) (h : H P) (T : List Nat) (x : XJ P) : Prop :=
  ∃ vis, (skips E D h x = true ∨ x ∈ vis) ∧ ∀ w ∈ vis, Done E D σ h T vis w

theorem Full.later (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T') {x : XJ P}
    (f : Full E D σ h T x) : Full E D σ h' T' x := by
  obtain ⟨vis, h1, h2⟩ := f
  exact ⟨vis, by rw [skips_same a.objs]; exact h1, fun w hw => (h2 w hw).later hT o a hTT (fun _ hx => hx)⟩

theorem Full.nested {h : H P} {T : List Nat} {x : XJ P} (f : Full E D σ h T x) {w : XJ P} (hw : Nested E D σ h x w) (hs : skips E D h w = false) :
    ∃ vis, Done E D σ h T vis w := by
  obtain ⟨vis, h1, h2⟩ := f
  have : skips E D h w = true ∨ w ∈ vis := by
    clear hs
    induction hw with
    | self => exact h1
    | prop _ hs hp ih =>
      rcases ih with ih | ih
      · rw [hs] at ih; cases ih
      · exact ((h2 _ ih).key _).val _ hp
  rcases this with h3 | h3
  · rw [hs] at h3; cases h3
  · exact ⟨vis, h2 w h3⟩

/-- The state proxies whose properties step 2 or step 3 of sec-deepreadstate reads: `w` is the value `v`, a
  state proxy, or nested in it; or `v` is another object, not an array, `x` is a state proxy that
  one of its enumerable String properties holds, and `w` is `x` or nested in it. -/
def Reaches (E : Env P) (D : DOracle) (σ : Nat → SV P) (h : H P) (v w : XJ P) : Prop :=
  if isStateProxy E v then Nested E D σ h v w
  else kindOf E h.objs v ≠ some .array ∧ ∃ k x, PropVal E σ h v k x ∧ isStateProxy E x = true ∧ Nested E D σ h x w

theorem proxyOf_none {v : XJ P} (hv : isStateProxy E v = false) : proxyOf E v = none := by
  cases v with
  | ext a => simp only [isStateProxy, proxyOf] at hv ⊢; split <;> simp_all
  | prx i => simp [isStateProxy] at hv
  | _ => rfl

theorem readTop_reads (hT : TLaws E.T) (hF : EnvReads E) (n : Nat) {v : XJ P} (hv : isStateProxy E v = false) :
    ∀ (ks : List PKey) (all : List (XJ P)) {h : H P}, Ok E σ h →
      Wp eq σ (readTop E D n v ks all) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ all' h', res = .ok all' h' →
        ∀ k ∈ ks, ∀ x, PropVal E σ h v k x → isStateProxy E x = true → Full E D σ h' T x)
  | [], all, h, o => Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun _ _ _ k hk => by cases hk⟩
  | k :: ks, all, h, o => by
    have pn := proxyOf_none hv
    have hh : ∀ h' : H P, Here E h' v := fun h' i hi => by rw [pn] at hi; cases hi
    have pv : ∀ {h' : H P}, h'.objs = h.objs → ∀ k x, PropVal E σ h' v k x ↔ PropVal E σ h v k x := fun he k x => by
      simp only [PropVal, pn, he]
    unfold readTop
    refine Wp.bind ((vGet_reads hT hF o v (hh h) k).mono (fun r1 T1 ⟨⟨⟨o1, l1⟩, x1⟩, g1, _⟩ => ?_))
    cases r1 with
    | err e h1 => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
    | ok x h1 =>
      simp only [Res.mem] at o1 l1 g1
      have hx := x1 x h1 rfl
      have one : Wp eq σ (if isStateProxy E x then deepRead E D n x [] else M.pure []) h1 (fun res T => (Ok E σ res.mem ∧ Later E σ h1 res.mem) ∧
          ∀ vis h', res = .ok vis h' → isStateProxy E x = true → Full E D σ h' T x) := by
        split
        · refine (deepRead_reads (D := D) hT hF n x [] h1 o1 hx).mono (fun res T ⟨h2, h3⟩ => ⟨h2, fun vis h' he _ => ?_⟩)
          obtain ⟨_, a2, a3⟩ := h3 vis h' he
          subst he
          refine ⟨vis, by rw [skips_same (h' := h') (h := h1) h2.2.objs]; exact a2, fun w hw => ?_⟩
          rcases a3 w hw with h4 | h4
          · cases h4
          · exact h4
        · rename_i hn
          exact Wp.pure ⟨⟨o1, Later.refl E σ h1⟩, fun _ _ _ h4 => absurd h4 hn⟩
      refine Wp.bind (one.mono (fun r2 T2 ⟨⟨o2, l2⟩, f2⟩ => ?_))
      have l12 := l1.trans E o1 l2
      cases r2 with
      | err e h2 => exact ⟨⟨o2, l12⟩, fun _ _ he => by cases he⟩
      | ok vis h2 =>
        simp only [Res.mem] at o2 l2 l12
        refine (readTop_reads hT hF n hv ks _ o2).mono (fun r3 T3 ⟨⟨o3, l3⟩, f3⟩ => ⟨⟨o3, l12.trans E o2 l3⟩, fun all' h3 he k' hk' y hy hp => ?_⟩)
        have f3' := f3 all' h3 he
        subst he
        simp only [Res.mem] at o3 l3
        rcases List.mem_cons.mp hk' with rfl | hk'
        · have := g1 y ((pv l1.objs k' y).mpr hy)
          cases this
          exact (f2 vis h2 rfl hp).later hT o2 l3 (fun s hs => by simp [hs])
        · exact (f3' k' hk' y ((pv l12.objs k' y).mpr hy) hp).later hT o3 (Later.refl E σ h3) (fun s hs => by simp [hs])

/-- **DeepReadState reads every property of every state proxy that it reaches (use.update.deep,
  sec-deepreadstate).** If the deep read of `v` completes, in the memory `h'`, having read the
  sources `T` with Get, then for each state proxy `i` that it reaches (`Reaches`: `v` itself or a
  property of `v`, and what is nested in it), `T` has the [[Version]] of the proxy and the source of every
  own String property of it, enumerable or not (such as the `length` of an array), which exists
  afterwards for each writable data property (`KeyIn`). -/
theorem deep_covers (hT : TLaws E.T) (hF : EnvReads E) (n : Nat) (v : XJ P) {h : H P} (o : Ok E σ h) (hv : Here E h v) :
    Wp eq σ (deepReadState E D n v) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ all h', res = .ok all h' →
      skips E D h' v = false → ∀ w, Reaches E D σ h' v w → skips E D h' w = false → ∀ i, proxyOf E w = some i →
        ∃ r, prxAt h' i = some r ∧ r.version ∈ T ∧ ∀ k, KeyIn E σ h' T r k) := by
  have fin : ∀ {h' : H P} {T : List Nat} {w : XJ P} {vis : List (XJ P)}, Done E D σ h' T vis w → ∀ i, proxyOf E w = some i →
        ∃ r, prxAt h' i = some r ∧ r.version ∈ T ∧ ∀ k, KeyIn E σ h' T r k := by
    intro h' T w vis d i hi
    obtain ⟨r, hr⟩ := d.here i hi
    exact ⟨r, hr, d.own i r hi hr⟩
  by_cases h1 : skips E D h v = true
  · refine Wp.congr (m' := M.pure []) (by simp only [deepReadState, h1, ↓reduceIte]) (Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun _ h' he h2 => ?_⟩)
    cases he; rw [h1] at h2; cases h2
  by_cases h2 : isStateProxy E v = true
  · refine Wp.congr (m' := deepRead E D n v []) (by simp only [deepReadState, h1, h2, Bool.false_eq_true, ↓reduceIte]) ((deepRead_reads (D := D) hT hF n v [] h o hv).mono (fun res T ⟨a1, a2⟩ => ⟨a1, fun vis h' he _ w hw hs => ?_⟩))
    obtain ⟨_, b2, b3⟩ := a2 vis h' he
    subst he
    unfold Reaches at hw
    rw [ite_eq_left h2] at hw
    have f : Full E D σ h' T v := ⟨vis, by rw [skips_same (h' := h') (h := h) a1.2.objs]; exact b2, fun w hw => by
      rcases b3 w hw with h4 | h4
      · cases h4
      · exact h4⟩
    obtain ⟨_, d⟩ := f.nested hw hs
    exact fin d
  have h2' : isStateProxy E v = false := by cases hh : isStateProxy E v <;> simp [hh] at h2 ⊢
  by_cases h3 : kindOf E h.objs v = some .array
  · refine Wp.congr (m' := M.pure []) (by simp only [deepReadState, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]) (Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun _ h' he _ w hw => ?_⟩)
    cases he; unfold Reaches at hw; rw [ite_eq_right h2] at hw; exact absurd h3 hw.1
  · refine Wp.congr (by simp only [deepReadState, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl) (Wp.bind ((forIn_reads (D := D) hT o v hv).mono (fun r1 T1 ⟨⟨o1, l1⟩, k1⟩ => ?_)))
    cases r1 with
    | err e h' => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
    | ok ks h1' =>
      simp only [Res.mem] at o1 l1
      refine (readTop_reads (D := D) hT hF n h2' ks [] o1).mono (fun r2 T2 ⟨⟨o2, l2⟩, f2⟩ => ⟨⟨o2, l1.trans E o1 l2⟩, fun all h' he _ w hw hs => ?_⟩)
      have f2' := f2 all h' he
      subst he
      simp only [Res.mem] at o2 l2
      unfold Reaches at hw
      rw [ite_eq_right h2] at hw
      obtain ⟨_, k, x, hp, hx, hn⟩ := hw
      have hp1 : PropVal E σ h1' v k x := by
        simp only [PropVal, proxyOf_none h2'] at hp ⊢; rw [l2.objs] at hp; exact hp
      have hk : k ∈ ks := (k1 ks h1' rfl).2 k ((hp1.enum).back hT o l1 hv)
      obtain ⟨_, d⟩ := (f2' k hk x hp1 hx).nested hn hs
      intro i hi
      obtain ⟨r, c1, c2, c3⟩ := fin d i hi
      exact ⟨r, c1, List.mem_append_right _ c2, fun k hk hs => by obtain ⟨s, c4, c5⟩ := c3 k hk hs; exact ⟨s, c4, List.mem_append_right _ c5⟩⟩

/-- **A plain array, a function, an EventTarget and a primitive value are not read** (steps 1 and 3 of
  sec-deepreadstate): the deep read performs no operation. -/
theorem deep_ignores (n : Nat) (v : XJ P) (h : H P)
    (hv : skips E D h v = true ∨ (isStateProxy E v = false ∧ kindOf E h.objs v = some .array)) :
    deepReadState E D n v h = .ret (.ok [] h) := by
  unfold deepReadState
  rcases hv with hv | ⟨h1, h2⟩
  · simp only [hv, ↓reduceIte, M.pure]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, M.pure, ite_self]

end SvelteReactivity.Pkg14ElementDirectives06
