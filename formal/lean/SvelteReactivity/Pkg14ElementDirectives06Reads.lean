/-
  Annex D.1, package 14-element-directives-06: what reads of state proxies do to the memory
  (sec-stateproxyget, sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxyownkeys), for
  the proof of DeepRead (`Pkg14ElementDirectives06Deep.lean`).

  `Later σ h h'` is the relation between the memory before and after such reads: the proxies keep
  their target and [[Version]], and every property source that a read creates is `~missing~` for a key
  that the target does not have, or holds the value of a property that IsTrackedOwnProperty accepts.
  So the enumerable properties of a proxy and their values are those from before.

  Clause references: sec-state-proxy-records, sec-createpropertysource, sec-istrackedownproperty.
-/
import SvelteReactivity.Pkg14ElementDirectives06Heap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-! ### Runs that perform no Set -/

/-- The sources read with Get (sec-get), in order. -/
abbrev gets {S : Type} (l : List (Prg.Act S)) : List Nat := Prg.Act.tracked l

theorem gets_app {S : Type} : ∀ (a b : List (Prg.Act S)), gets (a ++ b) = gets a ++ gets b
  | [], _ => rfl
  | .get s :: a, b => by simp [gets, Prg.Act.tracked, ← gets_app a b]
  | .peek s :: a, b => by simp [gets, Prg.Act.tracked, ← gets_app a b]
  | .set s v :: a, b => by simp [gets, Prg.Act.tracked, ← gets_app a b]

/-- The run of `m` from the memory `h` on the values `σ` changes no source, and `Q` holds of its result
  and of the sources that it reads with Get. -/
def Wp (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) {α : Type} (m : M P α) (h : H P)
    (Q : Res P α → List Nat → Prop) : Prop :=
  ((m h).exec eq σ).2.2 = σ ∧ Q ((m h).exec eq σ).1 (gets ((m h).exec eq σ).2.1)

section wp
variable {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {α β : Type}

theorem Wp.mono {m : M P α} {h : H P} {Q Q' : Res P α → List Nat → Prop} (w : Wp eq σ m h Q) (hq : ∀ r T, Q r T → Q' r T) :
    Wp eq σ m h Q' := ⟨w.1, hq _ _ w.2⟩

theorem Wp.pure {a : α} {h : H P} {Q : Res P α → List Nat → Prop} (hq : Q (.ok a h) []) : Wp eq σ (M.pure a) h Q := ⟨rfl, hq⟩
theorem Wp.throw {e : Err} {h : H P} {Q : Res P α → List Nat → Prop} (hq : Q (.err e h) []) : Wp eq σ (M.throw e) h Q := ⟨rfl, hq⟩

theorem Wp.bind {m : M P α} {f : α → M P β} {h : H P} {Q : Res P β → List Nat → Prop}
    (w : Wp eq σ m h (fun r T => match r with
      | .ok a h' => Wp eq σ (f a) h' (fun r' T' => Q r' (T ++ T'))
      | .err e h' => Q (.err e h') T)) : Wp eq σ (M.bind m f) h Q := by
  obtain ⟨w1, w2⟩ := w
  unfold Wp M.bind
  rw [Prg.exec_bind, w1]
  revert w2
  generalize ((m h).exec eq σ).1 = r
  intro w2
  cases r with
  | ok a h' => exact ⟨w2.1, by rw [gets_app]; exact w2.2⟩
  | err e h' => exact ⟨rfl, by simpa [Prg.exec, gets, Prg.Act.tracked] using w2⟩

theorem Wp.peekS {s : Nat} {h : H P} {Q : Res P (SV P) → List Nat → Prop} (hq : Q (.ok (M.resolve h s (σ s)) h) []) :
    Wp eq σ (M.peekS s) h Q := ⟨rfl, hq⟩

theorem Wp.getS {s : Nat} {h : H P} {Q : Res P (SV P) → List Nat → Prop} (hu : h.untrack = false) (ho : h.owned = [])
    (hq : Q (.ok (M.resolve h s (σ s)) h) [s]) : Wp eq σ (M.getS s) h Q := by
  unfold Wp M.getS
  simp only [hu, ho, Bool.false_eq_true, List.not_mem_nil, or_self, ↓reduceIte]
  exact ⟨rfl, hq⟩
end wp

/-! ### The memory during a run that only reads -/

/-- The value of source `s` (sec-get). -/
def valOf (σ : Nat → SV P) (h : H P) (s : Nat) : SV P := M.resolve h s (σ s)

variable (E : Env P)

/-- If `x` is a state proxy, or forwards to one, its record is in the memory. -/
def Here (h : H P) (x : XJ P) : Prop := ∀ i, proxyOf E x = some i → ∃ r, prxAt h i = some r

/-- A memory in which an effect that has created no state reads: Untracking is false, no source is
  owned, no proxy was created by this run, and the sources are numbered below the next source, which the
  machine has not written; every state proxy that a source or an object holds has its record. -/
structure Ok (σ : Nat → SV P) (h : H P) : Prop where
  rx : inReaction h = true
  untrack : h.untrack = false
  owned : h.owned = []
  born : ∀ i r, prxAt h i = some r → ownAs h r.born = false
  fresh : ∀ s, h.nsrc ≤ s → σ s = .unset
  inits : ∀ q ∈ h.inits, q.1 < h.nsrc
  srcs : ∀ i r, prxAt h i = some r → r.version < h.nsrc ∧ ∀ q ∈ r.sources, q.2 < h.nsrc
  vals : ∀ s x, s < h.nsrc → valOf σ h s = .js x → Here E h x
  objs : ∀ t k x w e c, tGop E h.objs t k = some (.data x w e c) → Here E h x
  inh : ∀ t k x w e c, tInh E h.objs t k = some (.data x w e c) → Here E h x

/-- The memory `h'` that reads reach from `h`: see the header. -/
structure Later (σ : Nat → SV P) (h h' : H P) : Prop where
  objs : h'.objs = h.objs
  nsrc : h.nsrc ≤ h'.nsrc
  vals : ∀ s, s < h.nsrc → valOf σ h' s = valOf σ h s
  prx : ∀ i r, prxAt h i = some r → ∃ r', prxAt h' i = some r' ∧ r'.target = r.target ∧ r'.version = r.version ∧
    ∃ l, r'.sources = r.sources ++ l ∧ ∀ q ∈ l,
      (valOf σ h' q.2 = .missing ∧ tHas E h.objs r.target q.1 = false) ∨
      (valOf σ h' q.2 ≠ .missing ∧ StateExt.tracked E h.objs r.target q.1 = true)

theorem Later.refl (σ : Nat → SV P) (h : H P) : Later E σ h h :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ r hr => ⟨r, hr, rfl, rfl, [], by simp, by simp⟩⟩

theorem Later.trans {σ : Nat → SV P} {h1 h2 h3 : H P} (o2 : Ok E σ h2) (a : Later E σ h1 h2) (b : Later E σ h2 h3) : Later E σ h1 h3 := by
  refine ⟨b.objs.trans a.objs, Nat.le_trans a.nsrc b.nsrc, fun s hs => (b.vals s (Nat.lt_of_lt_of_le hs a.nsrc)).trans (a.vals s hs), ?_⟩
  intro i r hr
  obtain ⟨r2, p1, p2, p3, l, p4, p5⟩ := a.prx i r hr
  obtain ⟨r3, q1, q2, q3, l', q4, q5⟩ := b.prx i r2 p1
  refine ⟨r3, q1, q2.trans p2, q3.trans p3, l ++ l', by rw [q4, p4, List.append_assoc], fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · rw [b.vals q.2 ((o2.srcs i r2 p1).2 q (by rw [p4]; exact List.mem_append_right _ hq))]
    exact p5 q hq
  · have := q5 q hq
    rw [p2, a.objs] at this; exact this

theorem Here.fwd {σ : Nat → SV P} {h h' : H P} (a : Later E σ h h') {x : XJ P} (hx : Here E h x) : Here E h' x := fun i hi => by
  obtain ⟨r, hr⟩ := hx i hi
  obtain ⟨r', h1, _⟩ := a.prx i r hr
  exact ⟨r', h1⟩

/-- The functions of the page that a deep read can call (getters, `getTime`) only read
  (sec-stateproxyget step 6, sec-deepread steps 3 and 5): they perform no Set, whether they complete
  or throw, the memory that they leave is a later one, and they return no state proxy that does not
  exist. A hypothesis about the program. -/
def EnvReads : Prop := ∀ f v args (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P), Ok E σ h → Here E h v →
  Wp eq σ (E.fns f v args) h (fun res _ => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x)

section steps
variable {E} {σ : Nat → SV P}

theorem prxAt_lset {h : H P} {i j : Nat} {a r : PR P} (hr : prxAt h i = some r) :
    (lset h.prx i a)[j]? = if j = i then some a else h.prx[j]? := by
  have hr' : h.prx[i]? = some r := hr
  by_cases hj : j = i
  · subst hj; rw [ite_eq_left rfl]; exact lset_self _ _ _ _ hr'
  · rw [ite_eq_right hj]
    clear hr hr'
    generalize h.prx = l
    induction l generalizing i j with
    | nil => rfl
    | cons b l ih =>
      cases i with
      | zero => cases j with
        | zero => exact absurd rfl hj
        | succ j => rfl
      | succ i => cases j with
        | zero => rfl
        | succ j => simpa [lset] using ih (fun e => hj (by rw [e]))

theorem valOf_append {h : H P} {l : List (Nat × SV P)} {s : Nat} (hl : ∀ q ∈ l, h.nsrc ≤ q.1)
    (hs : s < h.nsrc) {h' : H P} (hi : h'.inits = h.inits ++ l) : valOf σ h' s = valOf σ h s := by
  unfold valOf M.resolve
  have key : M.initOf h'.inits s = M.initOf h.inits s := by
    rw [hi]
    clear hi
    induction h.inits with
    | nil =>
      simp only [List.nil_append]
      induction l with
      | nil => rfl
      | cons q l ih =>
        obtain ⟨a, b⟩ := q
        have : a ≠ s := by have := hl (a, b) (by simp); simp at this; omega
        simp only [M.initOf, this, ↓reduceIte]
        exact ih (fun q hq => hl q (by simp [hq]))
    | cons q m ih => obtain ⟨a, b⟩ := q; simp only [List.cons_append, M.initOf]; rw [ih]
  cases σ s <;> first | rfl | exact key

/-- CreatePropertySource (sec-createpropertysource) of a key that a read finds absent, or present as a
  tracked property. -/
theorem createProp_run {h : H P} (o : Ok E σ h) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (k : PKey) (v : SV P)
    (hv : (v = .missing ∧ tHas E h.objs r.target k = false) ∨ (v ≠ .missing ∧ StateExt.tracked E h.objs r.target k = true))
    (hw : ∀ x, v = .js x → Here E h x) :
    ∃ h', createProp i k v h = .ret (.ok h.nsrc h') ∧ Ok E σ h' ∧ Later E σ h h' ∧
      prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] } ∧ valOf σ h' h.nsrc = v ∧ h'.nsrc = h.nsrc + 1 := by
  have hb := o.born i r hr
  have hr' : h.prx[i]? = some r := hr
  have hval : valOf σ { h with nsrc := h.nsrc + 1, inits := h.inits ++ [(h.nsrc, v)], prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } } h.nsrc = v := by
    simp only [valOf, M.resolve, o.fresh h.nsrc (Nat.le_refl _)]
    exact initOf_append_fresh _ _ _ (fun q hq => Nat.ne_of_lt (o.inits q hq))
  have here : ∀ x, Here E h x → Here E { h with nsrc := h.nsrc + 1, inits := h.inits ++ [(h.nsrc, v)], prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } } x := by
    intro x hx j hj
    obtain ⟨r2, h2⟩ := hx j hj
    unfold prxAt; dsimp only; rw [prxAt_lset hr]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨r2, h2⟩
  refine ⟨{ h with nsrc := h.nsrc + 1, inits := h.inits ++ [(h.nsrc, v)], prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } }, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [createProp, hr, hb, M.bind, M.newSrc, addSource, prxAt, hr', M.pure, Prg.bind]
  · refine ⟨o.rx, o.untrack, o.owned, ?_, fun s hs => o.fresh s (Nat.le_of_succ_le hs), ?_, ?_, ?_, fun t k2 x w e c hd => here x (o.objs t k2 x w e c hd), fun t k2 x w e c hd => here x (o.inh t k2 x w e c hd)⟩
    · intro j r2 h2
      unfold prxAt at h2; dsimp only at h2; rw [prxAt_lset hr] at h2
      split at h2
      · cases h2; exact hb
      · exact o.born j r2 h2
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact Nat.lt_succ_of_lt (o.inits q hq)
      · simp at hq; subst hq; exact Nat.lt_succ_self _
    · intro j r2 h2
      unfold prxAt at h2; dsimp only at h2; rw [prxAt_lset hr] at h2
      split at h2
      · cases h2
        refine ⟨Nat.lt_succ_of_lt (o.srcs i r hr).1, fun q hq => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · exact Nat.lt_succ_of_lt ((o.srcs i r hr).2 q hq)
        · simp at hq; subst hq; exact Nat.lt_succ_self _
      · exact ⟨Nat.lt_succ_of_lt (o.srcs j r2 h2).1, fun q hq => Nat.lt_succ_of_lt ((o.srcs j r2 h2).2 q hq)⟩
    · intro s x hs hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [valOf_append (l := [(h.nsrc, v)]) (by simp) hs rfl] at hx
        exact here x (o.vals s x hs hx)
      · subst hs; rw [hval] at hx; exact here x (hw x hx)
  · refine ⟨rfl, Nat.le_succ _, fun s hs => valOf_append (l := [(h.nsrc, v)]) (by simp) hs rfl, ?_⟩
    intro j r2 h2
    by_cases hj : j = i
    · subst hj; rw [hr] at h2; cases h2
      refine ⟨{ r with sources := r.sources ++ [(k, h.nsrc)] }, by unfold prxAt; dsimp only; rw [prxAt_lset hr, ite_eq_left rfl], rfl, rfl, [(k, h.nsrc)], rfl, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq; subst hq
      rw [hval]; exact hv
    · exact ⟨r2, by unfold prxAt; dsimp only; rw [prxAt_lset hr, ite_eq_right hj]; exact h2, rfl, rfl, [], by simp, by simp⟩
  · unfold prxAt; dsimp only; rw [prxAt_lset hr, ite_eq_left rfl]
  · simp only [valOf, M.resolve, o.fresh h.nsrc (Nat.le_refl _)]
    exact initOf_append_fresh _ _ _ (fun q hq => Nat.ne_of_lt (o.inits q hq))

theorem initOf_mem : ∀ (l : List (Nat × SV P)) (s : Nat) (v : SV P), M.initOf l s = v → v = .unset ∨ (s, v) ∈ l
  | [], _, _, h => Or.inl h.symm
  | (n, w) :: l, s, v, h => by
    simp only [M.initOf] at h
    split at h
    · rename_i e; subst h; subst e; exact Or.inr List.mem_cons_self
    · rcases initOf_mem l s v h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- What changes when new sources and new proxies are appended to the memory. -/
theorem append_ok {h h' : H P} (o : Ok E σ h) {ps : List (PR P)} {l : List (Nat × SV P)} (hu : h'.untrack = h.untrack)
    (ho : h'.owned = h.owned) (hob : h'.objs = h.objs) (hn : h.nsrc ≤ h'.nsrc) (hp : h'.prx = h.prx ++ ps)
    (hi : h'.inits = h.inits ++ l) (hl : ∀ q ∈ l, h.nsrc ≤ q.1 ∧ q.1 < h'.nsrc) (hrx : h'.rx = h.rx) (hrun : h'.run = h.run)
    (hj : ∀ q ∈ l, ∀ x, q.2 = .js x → proxyOf E x = none)
    (hps : ∀ r ∈ ps, r.born = 0 ∧ r.version < h'.nsrc ∧ ∀ q ∈ r.sources, q.2 < h'.nsrc) :
    Ok E σ h' ∧ Later E σ h h' ∧ ∀ i r, prxAt h i = some r → prxAt h' i = some r := by
  have keep : ∀ i r, prxAt h i = some r → prxAt h' i = some r := by
    intro i r hr
    unfold prxAt at hr ⊢
    have := (List.getElem?_eq_some_iff.mp hr).1
    rw [hp, List.getElem?_append_left this]; exact hr
  have back : ∀ i r, prxAt h' i = some r → prxAt h i = some r ∨ r ∈ ps := by
    intro i r hr
    unfold prxAt at hr ⊢
    rw [hp] at hr
    by_cases hlt : i < h.prx.length
    · rw [List.getElem?_append_left hlt] at hr; exact Or.inl hr
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hr; exact Or.inr (List.mem_of_getElem? hr)
  have here : ∀ x, Here E h x → Here E h' x := fun x hx j hj => by
    obtain ⟨r, h1⟩ := hx j hj; exact ⟨r, keep j r h1⟩
  refine ⟨⟨by unfold inReaction; rw [hrx]; exact o.rx, hu.trans o.untrack, ho.trans o.owned, ?_, fun s hs => o.fresh s (Nat.le_trans hn hs), ?_, ?_, ?_, fun t k x w e c hd => here x (o.objs t k x w e c (by rw [← hob]; exact hd)), fun t k x w e c hd => here x (o.inh t k x w e c (by rw [← hob]; exact hd))⟩, ⟨hob, hn, ?_, ?_⟩, keep⟩
  · intro i r hr
    rcases back i r hr with hr | hr
    · have := o.born i r hr
      simpa [ownAs, inReaction, hrx, hrun] using this
    · simp [ownAs, (hps r hr).1]
  · intro q hq
    rw [hi] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Nat.lt_of_lt_of_le (o.inits q hq) hn
    · exact (hl q hq).2
  · intro i r hr
    rcases back i r hr with hr | hr
    · exact ⟨Nat.lt_of_lt_of_le (o.srcs i r hr).1 hn, fun q hq => Nat.lt_of_lt_of_le ((o.srcs i r hr).2 q hq) hn⟩
    · exact (hps r hr).2
  · intro s x hs hx
    by_cases hlt : s < h.nsrc
    · rw [valOf_append (fun q hq => (hl q hq).1) hlt hi] at hx
      exact here x (o.vals s x hlt hx)
    · have hge := Nat.le_of_not_lt hlt
      simp only [valOf, M.resolve, o.fresh s hge] at hx
      rcases initOf_mem _ _ _ hx with h1 | h1
      · cases h1
      · rw [hi] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · have := o.inits _ h1; simp only at this; omega
        · intro j h2; rw [hj _ h1 x rfl] at h2; cases h2
  · exact fun s hs => valOf_append (fun q hq => (hl q hq).1) hs hi
  · exact fun i r hr => ⟨r, keep i r hr, rfl, rfl, [], by simp, by simp⟩

/-- CreateStateProxy (sec-createstateproxy) of a value of a proxy that the run did not create. -/
theorem proxify_run {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) :
    ∃ x h', proxifyO E false v h = .ret (.ok x h') ∧ Ok E σ h' ∧ Later E σ h h' ∧
      (∀ i r, prxAt h i = some r → prxAt h' i = some r) ∧ Here E h' x := by
  have triv : ∃ x h', (M.pure v h : Prg (SV P) (Res P (XJ P))) = .ret (.ok x h') ∧ Ok E σ h' ∧ Later E σ h h' ∧
      (∀ i r, prxAt h i = some r → prxAt h' i = some r) ∧ Here E h' x := ⟨v, h, rfl, o, Later.refl E σ h, fun _ _ x => x, hv⟩
  have mk : ∀ arr, ∃ x h', mkProxyO E false v arr h = .ret (.ok x h') ∧ Ok E σ h' ∧ Later E σ h h' ∧
      (∀ i r, prxAt h i = some r → prxAt h' i = some r) ∧ Here E h' x := by
    intro arr
    have fin : ∀ {h' : H P} {q : PR P}, h'.prx = h.prx ++ [q] → (Ok E σ h' ∧ Later E σ h h' ∧ ∀ i r, prxAt h i = some r → prxAt h' i = some r) →
        Ok E σ h' ∧ Later E σ h h' ∧ (∀ i r, prxAt h i = some r → prxAt h' i = some r) ∧ Here E h' (.prx h.prx.length) := by
      intro h' q hq ⟨a, b, c⟩
      refine ⟨a, b, c, fun j hj => ⟨q, ?_⟩⟩
      cases hj; unfold prxAt; rw [hq]; simp
    cases arr with
    | false =>
      refine ⟨_, _, by simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
      exact fin rfl (append_ok o (ps := [_]) (l := [_]) rfl rfl rfl (Nat.le_succ _) rfl rfl (by simp) rfl rfl (by simp) (by simp))
    | true =>
      refine ⟨_, _, by simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
      exact fin rfl (append_ok o (ps := [_]) (l := [_, _]) rfl rfl rfl (by dsimp only; omega) rfl (by simp only [List.append_assoc]; rfl) (by simp; omega) rfl rfl
        (by simp [proxyOf]) (by simp; omega))
  unfold proxifyO
  split
  · exact triv
  · split
    · exact mk false
    · exact mk true
    · exact triv

/-! ### The enumerable properties of a proxy -/

/-- [[Enumerable]] of a descriptor. -/
def enumerable : Desc P → Bool
  | .data _ _ e _ => e
  | .acc _ _ e _ => e

variable (E) in
/-- `k` is an enumerable own String property of the proxy with the record `r`: one whose
  [[GetOwnProperty]] (sec-stateproxygetownproperty) is enumerable. A key with a source is present when
  its value is not `~missing~`, with the [[Enumerable]] of the target, if the target has it; a key
  without one is a property of the target. -/
def EnumKey (σ : Nat → SV P) (h : H P) (r : PR P) (k : PKey) : Prop :=
  k.isStr = true ∧ match srcOf r.sources k with
  | some s => valOf σ h s ≠ .missing ∧ (match tGop E h.objs r.target k with | some (.data _ _ e _) => e | _ => true) = true
  | none => ∃ d, tGop E h.objs r.target k = some d ∧ enumerable d = true

variable (E) in
/-- `k` is an own String property of the proxy with the record `r`, enumerable or not (such as `length`). -/
def OwnKey (σ : Nat → SV P) (h : H P) (r : PR P) (k : PKey) : Prop :=
  k.isStr = true ∧ match srcOf r.sources k with
  | some s => valOf σ h s ≠ .missing
  | none => (tGop E h.objs r.target k).isSome = true

theorem EnumKey.own {h : H P} {r : PR P} {k : PKey} (hk : EnumKey E σ h r k) : OwnKey E σ h r k := by
  unfold EnumKey at hk; unfold OwnKey
  refine ⟨hk.1, ?_⟩
  have := hk.2
  split at this
  · exact this.1
  · obtain ⟨d, hd, _⟩ := this; rw [hd]; rfl

theorem srcOf_app : ∀ (a b : List (PKey × Nat)) (k : PKey),
    srcOf (a ++ b) k = match srcOf a k with | some s => some s | none => srcOf b k
  | [], _, _ => rfl
  | (k', s) :: a, b, k => by
    simp only [List.cons_append, srcOf]
    split
    · rfl
    · exact srcOf_app a b k

theorem srcOf_mem' : ∀ (a : List (PKey × Nat)) (k : PKey) (s : Nat), srcOf a k = some s → (k, s) ∈ a
  | [], _, _, h => by simp [srcOf] at h
  | (k', s') :: a, k, s, h => by
    simp only [srcOf] at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (srcOf_mem' a k s h)

/-- The source of a key after reads: the one from before, or a new one (`Later.prx`). -/
theorem Later.src {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {i : Nat} {r r' : PR P} (hr : prxAt h i = some r)
    (hr' : prxAt h' i = some r') (k : PKey) :
    (∃ s, srcOf r.sources k = some s ∧ srcOf r'.sources k = some s ∧ valOf σ h' s = valOf σ h s) ∨
    (srcOf r.sources k = none ∧ srcOf r'.sources k = none) ∨
    (srcOf r.sources k = none ∧ ∃ s, srcOf r'.sources k = some s ∧
      ((valOf σ h' s = .missing ∧ tHas E h.objs r.target k = false) ∨
       (valOf σ h' s ≠ .missing ∧ StateExt.tracked E h.objs r.target k = true))) := by
  obtain ⟨r2, p1, _, _, l, p4, p5⟩ := a.prx i r hr
  rw [hr'] at p1; cases p1
  rw [p4, srcOf_app]
  cases hs : srcOf r.sources k with
  | some s => exact Or.inl ⟨s, rfl, rfl, a.vals s ((o.srcs i r hr).2 _ (srcOf_mem' _ _ _ hs))⟩
  | none =>
    cases hl : srcOf l k with
    | none => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | some s => exact Or.inr (Or.inr ⟨rfl, s, rfl, p5 _ (srcOf_mem' _ _ _ hl)⟩)

theorem Later.same {h h' : H P} (a : Later E σ h h') {i : Nat} {r r' : PR P} (hr : prxAt h i = some r)
    (hr' : prxAt h' i = some r') : r'.target = r.target ∧ r'.version = r.version := by
  obtain ⟨r2, p1, p2, p3, _⟩ := a.prx i r hr
  rw [hr'] at p1; cases p1; exact ⟨p2, p3⟩

theorem tracked_desc {os : List (HObj P)} {t : XJ P} {k : PKey} (ht : StateExt.tracked E os t k = true) :
    ∃ x e c, tGop E os t k = some (.data x true e c) := by
  unfold StateExt.tracked at ht
  split at ht
  · exact ⟨_, _, _, by assumption⟩
  · cases ht

/-- **Reads do not change which properties are enumerable.** -/
theorem EnumKey.iff (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {i : Nat} {r r' : PR P} (hr : prxAt h i = some r)
    (hr' : prxAt h' i = some r') (k : PKey) : EnumKey E σ h' r' k ↔ EnumKey E σ h r k := by
  have ht := (a.same hr hr').1
  unfold EnumKey
  rw [ht, a.objs]
  rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
  · simp only [h1, h2, h3]
  · simp only [h1, h2]
  · simp only [h1, h2]
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine ⟨fun hc => absurd h3 hc.2.1, fun ⟨_, d, hd, _⟩ => ?_⟩
      rw [tHas_of_gop E hT h r.target k d hd] at h4; cases h4
    · obtain ⟨x, e, c, hd⟩ := tracked_desc h4
      simp only [hd, enumerable, Option.some.injEq, exists_eq_left', h3, ne_eq, not_false_eq_true, true_and]

/-- Reads do not change the own properties either. -/
theorem OwnKey.iff (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {i : Nat} {r r' : PR P} (hr : prxAt h i = some r)
    (hr' : prxAt h' i = some r') (k : PKey) : OwnKey E σ h' r' k ↔ OwnKey E σ h r k := by
  have ht := (a.same hr hr').1
  unfold OwnKey
  rw [ht, a.objs]
  rcases a.src o hr hr' k with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
  · simp only [h1, h2, h3]
  · simp only [h1, h2]
  · simp only [h1, h2]
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine ⟨fun hc => absurd h3 hc.2, fun ⟨_, hd⟩ => ?_⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      rw [tHas_of_gop E hT h r.target k d hd] at h4; cases h4
    · obtain ⟨x, e, c, hd⟩ := tracked_desc h4
      simp only [hd, Option.isSome_some, h3, ne_eq, not_false_eq_true]

/-- The own String property `k` of the proxy with the record `r` has a source among the sources `T`, if it
  can have one: it is a writable data property of the target or it has one already. -/
def KeyIn (E : Env P) (σ : Nat → SV P) (h : H P) (T : List Nat) (r : PR P) (k : PKey) : Prop :=
  OwnKey E σ h r k → (StateExt.tracked E h.objs r.target k = true ∨ (srcOf r.sources k).isSome = true) → ∃ s, srcOf r.sources k = some s ∧ s ∈ T

theorem KeyIn.later (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {i : Nat} {r r' : PR P} (hr : prxAt h i = some r)
    (hr' : prxAt h' i = some r') {T T' : List Nat} (hTT : ∀ s ∈ T, s ∈ T') {k : PKey} (d : KeyIn E σ h T r k) : KeyIn E σ h' T' r' k := by
  intro hk hs
  have hk0 := (OwnKey.iff hT o a hr hr' k).mp hk
  have ht := (a.same hr hr').1
  rcases a.src o hr hr' k with ⟨s, h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, s, h2, h3⟩
  · obtain ⟨s', h4, h5⟩ := d hk0 (Or.inr (by rw [h1]; rfl))
    exact ⟨s', by rw [h2, ← h1]; exact h4, hTT _ h5⟩
  · rw [h2, ht, a.objs] at hs
    obtain ⟨s', h4, _⟩ := d hk0 (by rw [h1]; exact hs)
    rw [h1] at h4; cases h4
  · rcases h3 with ⟨h3, _⟩ | ⟨_, h3⟩
    · unfold OwnKey at hk; simp only [h2] at hk; exact absurd h3 hk.2
    · obtain ⟨s', h4, _⟩ := d hk0 (Or.inl h3)
      rw [h1] at h4; cases h4

/-! ### The internal methods that a deep read uses -/

variable {eq : Nat → SV P → SV P → Bool}

theorem Wp.congr {α : Type} {m m' : M P α} {h : H P} {Q : Res P α → List Nat → Prop} (he : m h = m' h) (w : Wp eq σ m' h Q) :
    Wp eq σ m h Q := by unfold Wp at w ⊢; rw [he]; exact w

/-- `m` runs from `h` without a read: its result is known. -/
theorem Wp.run {α : Type} {m : M P α} {h : H P} {Q : Res P α → List Nat → Prop} {r : Res P α} (he : m h = .ret r) (hq : Q r []) :
    Wp eq σ m h Q := by unfold Wp; rw [he]; exact ⟨rfl, hq⟩

/-- The initial value of the source of a key that a read finds absent or tracked (step 4 of
  sec-stateproxyget). -/
theorem initial_run {h : H P} (o : Ok E σ h) {i : Nat} {r : PR P} (hr : prxAt h i = some r) (hT : TLaws E.T) (k : PKey)
    (hk : tHas E h.objs r.target k = false ∨ StateExt.tracked E h.objs r.target k = true) :
    ∃ v h', initial E r.born r.target k (tHas E h.objs r.target k) h = .ret (.ok v h') ∧ Ok E σ h' ∧ Later E σ h h' ∧
      prxAt h' i = some r ∧
      ((v = .missing ∧ tHas E h.objs r.target k = false) ∨ (v ≠ .missing ∧ StateExt.tracked E h.objs r.target k = true)) ∧
      ∀ x, v = .js x → Here E h' x := by
  rcases hk with hk | hk
  · exact ⟨.missing, h, by simp [initial, hk, M.pure], o, Later.refl E σ h, hr, Or.inl ⟨rfl, hk⟩, by simp⟩
  · obtain ⟨x, e, c, hd⟩ := tracked_desc hk
    have hx := tHas_of_gop E hT h r.target k _ hd
    obtain ⟨y, h', h1, h2, h3, h4, h5⟩ := proxify_run (E := E) o x (o.objs _ _ _ _ _ _ hd)
    refine ⟨.js y, h', ?_, h2, h3, h4 i r hr, Or.inr ⟨by simp, hk⟩, fun z hz => by cases hz; exact h5⟩
    have hb := o.born i r hr
    simp only [initial, hx, ↓reduceIte, M.bind_eq, M.pure_eq, M.bind, tGet, hd, M.pure, Prg.bind, hb, h1]
    rfl

/-- What a read of the key `k` of the proxy `i` gives, with its result `res` and the sources `T` read. -/
def KeyRead (E : Env P) (σ : Nat → SV P) (i : Nat) (k : PKey) (res : Res P (XJ P)) (T : List Nat) : Prop :=
  ∀ r, prxAt res.mem i = some r →
    (∃ s, srcOf r.sources k = some s ∧ s ∈ T ∧ res = .ok (decode (valOf σ res.mem s)) res.mem) ∨
    (srcOf r.sources k = none ∧ StateExt.tracked E res.mem.objs r.target k = false ∧
      ∀ x w e c, tGop E res.mem.objs r.target k = some (.data x w e c) → res = .ok x res.mem)

/-- **StateProxyGet (sec-stateproxyget) during a run that only reads**: the source of the key, which
  exists or is created, is read with Get and its value returned; a property that has none is an
  accessor, a non-writable or an inherited one. -/
theorem pget_reads (hT : TLaws E.T) (hF : EnvReads E) {h : H P} (o : Ok E σ h) (i : Nat) (k : PKey) :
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
            Wp eq σ (match d with
              | some (.data v _ _ _) => M.pure v
              | some (.acc (some g) _ _ _) => E.fns g (.prx i) []
              | _ => M.pure .undef) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ x h', res = .ok x h' → Here E h' x) ∧ KeyRead E σ i k res T) := by
          intro d hw hd
          split
          · refine Wp.pure (fin _ _ ⟨⟨o, Later.refl E σ h⟩, fun x h2 he => by cases he; exact hw _ _ _ _ rfl⟩ (fun x w e c hx => ?_))
            have := hd _ _ _ _ hx; cases this; rfl
          · exact (hF _ _ _ eq σ h o (fun j hj => by cases hj; exact ⟨r, hr⟩)).mono (fun res T hq => fin res T hq (fun x w e c hx => by have := hd _ _ _ _ hx; cases this))
          · rename_i n1 n2
            exact Wp.pure (fin _ _ ⟨⟨o, Later.refl E σ h⟩, fun x h2 he => by cases he; intro j hj; cases hj⟩ (fun x w e c hx => absurd (hd _ _ _ _ hx) (n1 _ _ _ _)))
        cases hd : tGop E h.objs r.target k with
        | some d => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (some d) (fun x w e c he => by cases he; exact o.objs _ _ _ _ _ _ hd) (fun x w e c hx => by rw [← hd]; exact hx))
        | none => exact Wp.congr (by simp only [tGet, hd]; rfl) (call (tInh E h.objs r.target k) (fun x w e c he => o.inh _ _ _ _ _ _ he) (fun x w e c hx => by rw [hd] at hx; cases hx))

/-- StateProxyHas (sec-stateproxyhas) in a reaction only reads, and it reads the source of the key, which it
  creates for a tracked property. -/
theorem phas_reads (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (i : Nat) (k : PKey) :
    Wp eq σ (phas E i k) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧ ∀ r, prxAt res.mem i = some r → KeyIn E σ res.mem T r k) := by
  cases hr : prxAt h i with
  | none => exact Wp.run (r := .ok false h) (by simp [phas, hr, M.pure]) ⟨⟨o, Later.refl E σ h⟩, fun r h2 => by simp only [Res.mem] at h2; rw [hr] at h2; cases h2⟩
  | some r =>
    cases hs : srcOf r.sources k with
    | some s =>
      refine Wp.congr (m' := M.bind (M.bind (M.peekS s) (fun v => M.pure (decide (v ≠ .missing) || tHas E h.objs r.target k)))
        (fun has => M.bind (M.pure s) (fun s => M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else has))))) ?_ ?_
      · simp only [phas, hr, hs, Option.isSome_some, Bool.true_or, ↓reduceIte]
      · exact Wp.bind (Wp.bind (Wp.peekS (Wp.pure (Wp.bind (Wp.pure (Wp.bind (Wp.getS o.untrack o.owned (Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun r2 h2 _ _ => by
          simp only [Res.mem] at h2; rw [hr] at h2; cases h2; exact ⟨s, hs, by simp⟩⟩))))))))
    | none =>
      by_cases hc : (inReaction h && (!tHas E h.objs r.target k || StateExt.tracked E h.objs r.target k)) = true
      · refine Wp.congr (m' := M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init => createProp i k init)) (fun s =>
          M.bind (M.getS s) (fun v => M.pure (if v = .missing then false else tHas E h.objs r.target k)))) ?_ ?_
        · simp only [phas, hr, hs, M.bind, M.pure, Prg.bind, Option.isSome_none, Bool.false_or, hc, ↓reduceIte]
        · have hc2 : tHas E h.objs r.target k = false ∨ StateExt.tracked E h.objs r.target k = true := by
            cases hh : tHas E h.objs r.target k <;> simp [hh] at hc ⊢; exact hc.2
          obtain ⟨v, h1, e1, o1, l1, r1, c1, w1⟩ := initial_run o hr hT k hc2
          rw [← l1.objs] at c1
          obtain ⟨h2, e2, o2, l2, r2, v2, _⟩ := createProp_run o1 r1 k v c1 w1
          exact Wp.bind (Wp.bind (Wp.run e1 (Wp.run e2 (Wp.bind (Wp.getS o2.untrack o2.owned (Wp.pure ⟨⟨o2, l1.trans E o1 l2⟩, fun r3 h3 _ _ => by
            simp only [Res.mem] at h3; rw [r2] at h3; cases h3
            exact ⟨h1.nsrc, by simp only [srcOf_app, hs, srcOf, ↓reduceIte], by simp⟩⟩))))))
      · have hn : StateExt.tracked E h.objs r.target k = false := by
          rw [o.rx, Bool.true_and] at hc
          cases hh : StateExt.tracked E h.objs r.target k <;> simp [hh] at hc ⊢
        refine Wp.run (r := .ok (tHas E h.objs r.target k) h) ?_ ⟨⟨o, Later.refl E σ h⟩, fun r2 h2 _ h4 => by
          simp only [Res.mem] at h2; rw [hr] at h2; cases h2
          simp only [Res.mem, hn, hs] at h4; simp at h4⟩
        simp only [phas, hr, hs, M.bind, M.pure, Prg.bind, Option.isSome_none, Bool.false_or, hc, Bool.false_eq_true, ↓reduceIte]

/-- StateProxyGetOwnProperty (sec-stateproxygetownproperty) only reads, and gives an enumerable property
  for every enumerable String key. -/
theorem pgop_reads (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (i : Nat) (k : PKey) :
    Wp eq σ (pgop E i k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ d h' r, res = .ok d h' → prxAt h i = some r → EnumKey E σ h r k → ∃ d', d = some d' ∧ enumerable d' = true) ∧
      ∀ r, prxAt res.mem i = some r → KeyIn E σ res.mem T r k) := by
  unfold pgop
  simp only [M.bind_eq, M.pure_eq]
  refine Wp.bind ((phas_reads hT o i k).mono (fun r0 T0 ⟨⟨o1, l1⟩, ki⟩ => ?_))
  cases r0 with
  | err e h1 => exact ⟨⟨⟨o1, l1⟩, fun _ _ _ he => by cases he⟩, ki⟩
  | ok b h1 =>
    simp only [Res.mem] at o1 l1 ki
    have ki' : ∀ T r, prxAt h1 i = some r → KeyIn E σ h1 (T0 ++ T) r k := fun T r hr hk hs => by
      obtain ⟨s, a1, a2⟩ := ki r hr hk hs
      exact ⟨s, a1, List.mem_append_left _ a2⟩
    refine Wp.bind (Wp.run (r := .ok h1 h1) rfl ?_)
    dsimp only
    cases hr1 : prxAt h1 i with
    | none =>
      refine Wp.pure ⟨⟨⟨o1, l1⟩, fun d h' r _ hr _ => ?_⟩, ki' _⟩
      obtain ⟨r2, h2, _⟩ := l1.prx i r hr
      rw [hr1] at h2; cases h2
    | some r1 =>
      dsimp only
      have fin : ∀ d T, (∀ r, prxAt h i = some r → EnumKey E σ h r k → ∃ d', d = some d' ∧ enumerable d' = true) →
          Wp eq σ (if E.inv.gop (tExt E r1.target) (tGop E h1.objs r1.target k) d = true then M.pure d else M.throw .typeError) h1
            (fun r' T' => (fun (res : Res P (Option (Desc P))) (T : List Nat) => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧
              ∀ d h' r, res = .ok d h' → prxAt h i = some r → EnumKey E σ h r k → ∃ d', d = some d' ∧ enumerable d' = true) ∧
              ∀ r, prxAt res.mem i = some r → KeyIn E σ res.mem T r k) r' (T0 ++ (T ++ T'))) := by
        intro d T hd
        split
        · exact Wp.pure ⟨⟨⟨o1, l1⟩, fun d2 h' r he hr hk => by cases he; exact hd r hr hk⟩, ki' _⟩
        · exact Wp.throw ⟨⟨⟨o1, l1⟩, fun _ _ _ he => by cases he⟩, ki' _⟩
      cases hs : srcOf r1.sources k with
      | none =>
        refine Wp.bind (Wp.pure (fin _ [] (fun r hr hk => ?_)))
        have := (EnumKey.iff hT o l1 hr hr1 k).mpr hk
        simp only [EnumKey, hs] at this
        exact this.2
      | some s =>
        refine Wp.bind (Wp.getS o1.untrack o1.owned ?_)
        dsimp only
        have he : ∀ r, prxAt h i = some r → EnumKey E σ h r k → valOf σ h1 s ≠ .missing ∧ (match tGop E h1.objs r1.target k with | some (.data _ _ e _) => e | _ => true) = true := by
          intro r hr hk
          have := (EnumKey.iff hT o l1 hr hr1 k).mpr hk
          simp only [EnumKey, hs] at this
          exact this.2
        change Wp eq σ (match valOf σ h1 s with | .missing => _ | v => _) h1 _
        split
        · rename_i hv
          exact Wp.bind (Wp.pure (fin _ [s] (fun r hr hk => absurd hv (he r hr hk).1)))
        · split
          · rename_i hd
            refine Wp.bind (Wp.pure (fin _ [s] (fun r hr hk => ⟨_, rfl, ?_⟩)))
            have := (he r hr hk).2; rw [hd] at this; exact this
          · exact Wp.bind (Wp.pure (fin _ [s] (fun r hr hk => ⟨_, rfl, rfl⟩)))

theorem presentKeys_reads (r : PR P) (h0 h : H P) : ∀ ks, Wp eq σ (presentKeys r h0 ks) h (fun res T => ∃ out, res = .ok out h ∧ T = [] ∧
    ∀ k ∈ ks, (∀ s, srcOf r.sources k = some s → valOf σ h s ≠ .missing) → k ∈ out)
  | [] => Wp.pure ⟨[], rfl, rfl, by simp⟩
  | k :: ks => by
    simp only [presentKeys, M.bind_eq, M.pure_eq]
    have rest : ∀ (keep : Bool), ((∀ s, srcOf r.sources k = some s → valOf σ h s ≠ .missing) → keep = true) →
        Wp eq σ (M.bind (presentKeys r h0 ks) (fun rest => M.pure (if keep then k :: rest else rest))) h
          (fun res T => ∃ out, res = .ok out h ∧ T = [] ∧ ∀ k' ∈ k :: ks, (∀ s, srcOf r.sources k' = some s → valOf σ h s ≠ .missing) → k' ∈ out) := by
      intro keep hk
      refine Wp.bind ((presentKeys_reads r h0 h ks).mono ?_)
      rintro _ _ ⟨out, rfl, rfl, ho⟩
      refine Wp.pure ⟨_, rfl, rfl, fun k' hk' hp => ?_⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · simp [hk hp]
      · have := ho k' hk' hp
        split <;> simp [this]
    split
    · exact Wp.bind (Wp.pure (rest true (fun _ => rfl)))
    · rename_i s hs
      exact Wp.bind (Wp.peekS (Wp.bind (Wp.pure (rest _ (fun hp => by simpa [valOf] using hp s hs)))))

theorem addedKeys_reads (h0 h : H P) (t : XJ P) : ∀ l, Wp eq σ (addedKeys E h0 t l) h (fun res T => ∃ out, res = .ok out h ∧ T = [] ∧
    ∀ q ∈ l, valOf σ h q.2 ≠ .missing → tGop E h0.objs t q.1 = none → q.1 ∈ out)
  | [] => Wp.pure ⟨[], rfl, rfl, by simp⟩
  | (k, s) :: l => by
    simp only [addedKeys, M.bind_eq, M.pure_eq]
    refine Wp.bind (Wp.peekS (Wp.bind ((addedKeys_reads h0 h t l).mono ?_)))
    rintro _ _ ⟨out, rfl, rfl, ho⟩
    refine Wp.pure ⟨_, rfl, rfl, fun q hq h1 h2 => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [ite_eq_left ⟨h1, by simp [h2]⟩]; exact List.mem_cons_self
    · have := ho q hq h1 h2
      split <;> simp [this]

theorem propOf_mem : ∀ (l : List (PKey × XJ P)) (k : PKey) (v : XJ P), propOf l k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [propOf] at h
  | (k', v') :: l, k, v, h => by
    simp only [propOf] at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (propOf_mem l k v h)

/-- The own properties of a target are among its own keys (ECMA-262 10.1.11). -/
theorem tKeys_of_gop (hT : TLaws E.T) {os : List (HObj P)} {t : XJ P} {k : PKey} {d : Desc P} (hd : tGop E os t k = some d) :
    k ∈ tKeys E os t := by
  cases t with
  | ext a => exact (hT.keys_iff a k).mpr (by simp only [tGop] at hd; simp [hd])
  | ho i =>
    simp only [tGop, tKeys] at hd ⊢
    split at hd
    · split at hd
      · rename_i h1; rw [h1.1, h1.2]; simp
      · obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp hd
        have hm := propOf_mem _ _ _ hv
        simp only [List.mem_append, List.mem_map, List.mem_filter]
        cases k with
        | idx n => exact Or.inl (Or.inl ⟨_, ⟨hm, rfl⟩, rfl⟩)
        | str n => exact Or.inr ⟨_, ⟨hm, rfl⟩, rfl⟩
        | sym n => exact Or.inr ⟨_, ⟨hm, rfl⟩, rfl⟩
    · cases hd
  | _ => simp [tGop] at hd

/-- StateProxyOwnKeys (sec-stateproxyownkeys) reads [[Version]] and lists every own property. -/
theorem pownKeys_reads (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (i : Nat) :
    Wp eq σ (pownKeys E i) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ ks h' r, res = .ok ks h' → prxAt h i = some r → r.version ∈ T ∧ ∀ k, OwnKey E σ h r k → k ∈ ks) := by
  cases hr : prxAt h i with
  | none => exact Wp.run (r := .ok [] h) (by simp [pownKeys, hr, M.pure]) ⟨⟨o, Later.refl E σ h⟩, fun _ _ _ _ hr => by cases hr⟩
  | some r =>
    refine Wp.congr (by simp only [pownKeys, hr, M.bind_eq, M.pure_eq]; rfl) (Wp.bind (Wp.getS o.untrack o.owned (Wp.bind ((presentKeys_reads r h h _).mono ?_))))
    rintro _ _ ⟨tk, rfl, rfl, h1⟩
    refine Wp.bind ((addedKeys_reads h h r.target r.sources).mono ?_)
    rintro _ _ ⟨ak, rfl, rfl, h2⟩
    dsimp only
    split
    · refine Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun ks h' r2 he hr2 => ?_⟩
      cases he; cases hr2
      refine ⟨by simp, fun k hk => ?_⟩
      obtain ⟨_, hk⟩ := hk
      cases hg : tGop E h.objs r.target k with
      | some d =>
        refine List.mem_append_left _ (h1 k (tKeys_of_gop hT hg) (fun s hs => ?_))
        simp only [hs] at hk; exact hk
      | none =>
        cases hs : srcOf r.sources k with
        | none => simp only [hs, hg] at hk; cases hk
        | some s =>
          simp only [hs] at hk
          exact List.mem_append_right _ (h2 (k, s) (srcOf_mem' _ _ _ hs) hk hg)
    · exact Wp.throw ⟨⟨o, Later.refl E σ h⟩, fun _ _ _ he => by cases he⟩

variable (E) in
/-- `k` is an enumerable own String property of the object `v`, a state proxy or not. -/
def EnumProp (σ : Nat → SV P) (h : H P) (v : XJ P) (k : PKey) : Prop :=
  match proxyOf E v with
  | some i => ∃ r, prxAt h i = some r ∧ EnumKey E σ h r k
  | none => k.isStr = true ∧ ∃ d, tGop E h.objs v k = some d ∧ enumerable d = true

theorem EnumProp.fwd (hT : TLaws E.T) {h h' : H P} (o : Ok E σ h) (a : Later E σ h h') {v : XJ P} {k : PKey} (hk : EnumProp E σ h v k) :
    EnumProp E σ h' v k := by
  unfold EnumProp at hk ⊢
  split at hk
  · rename_i i hi
    obtain ⟨r, h1, h2⟩ := hk
    obtain ⟨r', h3, _⟩ := a.prx i r h1
    exact ⟨r', h3, (EnumKey.iff hT o a h1 h3 k).mpr h2⟩
  · rename_i hi
    rw [a.objs]; exact hk

theorem vGop_reads (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (k : PKey) :
    Wp eq σ (vGop E v k) h (fun res T => ((Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ d h', res = .ok d h' → EnumProp E σ h v k → ∃ d', d = some d' ∧ enumerable d' = true) ∧
      ∀ i r, proxyOf E v = some i → prxAt res.mem i = some r → KeyIn E σ res.mem T r k) := by
  cases hi : proxyOf E v with
  | some i =>
    refine Wp.congr (m' := pgop E i k) (by simp only [vGop, hi]) ((pgop_reads hT o i k).mono (fun res T ⟨⟨h1, h2⟩, h5⟩ => ⟨⟨h1, fun d h' he hk => ?_⟩, fun j r hj hr => by cases hj; exact h5 r hr⟩))
    simp only [EnumProp, hi] at hk
    obtain ⟨r, h3, h4⟩ := hk
    exact h2 d h' r he h3 h4
  | none =>
    refine Wp.run (r := .ok (tGop E h.objs v k) h) (by simp only [vGop, hi, M.pure]) ⟨⟨⟨o, Later.refl E σ h⟩, fun d h' he hk => ?_⟩, fun _ _ hj => by simp at hj⟩
    cases he
    simp only [EnumProp, hi] at hk
    exact hk.2

/-- The keys of a list have their sources among `T`, if `v` is a proxy. -/
def KeysIn (E : Env P) (σ : Nat → SV P) (h : H P) (T : List Nat) (v : XJ P) (ks : List PKey) : Prop :=
  ∀ k ∈ ks, ∀ i r, proxyOf E v = some i → prxAt h i = some r → KeyIn E σ h T r k

/-- The loop of EnumerableOwnProperties. -/
theorem vKeys_go_reads (hT : TLaws E.T) (v : XJ P) : ∀ (ks : List PKey) {h : H P}, Ok E σ h → Here E h v →
    Wp eq σ (vKeys.go E v ks) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ out h', res = .ok out h' → (∀ k ∈ ks, EnumProp E σ h v k → k ∈ out) ∧ KeysIn E σ h' T v ks)
  | [], h, o, _ => by
    unfold vKeys.go
    exact Wp.pure ⟨⟨o, Later.refl E σ h⟩, fun _ _ _ => ⟨fun k hk => (by cases hk), fun k hk => (by cases hk)⟩⟩
  | k :: ks, h, o, hv => by
    unfold vKeys.go
    split
    · simp only [M.bind_eq, M.pure_eq]
      refine Wp.bind ((vGop_reads hT o v k).mono (fun r0 T0 ⟨⟨⟨o1, l1⟩, h1⟩, h5⟩ => ?_))
      cases r0 with
      | err e h' => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
      | ok d h' =>
        simp only [Res.mem] at o1 l1 h5
        refine Wp.bind ((vKeys_go_reads hT v ks o1 (hv.fwd E l1)).mono (fun r2 T2 ⟨⟨o2, l2⟩, h2⟩ => ?_))
        cases r2 with
        | err e h'' => exact ⟨⟨o2, l1.trans E o1 l2⟩, fun _ _ he => by cases he⟩
        | ok rest h'' =>
          simp only [Res.mem] at o2 l2
          obtain ⟨h2, h6⟩ := h2 rest h'' rfl
          have more : ∀ k' ∈ ks, EnumProp E σ h v k' → k' ∈ rest := fun k' hk' he => h2 k' hk' (he.fwd hT o l1)
          have ins : ∀ T3, KeysIn E σ h'' (T0 ++ (T2 ++ T3)) v (k :: ks) := by
            intro T3 k' hk' i r hi hr
            rcases List.mem_cons.mp hk' with rfl | hk'
            · obtain ⟨r1, hr1⟩ := (hv.fwd E l1) i hi
              exact (h5 i r1 hi hr1).later hT o1 l2 hr1 hr (fun s hs => List.mem_append_left _ hs)
            · exact (h6 k' hk' i r hi hr).later hT o2 (Later.refl E σ h'') hr hr (fun s hs => by simp [hs])
          have cons : Wp eq σ (M.pure (k :: rest)) h'' (fun res T3 => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧
              ∀ out h', res = .ok out h' → (∀ k' ∈ k :: ks, EnumProp E σ h v k' → k' ∈ out) ∧ KeysIn E σ h' (T0 ++ (T2 ++ T3)) v (k :: ks)) := by
            refine Wp.pure ⟨⟨o2, l1.trans E o1 l2⟩, fun out _ he => ?_⟩
            cases he
            refine ⟨fun k' hk' hp => ?_, ins _⟩
            rcases List.mem_cons.mp hk' with rfl | hk'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (more k' hk' hp)
          dsimp only
          split
          · exact cons
          · exact cons
          · rename_i n1 n2
            refine Wp.pure ⟨⟨o2, l1.trans E o1 l2⟩, fun out _ he => ?_⟩
            cases he
            refine ⟨fun k' hk' hp => ?_, ins _⟩
            rcases List.mem_cons.mp hk' with rfl | hk'
            · exfalso
              obtain ⟨d', e1, e2⟩ := h1 _ _ rfl hp
              cases d' with
              | data a b c e => simp only [enumerable] at e2; subst e2; exact n1 _ _ _ e1
              | acc a b c e => simp only [enumerable] at e2; subst e2; exact n2 _ _ _ e1
            · exact more k' hk' hp
    · rename_i hns
      refine (vKeys_go_reads hT v ks o hv).mono (fun r T ⟨h1, h2⟩ => ⟨h1, fun out h' he => ⟨fun k' hk' hp => ?_, fun k' hk' i r hi hr => ?_⟩⟩)
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · exfalso
          unfold EnumProp at hp
          split at hp
          · obtain ⟨_, _, h3, _⟩ := hp; exact hns h3
          · exact hns hp.1
        · exact (h2 out h' he).1 k' hk' hp
      · rcases List.mem_cons.mp hk' with rfl | hk'
        · exact fun hk => absurd hk.1 hns
        · exact (h2 out h' he).2 k' hk' i r hi hr

/-- EnumerableOwnProperties (`Object.keys`, the own part of a `for-in`) during a run that only reads: of a
  state proxy it reads [[Version]] and the source of every own String property (by
  [[GetOwnProperty]], also of those that are not enumerable), and it lists every enumerable String
  property. -/
theorem vKeys_reads (hT : TLaws E.T) {h : H P} (o : Ok E σ h) (v : XJ P) (hv : Here E h v) :
    Wp eq σ (vKeys E v) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ ks h', res = .ok ks h' → (∀ i r, proxyOf E v = some i → prxAt h' i = some r → r.version ∈ T ∧ ∀ k, KeyIn E σ h' T r k) ∧ ∀ k, EnumProp E σ h v k → k ∈ ks) := by
  unfold vKeys
  simp only [M.bind_eq]
  refine Wp.bind ?_
  have own : Wp eq σ (vOwnKeys E v) h (fun res T => (Ok E σ res.mem ∧ Later E σ h res.mem) ∧
      ∀ ks h', res = .ok ks h' → (∀ i r, proxyOf E v = some i → prxAt h i = some r → r.version ∈ T ∧ ∀ k, OwnKey E σ h r k → k ∈ ks) ∧ ∀ k, EnumProp E σ h v k → k ∈ ks) := by
    cases hi : proxyOf E v with
    | some i =>
      refine Wp.congr (m' := pownKeys E i) (by simp only [vOwnKeys, hi]) ((pownKeys_reads hT o i).mono (fun res T ⟨h1, h2⟩ => ⟨h1, fun ks h' he => ⟨fun j r hj hr => ?_, fun k hk => ?_⟩⟩))
      · cases hj; exact h2 ks h' r he hr
      · simp only [EnumProp, hi] at hk
        obtain ⟨r, h3, h4⟩ := hk
        exact (h2 ks h' r he h3).2 k h4.own
    | none =>
      refine Wp.run (r := .ok (tKeys E h.objs v) h) (by simp only [vOwnKeys, hi, M.pure]) ⟨⟨o, Later.refl E σ h⟩, fun ks h' he => ⟨fun _ _ hj => by simp at hj, fun k hk => ?_⟩⟩
      cases he
      simp only [EnumProp, hi] at hk
      obtain ⟨_, d, hd, _⟩ := hk
      exact tKeys_of_gop hT hd
  refine own.mono (fun r0 T0 ⟨⟨o1, l1⟩, h1⟩ => ?_)
  cases r0 with
  | err e h' => exact ⟨⟨o1, l1⟩, fun _ _ he => by cases he⟩
  | ok ks h' =>
    simp only [Res.mem] at o1 l1
    refine (vKeys_go_reads hT v ks o1 (hv.fwd E l1)).mono (fun r2 T2 ⟨⟨o2, l2⟩, h2⟩ => ⟨⟨o2, l1.trans E o1 l2⟩, fun out h'' he => ?_⟩)
    obtain ⟨h3, h4⟩ := h1 ks h' rfl
    obtain ⟨h5, h6⟩ := h2 out h'' he
    subst he
    simp only [Res.mem] at o2 l2
    have l12 := l1.trans E o1 l2
    refine ⟨fun i r hi hr => ?_, fun k hk => h5 k (h4 k hk) (hk.fwd hT o l1)⟩
    obtain ⟨r0, hr0⟩ := hv i hi
    obtain ⟨h7, h8⟩ := h3 i r0 hi hr0
    refine ⟨by rw [(l12.same hr0 hr).2]; exact List.mem_append_left _ h7, fun k hk hs => ?_⟩
    obtain ⟨s, a1, a2⟩ := h6 k (h8 k ((OwnKey.iff hT o l12 hr0 hr k).mp hk)) i r hi hr hk hs
    exact ⟨s, a1, List.mem_append_right _ a2⟩

end steps

end SvelteReactivity.Pkg14ElementDirectives06
