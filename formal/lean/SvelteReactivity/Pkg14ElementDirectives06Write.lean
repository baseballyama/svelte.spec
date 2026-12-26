/-
  Annex D.1, package 14-element-directives-06: a change of a property of a state proxy changes a
  source that a deep read of the proxy has read (sec-stateproxyset, sec-stateproxydelete).

  `Alters E σ h w r m`: the operation `m` changes the properties of the proxy `w`, whose record is `r`, in
  the memory `h` with the values `σ`: it assigns a value that is not the current one, adds a
  property, deletes one, or assigns another `length` to an array.
  `alters_changes`: such an operation performs a Set that changes the source of an own property or the
  [[Version]] of the proxy.

  Clause references: sec-stateproxyset, sec-stateproxydelete, sec-internalset, use.update.deep.
-/
import SvelteReactivity.Pkg14ElementDirectives06Deep
import SvelteReactivity.StateIntMut
import SvelteReactivity.StateExtWrite

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

section af
variable {eq : Nat → SV P → SV P → Bool} {α β : Type}

/-- After the run of `m` from `h` on the values `σ`, `Q` holds of its result and of the values. -/
def Af (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) {α : Type} (m : M P α) (h : H P) (Q : Res P α → (Nat → SV P) → Prop) : Prop :=
  Q ((m h).exec eq σ).1 ((m h).exec eq σ).2.2

theorem Af.bind {σ : Nat → SV P} {m : M P α} {f : α → M P β} {h : H P} {Q : Res P β → (Nat → SV P) → Prop}
    (w : Af eq σ m h (fun r σ' => match r with | .ok a h' => Af eq σ' (f a) h' Q | .err e h' => Q (.err e h') σ')) :
    Af eq σ (M.bind m f) h Q := by
  unfold Af M.bind at *
  rw [Prg.exec_bind]
  revert w
  generalize (m h).exec eq σ = x
  obtain ⟨r, l, σ'⟩ := x
  intro w
  cases r with
  | ok a h' => exact w
  | err e h' => exact w

theorem Af.mono {σ : Nat → SV P} {m : M P α} {h : H P} {Q Q' : Res P α → (Nat → SV P) → Prop} (w : Af eq σ m h Q)
    (hq : ∀ r σ', Q r σ' → Q' r σ') : Af eq σ m h Q' := hq _ _ w

theorem Af.peekS {σ : Nat → SV P} {s : Nat} {h : H P} {Q : Res P (SV P) → (Nat → SV P) → Prop} (hq : Q (.ok (valOf σ h s) h) σ) :
    Af eq σ (M.peekS s) h Q := hq

theorem changes_after (s : Nat) (f : α → Prg (SV P) β) : ∀ (σ : Nat → SV P) (p : Prg (SV P) α),
    (f (p.exec eq σ).1).Changes eq s (p.exec eq σ).2.2 → (p.bind f).Changes eq s σ
  | _, .ret _, h => h
  | σ, .get t k, h => changes_after s f σ (k (σ t)) h
  | σ, .peek t k, h => changes_after s f σ (k (σ t)) h
  | _, .set _ _ k, h => Or.inr (changes_after s f _ k h)

/-- The second of two operations changes `s`. -/
theorem changes_next {σ : Nat → SV P} {s : Nat} {m : M P α} {f : α → M P β} {h : H P}
    (w : Af eq σ m h (fun r σ' => match r with | .ok a h' => (f a h').Changes eq s σ' | .err _ _ => False)) :
    (M.bind m f h).Changes eq s σ := by
  unfold M.bind
  apply changes_after
  unfold Af at w
  revert w
  generalize (m h).exec eq σ = x
  obtain ⟨r, l, σ'⟩ := x
  intro w
  cases r with
  | ok a h' => exact w
  | err e h' => exact w.elim

theorem changes_first {σ : Nat → SV P} {s : Nat} {m : M P α} {f : α → M P β} {h : H P} (w : (m h).Changes eq s σ) :
    (M.bind m f h).Changes eq s σ := Prg.Changes.bind _ _ _ _ _ w
end af

section writes
variable {eq : Nat → SV P → SV P → Bool} (hE : ∀ s a b, eq s a b = true → a = b) (E : Env P)
include hE

theorem setS_changes {σ : Nat → SV P} {h : H P} {s : Nat} {v : SV P} (hs : s < h.nsrc) (hu : v ≠ .unset) (hv : valOf σ h s ≠ v) :
    (M.setS s v h).Changes eq s σ := by
  unfold M.setS
  simp only [Prg.Changes]
  rw [ite_eq_left ⟨hs, fun hc => hv hc.2⟩]
  refine Or.inl ⟨rfl, ?_⟩
  cases hq : eq s v (σ s) with
  | false => rfl
  | true =>
    exfalso
    have := hE _ _ _ hq
    apply hv
    unfold valOf M.resolve
    cases hσ : σ s with
    | unset => rw [hσ] at this; exact absurd this hu
    | _ => rw [this, hσ]

theorem bumpVersion_changes {σ : Nat → SV P} {h : H P} {r : PR P} (hr : r.version < h.nsrc) :
    (bumpVersion r h).Changes eq r.version σ := by
  unfold bumpVersion
  simp only [M.bind_eq]
  refine changes_next ?_
  change (M.setS r.version (bumpV (valOf σ h r.version)) h).Changes eq r.version σ
  refine setS_changes hE hr (by unfold bumpV; split <;> simp) (fun hc => ?_)
  exact (bumpV_ne _).mp hc

omit hE in
theorem setS_af {σ : Nat → SV P} {h : H P} {s : Nat} {v : SV P} {Q : Res P Unit → (Nat → SV P) → Prop}
    (hq : ∀ σ', (∀ t, t ≠ s → σ' t = σ t) → Q (.ok () h) σ') : Af eq σ (M.setS s v) h Q := by
  unfold Af M.setS
  simp only [Prg.exec]
  split
  · simp only [Prg.exec]
    refine hq _ (fun t ht => ?_)
    split
    · rfl
    · unfold fset; rw [ite_eq_right ht]
  · exact hq _ (fun _ _ => rfl)

/-- What the writes of a proxy keep of the memory: the record of the proxy `i` but for new sources, the
  objects, and the numbers of the sources. -/
structure Kept (i : Nat) (r : PR P) (h h' : H P) : Prop where
  prx : ∃ l, prxAt h' i = some { r with sources := r.sources ++ l }
  objs : h'.objs = h.objs
  nsrc : h.nsrc ≤ h'.nsrc
  inits : ∃ l, h'.inits = h.inits ++ l ∧ ∀ q ∈ l, h.nsrc ≤ q.1

omit hE in
theorem Kept.refl {i : Nat} {r : PR P} {h : H P} (hr : prxAt h i = some r) : Kept i r h h :=
  ⟨⟨[], by rw [hr]; simp⟩, rfl, Nat.le_refl _, [], by simp, by simp⟩

omit hE in
theorem createProp_kept {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (k : PKey) (v : SV P) :
    ∃ h', createProp i k v h = .ret (.ok h.nsrc h') ∧ prxAt h' i = some { r with sources := r.sources ++ [(k, h.nsrc)] } ∧
      h'.objs = h.objs ∧ h'.nsrc = h.nsrc + 1 ∧ h'.inits = h.inits ++ [(h.nsrc, v)] := by
  have hr' : h.prx[i]? = some r := hr
  refine ⟨{ h with nsrc := h.nsrc + 1, inits := h.inits ++ [(h.nsrc, v)], owned := if ownAs h r.born then h.owned ++ [h.nsrc] else h.owned, prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } }, ?_, ?_, rfl, rfl, rfl⟩
  · simp [createProp, hr, M.bind, M.newSrc, addSource, prxAt, hr', M.pure, Prg.bind]
  · unfold prxAt; dsimp only; rw [prxAt_lset hr, ite_eq_left rfl]

omit hE in
theorem proxify_kept {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (v : XJ P) :
    ∃ y h', proxify E v h = .ret (.ok y h') ∧ prxAt h' i = some r ∧ Kept i r h h' := by
  have triv : ∃ y h', (M.pure v h : Prg (SV P) (Res P (XJ P))) = .ret (.ok y h') ∧ prxAt h' i = some r ∧ Kept i r h h' := ⟨v, h, rfl, hr, Kept.refl hr⟩
  have app : ∀ (h' : H P) q, h'.prx = h.prx ++ [q] → prxAt h' i = some r := fun h' q hq => by
    have hr' : h.prx[i]? = some r := hr
    unfold prxAt
    rw [hq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr').1]; exact hr'
  have fin : ∀ (h' : H P) q l, h'.prx = h.prx ++ [q] → h'.objs = h.objs → h.nsrc ≤ h'.nsrc → h'.inits = h.inits ++ l → (∀ q ∈ l, h.nsrc ≤ q.1) →
      prxAt h' i = some r ∧ Kept i r h h' := fun h' q l h1 h2 h3 h4 h5 =>
    ⟨app h' q h1, ⟨[], by rw [List.append_nil]; exact app h' q h1⟩, h2, h3, l, h4, h5⟩
  have mk : ∀ own arr, ∃ y h', mkProxyO E own v arr h = .ret (.ok y h') ∧ prxAt h' i = some r ∧ Kept i r h h' := by
    intro own arr
    cases arr with
    | false =>
      refine ⟨_, _, by simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
      exact fin _ _ [_] rfl rfl (Nat.le_succ _) rfl (by simp)
    | true =>
      refine ⟨_, _, by simp only [mkProxyO, M.bind_eq, M.pure_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
      exact fin _ _ [_, _] rfl rfl (by dsimp only; omega) (by simp only [List.append_assoc]; rfl) (by simp)
  unfold proxify proxifyO
  split
  · exact triv
  · split
    · exact mk _ false
    · exact mk _ true
    · exact triv

omit hE in
theorem Kept.trans {i : Nat} {r : PR P} {h h1 h2 : H P} {l : List (PKey × Nat)} (a : Kept i r h h1)
    (b : Kept i { r with sources := r.sources ++ l } h1 h2) : Kept i r h h2 := by
  obtain ⟨⟨l1, p1⟩, o1, n1, i1, q1, q2⟩ := a
  obtain ⟨⟨l2, p2⟩, o2, n2, i2, q3, q4⟩ := b
  refine ⟨⟨l ++ l2, by rw [p2]; simp only [List.append_assoc]⟩, o2.trans o1, Nat.le_trans n1 n2, i1 ++ i2, by rw [q3, q1, List.append_assoc], fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact q2 q hq
  · exact Nat.le_trans n1 (q4 q hq)

omit hE in
theorem extendLen_af {σ : Nat → SV P} {h : H P} {r : PR P} {k : PKey} {Q : Res P Unit → (Nat → SV P) → Prop}
    (hq : ∀ σ', Q (.ok () h) σ') : Af eq σ (extendLen E r k) h Q := by
  unfold extendLen
  split
  · split
    · simp only [M.bind_eq, M.pure_eq]
      refine Af.bind ?_
      change Af eq σ (if _ then _ else _) h Q
      split
      · exact setS_af (fun σ' _ => hq σ')
      · exact hq σ
    · exact hq σ
  · exact hq σ

omit hE in
theorem bind_run {α β : Type} {m : M P α} {f : α → M P β} {h h' : H P} {a : α} (e : m h = .ret (.ok a h')) : M.bind m f h = f a h' := by
  unfold M.bind; rw [e]; rfl

/-- Step 10 of sec-stateproxyset, for a property that was absent: [[Version]] changes. -/
theorem tail_add {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {l : List (PKey × Nat)} {k : PKey}
    (hr : prxAt h i = some { r with sources := r.sources ++ l }) (hlt : r.version < h.nsrc) :
    (M.bind (M.getH : M P (H P)) (fun h => match prxAt h i with
      | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
      | none => Pure.pure ()) h).Changes eq r.version σ := by
  rw [bind_run (a := h) (h' := h) rfl]
  simp only [hr]
  exact changes_next (extendLen_af E (fun σ' => bumpVersion_changes hE (r := { r with sources := r.sources ++ l }) hlt))

/-- **Adding a property changes [[Version]] (step 10 of sec-stateproxyset).** -/
theorem add_changes {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {k : PKey} {x : XJ P} (hr : prxAt h i = some r)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hlt : r.version < h.nsrc)
    (habs : match srcOf r.sources k with
      | some s => valOf σ h s = .missing ∧ ∀ g f e c, tGop E h.objs r.target k ≠ some (.acc g (some f) e c)
      | none => tGop E h.objs r.target k = none ∧ inhIgnored E h.objs r.target k = false) :
    (pset E i k x h).Changes eq r.version σ := by
  unfold pset
  simp only [hr, M.bind_eq]
  rw [bind_run (checkMutation_ok h r.version hrx), bind_run (a := h) (h' := h) rfl]
  simp only [hk, ↓reduceIte]
  unfold psetTail
  cases hs : srcOf r.sources k with
  | none =>
    simp only [hs] at habs
    obtain ⟨h1, h2⟩ := habs
    obtain ⟨h', e1, e2, e3, e4, e5⟩ := createProp_kept hr k (.js .undef)
    obtain ⟨y, h'', e6, e7, e8⟩ := proxify_kept E e2 x
    simp only [M.bind_eq, h1, h2, Option.isSome_none, Bool.or_self]
    rw [bind_run (a := h) (h' := h) rfl]
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
    rw [bind_run e1, bind_run e6]
    refine changes_next (setS_af (fun σ' _ => ?_))
    dsimp only
    rw [bind_run (a := false) (h' := h'') rfl, bind_run (a := h'') (h' := h'') rfl]
    have ho : h''.objs = h.objs := e8.objs.trans e3
    have hn : r.version < h''.nsrc := by have := e8.nsrc; rw [e4] at this; omega
    simp only [ho, h1]
    exact tail_add hE E e7 hn
  | some s =>
    simp only [hs] at habs
    obtain ⟨h1, h2⟩ := habs
    obtain ⟨y, h'', e6, e7, e8⟩ := proxify_kept E hr x
    simp only [M.bind_eq]
    refine changes_next ?_
    change (M.bind (proxify E x) _ h).Changes eq r.version σ
    rw [bind_run e6]
    refine changes_next (setS_af (fun σ' _ => ?_))
    dsimp only
    have hv : decide (M.resolve h s (σ s) ≠ .missing) = false := by unfold valOf at h1; simp [h1]
    rw [hv, bind_run (a := false) (h' := h'') rfl, bind_run (a := h'') (h' := h'') rfl]
    have fin := tail_add hE E (r := r) (l := []) (k := k) (σ := σ') (by rw [List.append_nil]; exact e7) (Nat.lt_of_lt_of_le hlt e8.nsrc)
    simp only [e8.objs, Bool.not_false, ↓reduceIte]
    exact fin

/-- **An assignment of another value changes the source of the property** (steps 6.b and 7 of
  sec-stateproxyset). -/
theorem set_prop_changes {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {k : PKey} {x : XJ P} {s : Nat} (hr : prxAt h i = some r)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hs : srcOf r.sources k = some s) (hlt : s < h.nsrc)
    (hne : ∀ y h1, proxify E x h = .ret (.ok y h1) → valOf σ h1 s ≠ .js y) :
    (pset E i k x h).Changes eq s σ := by
  obtain ⟨y, h'', e6, e7, e8⟩ := proxify_kept E hr x
  unfold pset
  simp only [hr, M.bind_eq]
  rw [bind_run (checkMutation_ok h r.version hrx), bind_run (a := h) (h' := h) rfl]
  simp only [hk, ↓reduceIte]
  unfold psetTail
  simp only [hs, M.bind_eq]
  refine changes_next ?_
  change (M.bind (proxify E x) _ h).Changes eq s σ
  rw [bind_run e6]
  exact changes_first (setS_changes hE (Nat.lt_of_lt_of_le hlt e8.nsrc) (by simp) (hne y h'' e6))

/-- **Deleting a property changes [[Version]]** (sec-stateproxydelete). -/
theorem delete_changes {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {k : PKey} (hr : prxAt h i = some r)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hlt : r.version < h.nsrc)
    (hp : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true) :
    (pdelete E i k h).Changes eq r.version σ := by
  unfold pdelete
  simp only [hr, M.bind_eq]
  rw [bind_run (checkMutation_ok h r.version hrx)]
  cases hs : srcOf r.sources k with
  | none =>
    simp only [hs, Option.isSome_none, Bool.false_eq_true, false_or] at hp
    obtain ⟨h', e1, e2, e3, e4, e5⟩ := createProp_kept hr k .missing
    simp only
    rw [bind_run (a := h) (h' := h) rfl]
    simp only [hp, ↓reduceIte, M.bind_eq]
    rw [bind_run e1]
    exact changes_first (bumpVersion_changes hE (by rw [e4]; omega))
  | some s =>
    simp only
    exact changes_next (setS_af (fun σ' _ => changes_first (bumpVersion_changes hE hlt)))

/-! ### An assignment to `length` of an array -/

/-- The record of the proxy `i` during the truncation, with one source for each key. -/
structure Rec (i : Nat) (h : H P) (r : PR P) : Prop where
  prx : prxAt h i = some r
  srcs : ∀ q ∈ r.sources, q.2 < h.nsrc
  inj : ∀ k k' s, srcOf r.sources k = some s → srcOf r.sources k' = some s → k = k'

/-- One step of the truncation (step 5.g of sec-stateproxyset) leaves the other keys as they are. -/
def TruncPost (i : Nat) (h : H P) (r : PR P) (σ : Nat → SV P) (ok : PKey → Prop) (res : Res P Bool) (σ' : Nat → SV P) : Prop :=
  ∃ b h' r', res = .ok b h' ∧ Rec i h' r' ∧ r'.version = r.version ∧ h.nsrc ≤ h'.nsrc ∧
    ∀ k s, ok k → srcOf r.sources k = some s → srcOf r'.sources k = some s ∧ valOf σ' h' s = valOf σ h s

omit hE in
theorem truncOne_af {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} (hr : Rec i h r) (n : Nat) :
    Af eq σ (truncOne E i n) h (TruncPost i h r σ (fun k => k ≠ .idx n)) := by
  have run : ∀ {m : M P Bool}, truncOne E i n h = m h → Af eq σ m h (TruncPost i h r σ (fun k => k ≠ .idx n)) →
      Af eq σ (truncOne E i n) h (TruncPost i h r σ (fun k => k ≠ .idx n)) := fun he w => by
    unfold Af at w ⊢; rw [he]; exact w
  cases hs : srcOf r.sources (.idx n) with
  | some s =>
    refine run (m := M.bind (M.peekS s) (fun v => M.bind (M.setS s .missing) (fun _ => M.pure (decide (v ≠ .missing))))) (by simp only [truncOne, hr.prx, hs]) ?_
    refine Af.bind (Af.peekS ?_)
    dsimp only
    refine Af.bind (setS_af (fun σ' hσ => ⟨_, h, r, rfl, hr, rfl, Nat.le_refl _, fun k s' hk hs' => ⟨hs', ?_⟩⟩))
    have : s' ≠ s := fun e => by subst e; exact hk (hr.inj _ _ _ hs' hs)
    unfold valOf; change M.resolve h s' (σ' s') = _; rw [hσ s' this]
  | none =>
    by_cases hh : tHas E h.objs r.target (.idx n) = true
    · refine run (m := M.bind (createProp i (.idx n) .missing) (fun _ => M.pure true)) (by simp only [truncOne, hr.prx, hs, hh, ↓reduceIte]) ?_
      obtain ⟨h', e1, e2, e3, e4, e5⟩ := createProp_kept hr.prx (.idx n) .missing
      unfold Af
      rw [bind_run e1]
      refine ⟨true, h', _, rfl, ⟨e2, fun q hq => ?_, fun k k' s h1 h2 => ?_⟩, rfl, by omega, fun k s _ hs' => ⟨by simp only [srcOf_app, hs'], ?_⟩⟩
      · rw [e4]
        rcases List.mem_append.mp hq with hq | hq
        · exact Nat.lt_succ_of_lt (hr.srcs q hq)
        · simp only [List.mem_singleton] at hq; subst hq; exact Nat.lt_succ_self _
      · simp only [srcOf_app, srcOf] at h1 h2
        cases c1 : srcOf r.sources k with
        | some a =>
          simp only [c1] at h1; cases h1
          have la := hr.srcs _ (srcOf_mem' _ _ _ c1)
          cases c2 : srcOf r.sources k' with
          | some b => simp only [c2] at h2; cases h2; exact hr.inj _ _ _ c1 c2
          | none => simp only [c2] at h2; split at h2 <;> cases h2; exact absurd la (Nat.lt_irrefl _)
        | none =>
          simp only [c1] at h1
          split at h1 <;> cases h1
          cases c2 : srcOf r.sources k' with
          | some b => simp only [c2] at h2; cases h2; exact absurd (hr.srcs _ (srcOf_mem' _ _ _ c2)) (Nat.lt_irrefl _)
          | none => simp only [c2] at h2; split at h2 <;> cases h2; simp_all
      · exact valOf_append (σ := σ) (h := h) (l := [(h.nsrc, .missing)]) (by simp) (hr.srcs _ (srcOf_mem' _ _ _ hs')) e5
    · refine run (m := M.pure false) (by simp only [truncOne, hr.prx, hs, hh, Bool.false_eq_true, ↓reduceIte]) ?_
      exact ⟨false, h, r, rfl, hr, rfl, Nat.le_refl _, fun k s _ hs' => ⟨hs', rfl⟩⟩

omit hE in
theorem truncate_af {i : Nat} : ∀ (ns : List Nat) {σ : Nat → SV P} {h : H P} {r : PR P}, Rec i h r →
    Af eq σ (truncate E i ns) h (TruncPost i h r σ (fun k => k = PKey.length))
  | [], _, h, r, hr => ⟨false, h, r, rfl, hr, rfl, Nat.le_refl _, fun _ _ _ hs => ⟨hs, rfl⟩⟩
  | n :: ns, σ, h, r, hr => by
    unfold truncate
    simp only [M.bind_eq, M.pure_eq]
    refine Af.bind ((truncOne_af E hr n).mono ?_)
    rintro _ σ1 ⟨b, h', r', rfl, hr', v1, n1, p1⟩
    refine Af.bind ((truncate_af ns hr').mono ?_)
    rintro _ σ2 ⟨b', h'', r'', rfl, hr'', v2, n2, p2⟩
    refine ⟨b || b', h'', r'', rfl, hr'', v2.trans v1, Nat.le_trans n1 n2, fun k s hk hs => ?_⟩
    obtain ⟨a1, a2⟩ := p1 k s (by rw [hk]; simp [PKey.length]) hs
    obtain ⟨a3, a4⟩ := p2 k s hk a1
    exact ⟨a3, a4.trans a2⟩

/-- **An assignment of another number to `length` changes the source of `length`, or [[Version]] when it
  removes an element** (steps 5 to 7 of sec-stateproxyset). -/
theorem length_changes {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {p : P} {ls : Nat} (hr : Rec i h r)
    (hrx : h.rx = none ∨ h.rx = some .effect) (harr : r.isArray = true) (hlt : r.version < h.nsrc)
    (hp : E.O.numIs p (E.O.toU32 p) = true) (hs : srcOf r.sources PKey.length = some ls)
    (hne : valOf σ h ls ≠ .js (.prim (E.O.ofNat (E.O.toU32 p)))) :
    ∃ s, (s = r.version ∨ s = ls) ∧ (pset E i PKey.length (.prim p) h).Changes eq s σ := by
  unfold pset
  simp only [hr.prx, M.bind_eq]
  rw [bind_run (checkMutation_ok h r.version hrx), bind_run (a := h) (h' := h) rfl]
  simp only [harr, and_self, ↓reduceIte, hs]
  rw [bind_run (a := E.O.toU32 p) (h' := h) (by simp only [toLen, hp, ↓reduceIte]; rfl)]
  have tr := truncate_af (eq := eq) (σ := σ) E (List.range' (E.O.toU32 p) (lenOfSV E (valOf σ h ls) - E.O.toU32 p)) hr
  obtain ⟨b, h', r', e, hr', v1, n1, p1⟩ := tr
  obtain ⟨_, p2⟩ := p1 _ ls rfl hs
  have step : ∀ (s : Nat) (f : Bool → M P Unit), (f b h').Changes eq s ((truncate E i (List.range' (E.O.toU32 p) (lenOfSV E (valOf σ h ls) - E.O.toU32 p)) h).exec eq σ).2.2 →
      (M.bind (M.peekS ls) (fun l => M.bind (truncate E i (List.range' (E.O.toU32 p) (lenOfSV E l - E.O.toU32 p))) f) h).Changes eq s σ := by
    intro s f hf
    refine changes_next (Af.peekS ?_)
    dsimp only
    refine changes_next ?_
    unfold Af
    rw [e]; exact hf
  cases b with
  | true =>
    refine ⟨_, Or.inl rfl, step _ _ ?_⟩
    simp only [↓reduceIte]
    exact changes_first (bumpVersion_changes hE (Nat.lt_of_lt_of_le hlt n1))
  | false =>
    refine ⟨_, Or.inr rfl, step _ _ ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold psetTail
    simp only [hs, M.bind_eq]
    refine changes_next (Af.peekS ?_)
    dsimp only
    rw [bind_run (a := XJ.prim (E.O.ofNat (E.O.toU32 p))) (h' := h') (by simp only [proxify, proxifyO, isStateProxy, kindOf, Bool.false_eq_true, ↓reduceIte, M.pure])]
    exact changes_first (setS_changes hE (Nat.lt_of_lt_of_le (hr.srcs _ (srcOf_mem' _ _ _ hs)) n1) (by simp) (by rw [p2]; exact hne))

/-! ### The operations that change the properties of a proxy -/

/-- The operation `m` changes an own String property of the object `w`, a state proxy whose record is `r` in
  the memory `h`:
  * `set`: it assigns to a property (not `length` of an array) a value that CreateStateProxy turns into
    another value than the current one;
  * `add`: it assigns to a key that is absent, and that no accessor or read-only property on the
    prototype chain intercepts;
  * `delete`: it deletes a property;
  * `length`: it assigns to `length` of an array another number than the current one, larger or
    smaller. -/
inductive Alters (σ : Nat → SV P) (h : H P) (w : XJ P) (r : PR P) : M P Unit → Prop
  | set {k : PKey} {x : XJ P} {s : Nat} : ¬ (r.isArray = true ∧ k = PKey.length) → OwnKey E σ h r k → srcOf r.sources k = some s →
      s < h.nsrc → (∀ y h1, proxify E x h = .ret (.ok y h1) → valOf σ h1 s ≠ .js y) → Alters σ h w r (vSet E w k x)
  | add {k : PKey} {x : XJ P} : ¬ (r.isArray = true ∧ k = PKey.length) →
      (match srcOf r.sources k with
        | some s => valOf σ h s = .missing ∧ ∀ g f e c, tGop E h.objs r.target k ≠ some (.acc g (some f) e c)
        | none => tGop E h.objs r.target k = none ∧ inhIgnored E h.objs r.target k = false) → Alters σ h w r (vSet E w k x)
  | delete {k : PKey} : ((srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true) → Alters σ h w r (vDelete E w k)
  | length {p : P} {ls : Nat} : r.isArray = true → E.O.numIs p (E.O.toU32 p) = true → srcOf r.sources PKey.length = some ls →
      OwnKey E σ h r PKey.length → (∀ q ∈ r.sources, q.2 < h.nsrc) →
      (∀ k k' s, srcOf r.sources k = some s → srcOf r.sources k' = some s → k = k') →
      valOf σ h ls ≠ .js (.prim (E.O.ofNat (E.O.toU32 p))) → Alters σ h w r (vSet E w PKey.length (.prim p))

/-- **A change of the properties of a proxy changes the source of one of them, or its [[Version]].** -/
theorem alters_changes {σ : Nat → SV P} {h : H P} {w : XJ P} {i : Nat} {r : PR P} {m : M P Unit} (hw : proxyOf E w = some i)
    (hr : prxAt h i = some r) (hrx : h.rx = none ∨ h.rx = some .effect) (hlt : r.version < h.nsrc) (ha : Alters E σ h w r m) :
    ∃ s, (s = r.version ∨ ∃ k, OwnKey E σ h r k ∧ srcOf r.sources k = some s) ∧ (m h).Changes eq s σ := by
  cases ha with
  | set h1 h2 h3 h4 h5 =>
    refine ⟨_, Or.inr ⟨_, h2, h3⟩, ?_⟩
    simp only [vSet, hw, proxySet, M.bind_eq]
    exact changes_first (set_prop_changes hE E hr hrx h1 h3 h4 h5)
  | add h1 h2 =>
    refine ⟨_, Or.inl rfl, ?_⟩
    simp only [vSet, hw, proxySet, M.bind_eq]
    exact changes_first (add_changes hE E hr hrx h1 hlt h2)
  | delete h1 =>
    refine ⟨_, Or.inl rfl, ?_⟩
    simp only [vDelete, hw]
    exact delete_changes hE E hr hrx hlt h1
  | length h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨s, a1, a2⟩ := length_changes hE E ⟨hr, h5, h6⟩ hrx h1 hlt h2 h3 h7
    refine ⟨s, a1.imp id (fun e => ⟨_, h4, by rw [e]; exact h3⟩), ?_⟩
    simp only [vSet, hw, proxySet, M.bind_eq]
    exact changes_first a2

end writes

end SvelteReactivity.Pkg14ElementDirectives06
