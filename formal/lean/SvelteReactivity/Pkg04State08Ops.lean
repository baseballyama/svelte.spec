/-
  Annex D.1, package 04-state-08: what the writes of a state proxy do as a whole.

  * `Slot`: the memory after a write of the property `k` of the proxy `i`, whose source is `s`; `Wrote`: with the values after an
    assignment or a definition; `Gone`: after a deletion.
  * `set_does`, `define_does`, `delete_does`: for every value, with or without a source, and which sources the run may
    write: the source of the property (possibly new) and, only when a property is added or deleted, [[Version]] and the `length`
    of an array.

  Clause references: sec-stateproxyset, sec-inheritedwriteignored, sec-stateproxydefineownproperty, sec-stateproxydelete.
-/
import SvelteReactivity.Pkg04State08Reads

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Mono mono_changes changes_or_same srcOf_append srcOf_append_some addSrc_at)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### The property before the write -/

/-- Whether the proxy has the property `k` as its own (sec-stateproxyownkeys): its source does not hold `~missing~`, or it has no
  source and the target has it. -/
def had (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) : Bool :=
  match srcOf r.sources k with
  | some s => decide (cur h σ s ≠ .missing)
  | none => (tGop E h.objs r.target k).isSome

/-- An assignment of the property stores the value (steps 6.a and 7 of sec-stateproxyset): it has a source; or the target has
  it as a writable data property; or the target does not have it, and an ordinary object would create it. -/
def Settable (E : Env P) (h : H P) (r : PR P) (k : PKey) : Prop :=
  (srcOf r.sources k).isSome = true ∨ tracked E h.objs r.target k = true ∨
    (tGop E h.objs r.target k = none ∧ inhIgnored E h.objs r.target k = false)

/-- The target does not have the property as an accessor with a setter. -/
def NoSetter (E : Env P) (h : H P) (r : PR P) (k : PKey) : Prop := ∀ g f e c, tGop E h.objs r.target k ≠ some (.acc g (some f) e c)

theorem hasOwn_eq {h : H P} {r : PR P} {k : PKey} (hs : srcOf r.sources k = none) (hk : Settable E h r k) :
    hasOwn E h r k = (tGop E h.objs r.target k).isSome ∧ (!hasOwn E h r k || tracked E h.objs r.target k) = true := by
  rcases hk with h1 | h1 | ⟨h1, h2⟩
  · rw [hs] at h1; cases h1
  · obtain ⟨v, e, c, hd⟩ := tracked_data h1
    simp [hasOwn, hd, h1]
  · simp [hasOwn, h1, h2]

theorem callSetter_none {h : H P} {r : PR P} {k : PKey} (hn : NoSetter E h r k) (i : Nat) (v : XJ P) : callSetter E i r k v h.objs = M.pure () := by
  unfold callSetter
  split
  · rename_i f _ _ hd; exact absurd hd (hn _ _ _ _)
  · rfl

/-! ### The memory after a write -/

/-- The memory after a write of the property `k`: its source is `s`, and nothing else that existed is changed. -/
structure Slot (E : Env P) (h : H P) (i : Nat) (r : PR P) (k : PKey) (s : Nat) (h' : H P) : Prop where
  rec_ : prxAt h' i = some { r with sources := addKey r.sources k s }
  src : srcOf r.sources k = some s ∨ (srcOf r.sources k = none ∧ s = h.nsrc)
  others : ∀ j r', j ≠ i → prxAt h j = some r' → prxAt h' j = some r'
  objs : h'.objs = h.objs
  rx : h'.rx = h.rx
  untrack : h'.untrack = h.untrack
  run : h'.run = h.run
  nsrc : h.nsrc ≤ h'.nsrc
  lt : s < h'.nsrc
  inits : ∀ x, x < h.nsrc → M.initOf h'.inits x = M.initOf h.inits x
  owned : ∀ x, x < h.nsrc → (x ∈ h'.owned ↔ x ∈ h.owned)

theorem Slot.srcOf {h h' : H P} {i : Nat} {r : PR P} {k : PKey} {s : Nat} (hs : Slot E h i r k s h') : srcOf (addKey r.sources k s) k = some s := by
  rcases hs.src with h1 | ⟨h1, _⟩
  · rw [addKey_some h1]; exact h1
  · rw [addKey_none h1]; exact srcOf_append h1

theorem Stored.slot {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (hs : Stored E h σ i r k v s pv h' σ') : Slot E h i r k s h' :=
  ⟨hs.rec_, hs.src, hs.others, hs.objs, hs.rx, hs.untrack, hs.run, hs.nsrc, hs.lt, hs.inits, hs.owned⟩

/-- CheckMutation still passes for an older source after the write. -/
theorem Slot.may {h h' : H P} {i : Nat} {r : PR P} {k : PKey} {s : Nat} (hs : Slot E h i r k s h') {x : Nat} (hx : x < h.nsrc) (hw : MayWrite x h) : MayWrite x h' := by
  unfold MayWrite checkMutation at hw ⊢
  rw [hs.rx, hs.untrack]
  simp only [hs.owned x hx]
  cases hr : h.rx with
  | none => rfl
  | some q =>
    simp only [hr] at hw ⊢
    split
    · rfl
    · rename_i h1
      simp only [h1, ite_false] at hw
      split
      · rename_i h2; simp only [h2, ite_true] at hw; cases hw
      · rfl

/-- The value of an older source that keeps the value that the machine holds. -/
theorem Slot.cur {h h' : H P} {i : Nat} {r : PR P} {k : PKey} {s : Nat} (hs : Slot E h i r k s h') {σ σ' : Nat → SV P} {x : Nat} (hx : x < h.nsrc)
    (he : σ' x = σ x) : cur h' σ' x = cur h σ x := by
  unfold Pkg04State05.cur M.resolve
  rw [he]
  cases σ x <;> simp only
  exact hs.inits x hx

/-- After an assignment or a definition of the property `k` with the value `v`: its source `s` holds `pv`, which is CreateStateProxy(`v`); when the proxy
  did not have the property, [[Version]] is incremented; and the other sources are unchanged, except the `length` of an array when
  an index is added. -/
structure Wrote (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (s : Nat) (pv : XJ P) (h' : H P) (σ' : Nat → SV P) : Prop where
  slot : Slot E h i r k s h'
  holds : Holds E.O (cur h' σ' s) pv
  kept : ¬ Proxyable E h v → pv = v
  made : Proxyable E h v → ∃ n, pv = .prx n ∧ prxAt h n = none ∧ ∃ r', prxAt h' n = some r' ∧ r'.target = v ∧ (r'.isArray = true ↔ kindOf E h.objs v = some .array)
  same : had E h σ r k = true → ∀ x, x ≠ s → σ' x = σ x
  ver : had E h σ r k = false → cur h' σ' r.version = bumpV (cur h σ r.version)
  vals : ∀ x, x ≠ s → ¬ GrowSrc r k x → σ' x = σ x

/-- The sources that a write of the property `k` with the source `s` may change. -/
def Touch (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) (x : Nat) : Prop :=
  x = (srcOf r.sources k).getD h.nsrc ∨ (had E h σ r k = false ∧ GrowSrc r k x)

theorem growSrc_add {r : PR P} {k : PKey} {s x : Nat} (h : GrowSrc { r with sources := addKey r.sources k s } k x) : GrowSrc r k x := by
  rcases h with h | ⟨h1, ⟨n, rfl⟩, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, ⟨n, rfl⟩, by rw [← h3]; exact (addKey_ne (by unfold PKey.length; exact fun h => (by cases h))).symm⟩

/-- Step 10 of sec-stateproxyset after the Set of the source: the whole of the write. -/
theorem finish_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h h1 : H P} {σ σ1 : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    {k : PKey} {v pv : XJ P} {s : Nat} (hs : Stored E h σ i r k v s pv h1 σ1) :
    ∃ σ', Does eq (if had E h σ r k then M.pure () else grow E i k) h1 σ1 () h1 σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h1 σ' := by
  have hsl := hs.slot
  have hsv : s ≠ r.version := by
    rcases hs.src with h1 | ⟨_, h1⟩
    · exact Ne.symm (hk.ver_ne hr h1)
    · rw [h1]; exact Nat.ne_of_gt (hk.ver hr)
  by_cases hh : had E h σ r k = true
  · simp only [hh, ite_true]
    exact ⟨σ1, .pure _ _ _ _, hsl, hs.holds, hs.kept, hs.made, fun _ => hs.vals, fun h => absurd hh (by rw [h]; exact Bool.noConfusion), fun x hx _ => hs.vals x hx⟩
  · have hh' : had E h σ r k = false := by simpa using hh
    simp only [hh', Bool.false_eq_true, ite_false]
    have hne : StateExt.srcOf (addKey r.sources k s) .length ≠ some r.version := by
      intro h2
      by_cases hkl : PKey.length = k
      · rw [hkl, hsl.srcOf] at h2; exact hsv (Option.some.inj h2)
      · rw [addKey_ne hkl] at h2; exact hk.ver_ne hr h2 rfl
    obtain ⟨σ', d, g⟩ := grow_does (eq := eq) hEq (r := { r with sources := addKey r.sources k s }) hs.rec_
      (show r.version < h1.nsrc from Nat.lt_of_lt_of_le (hk.ver hr) hs.nsrc) hne k σ1
    have hsg : ¬ GrowSrc { r with sources := addKey r.sources k s } k s := by
      rintro (h2 | ⟨_, ⟨n, rfl⟩, h2⟩)
      · exact hsv h2
      · have hkl : PKey.length ≠ .idx n := by unfold PKey.length; exact fun h => (by cases h)
        rw [addKey_ne hkl] at h2
        rcases hs.src with h3 | ⟨_, h3⟩
        · exact hkl (hk.inj hr h2 h3)
        · exact Nat.lt_irrefl _ (by have := hk.src hr h2; rw [h3] at this; exact this)
    have hσs : σ' s = σ1 s := g.vals s (fun h => hsg (.inl h)) (fun h => hsg (.inr h))
    refine ⟨σ', d.mono (fun x hx => .inr ⟨hh', growSrc_add hx⟩), hsl, ?_, hs.kept, hs.made, fun h => absurd h hh, fun _ => ?_, fun x hx hg => ?_⟩
    · have : cur h1 σ' s = cur h1 σ1 s := by unfold Pkg04State05.cur; rw [hσs]
      rw [this]; exact hs.holds
    · rw [g.ver]
      show bumpV (cur h1 σ1 r.version) = _
      rw [hs.cur (hk.ver hr) (Ne.symm hsv)]
    · by_cases hg' : GrowSrc { r with sources := addKey r.sources k s } k x
      · exact absurd (growSrc_add hg') hg
      · exact (g.vals x (fun h => hg' (.inl h)) (fun h => hg' (.inr h))).trans (hs.vals x hx)

theorem Stored.getD {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (hs : Stored E h σ i r k v s pv h' σ') :
    s = (StateExt.srcOf r.sources k).getD h.nsrc := by
  rcases hs.src with h1 | ⟨h1, h2⟩
  · rw [h1]; rfl
  · rw [h1]; exact h2

/-- Steps 6 to 11 of StateProxySet (sec-stateproxyset), for a property that is stored and has no setter. -/
theorem setTail_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    {k : PKey} (hs : Settable E h r k) (hn : NoSetter E h r k) (v : XJ P) :
    ∃ s pv h' σ', Does eq (setTail E i r k v (hasOwn E h r k)) h σ () h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' := by
  have fin : ∀ {s pv h1 σ1}, Stored E h σ i r k v s pv h1 σ1 → ∃ σ', Does eq (M.bind M.getH (fun h0 => M.bind (callSetter E i r k v h0.objs)
      (fun _ => if had E h σ r k then M.pure () else grow E i k))) h1 σ1 () h1 σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h1 σ' := by
    intro s pv h1 σ1 hst
    obtain ⟨σ', d, w⟩ := finish_does (eq := eq) hEq hk hr hst
    refine ⟨σ', .bind (.getH _ _ _) ?_, w⟩
    rw [hst.objs, callSetter_none hn]
    exact .bind (.pure _ _ _ _) d
  cases hc : srcOf r.sources k with
  | some s =>
    obtain ⟨pv, h1, σ1, d, st⟩ := storeOld_does (eq := eq) hEq (conv_nested (E := E) r v) hk hr hc
    obtain ⟨σ', d', w⟩ := fin st
    refine ⟨s, pv, h1, σ', ?_, w⟩
    unfold setTail
    simp only [hc]
    refine .bind (d.mono (fun x hx => .inl (by rw [hx, hc]; rfl))) ?_
    have : had E h σ r k = decide (cur h σ s ≠ .missing) := by simp only [had, hc]
    rw [← this]; exact d'
  | none =>
    obtain ⟨e1, e2⟩ := hasOwn_eq hc hs
    obtain ⟨pv, h1, σ1, d, st⟩ := storeNew_does (eq := eq) hEq v hk hr hc
    obtain ⟨σ', d', w⟩ := fin st
    refine ⟨_, pv, h1, σ', ?_, w⟩
    unfold setTail
    simp only [hc]
    refine .bind (a := hasOwn E h r k) (h1 := h1) (σ1 := σ1) (.bind (.getH _ _ _) ?_) ?_
    · simp only [e2, ite_true]
      exact .bind (d.mono (fun x hx => .inl (by rw [hx, hc]; rfl))) (.pure _ _ _ _)
    · have : had E h σ r k = hasOwn E h r k := by simp only [had, hc]; exact e1.symm
      rw [← this]; exact d'

/-- **StateProxySet of a property that is stored** (sec-stateproxyset), other than the `length` of an array, for every value, with or without a source. -/
theorem set_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : Settable E h r k) (hn : NoSetter E h r k) (v : XJ P) :
    ∃ s pv h' σ', Does eq (setY E i k v) h σ () h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' := by
  obtain ⟨s, pv, h', σ', d, w⟩ := setTail_does (eq := eq) hEq hk hr hs hn v
  refine ⟨s, pv, h', σ', ?_, w⟩
  have : Does eq (M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h =>
      if r.isArray = true ∧ k = PKey.length then
        M.bind (toLen E v) (fun n => M.bind (cut E i r n) (fun _ => setTail E i r k (.prim (E.O.ofNat n)) (hasOwn E h r k)))
      else setTail E i r k v (hasOwn E h r k)))) h σ () h' σ' (Touch E h σ r k) := by
    refine .bind (.ret hw _ _) (.bind (.getH _ _ _) ?_)
    simp only [hl, ite_false]; exact d
  obtain ⟨A, e, c⟩ := this
  exact ⟨A, by simp only [setY, hr]; exact e, c⟩

/-- **Steps 3 to 9 of StateProxyDefineOwnProperty** (sec-stateproxydefineownproperty), for every value and every property, also one that
  the target has as an accessor: the same as an assignment of a property that is stored. -/
theorem defineTail_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    (hw : MayWrite r.version h) (k : PKey) (v : XJ P) :
    ∃ s pv h' σ', Does eq (defineTail E i r k v) h σ () h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' := by
  cases hc : srcOf r.sources k with
  | some s =>
    obtain ⟨pv, h1, σ1, d, st⟩ := storeOld_does (eq := eq) hEq (conv_proxify (E := E) v) hk hr hc
    obtain ⟨σ', d', w⟩ := finish_does (eq := eq) hEq hk hr st
    refine ⟨s, pv, h1, σ', ?_, w⟩
    unfold defineTail
    refine .bind (.ret hw _ _) (.bind (.getH _ _ _) ?_)
    simp only [hc]
    refine .bind (d.mono (fun x hx => .inl (by rw [hx, hc]; rfl))) ?_
    have : had E h σ r k = decide (cur h σ s ≠ .missing) := by simp only [had, hc]
    rw [← this]; exact d'
  | none =>
    obtain ⟨pv, h1, σ1, d, st⟩ := storeNew_does (eq := eq) hEq v hk hr hc
    obtain ⟨σ', d', w⟩ := finish_does (eq := eq) hEq hk hr st
    refine ⟨_, pv, h1, σ', ?_, w⟩
    unfold defineTail
    refine .bind (.ret hw _ _) (.bind (.getH _ _ _) ?_)
    simp only [hc]
    refine .bind (.bind (d.mono (fun x hx => .inl (by rw [hx, hc]; rfl))) (.pure _ _ _ _)) ?_
    have : had E h σ r k = (tGop E h.objs r.target k).isSome := by simp only [had, hc]
    rw [← this]; exact d'

/-! ### Deletion -/

/-- After a deletion of the property `k`: its source `s` holds `~missing~`, [[Version]] is incremented, and nothing else is changed. -/
structure Gone (E : Env P) (h : H P) (σ : Nat → SV P) (i : Nat) (r : PR P) (k : PKey) (s : Nat) (h' : H P) (σ' : Nat → SV P) : Prop where
  slot : Slot E h i r k s h'
  gone : cur h' σ' s = .missing
  ver : cur h' σ' r.version = bumpV (cur h σ r.version)
  vals : ∀ x, x ≠ s → x ≠ r.version → σ' x = σ x

/-- The steps of StateProxyDelete (sec-stateproxydelete), without the invariant of the Proxy object. -/
def delTail (E : Env P) (i : Nat) (r : PR P) (k : PKey) : M P Unit :=
  match srcOf r.sources k with
  | none => M.bind M.getH (fun h => if tHas E h.objs r.target k then M.bind (createProp i k .missing) (fun _ => bumpVersion r) else M.pure ())
  | some s => M.bind (M.setS s .missing) (fun _ => bumpVersion r)

theorem pdelete_eq {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (k : PKey) : pdelete E i k h =
    M.bind (checkMutation r.version) (fun _ => M.bind (delTail E i r k) (fun _ => M.bind M.getH (fun h => verify (E.inv.del (tExt E r.target) (tGop E h.objs r.target k))))) h := by
  unfold pdelete delTail
  simp only [hr, M.bind_eq, M.pure_eq]
  congr 1
  funext _ h1
  cases srcOf r.sources k with
  | none =>
    dsimp only
    rw [bind_assoc]
    congr 1
    funext h2 h3
    split
    · rw [bind_assoc]; rfl
    · rfl
  | some s => dsimp only; rw [bind_assoc]; rfl

/-- **StateProxyDelete** (sec-stateproxydelete) of a property that has a source or that the target has, also by inheritance. -/
theorem delete_does (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    {k : PKey} (hs : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true) :
    ∃ s h' σ', Does eq (delTail E i r k) h σ () h' σ' (fun x => x = (srcOf r.sources k).getD h.nsrc ∨ x = r.version) ∧ Gone E h σ i r k s h' σ' := by
  cases hc : srcOf r.sources k with
  | some s =>
    have hl := hk.src hr hc
    have hsv := hk.ver_ne hr hc
    have h1 : ∃ σ1, Does eq (M.setS s .missing) h σ () h σ1 (· = s) ∧ cur h σ1 s = .missing ∧ ∀ x, x ≠ s → σ1 x = σ x := by
      by_cases hm : cur h σ s = .missing
      · have h2 : ∀ x, x = s → (M.setS s .missing h : Prg (SV P) (Res P Unit)).exec eq σ = (.ok () h, ((M.setS s .missing h).exec eq σ).2.1, σ) := by
          intro x _
          refine Prod.ext (Rows46Fin.setS_res eq σ h s _) (Prod.ext rfl ?_)
          unfold M.setS
          simp only [Prg.exec]
          split
          · rename_i h3
            have h4 : eq s .missing (σ s) = true := by
              rw [hEq]
              cases hx : σ s with
              | unset => exact absurd ⟨hx, by rw [← hm]; rfl⟩ h3.2
              | _ => simp [cur, M.resolve, hx] at hm <;> rfl
            simp [h4, Prg.exec]
          · rfl
        exact ⟨σ, ⟨_, h2 s rfl, fun x hx => Rows46Fin.setS_written eq σ h s _ x hx⟩, hm, fun _ _ => rfl⟩
      · have h3 : s < h.nsrc ∧ ¬ (σ s = .unset ∧ M.resolve h s (σ s) = .missing) := ⟨hl, fun h4 => hm h4.2⟩
        have h4 : eq s .missing (σ s) = false := by
          rw [hEq]
          cases hx : σ s with
          | missing => exact absurd (by simp [cur, M.resolve, hx]) hm
          | _ => rfl
        refine ⟨fset σ s .missing, ⟨[.peek s, .set s .missing], ?_, fun x hx => by simpa [Prg.Act.written] using hx⟩, by simp [cur, M.resolve], fun x hx => fset_ne _ _ hx⟩
        simp only [M.setS, Prg.exec, h3, not_false_eq_true, and_self, ite_true, h4, Bool.false_eq_true, ite_false]
    obtain ⟨σ1, d1, d2, d3⟩ := h1
    obtain ⟨σ2, e1, e2, e3⟩ := bumpVersion_does (eq := eq) hEq r h σ1 (hk.ver hr)
    refine ⟨s, h, σ2, ?_, ⟨⟨by rw [addKey_some hc]; exact hr, .inl hc, fun _ _ _ h => h, rfl, rfl, rfl, rfl, Nat.le_refl _, hl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩, ?_, ?_, ?_⟩⟩
    · unfold delTail
      simp only [hc]
      exact .bind (d1.mono (fun x hx => .inl hx)) (e1.mono (fun x hx => .inr hx))
    · unfold Pkg04State05.cur at d2 ⊢; rw [e3 s (Ne.symm hsv)]; exact d2
    · rw [e2]; unfold Pkg04State05.cur; rw [d3 _ hsv]
    · exact fun x hx hv => (e3 x hv).trans (d3 x hx)
  | none =>
    have ht : tHas E h.objs r.target k = true := by simpa [hc] using hs
    obtain ⟨h1, e1, hm⟩ := createProp_made (P := P) k .missing hr
    have hlt : ∀ {x}, x < h.nsrc → x < h1.nsrc := fun hx => by rw [hm.nsrc]; exact Nat.lt_succ_of_lt hx
    have hsv : h.nsrc ≠ r.version := Nat.ne_of_gt (hk.ver hr)
    obtain ⟨σ2, f1, f2, f3⟩ := bumpVersion_does (eq := eq) hEq r h1 σ (hlt (hk.ver hr))
    refine ⟨h.nsrc, h1, σ2, ?_, ⟨⟨by rw [addKey_none hc]; exact hm.rec_, .inr ⟨hc, rfl⟩, fun j r' hj hr' => by rw [hm.others j hj]; exact hr', hm.objs, hm.rx, hm.untrack, hm.run,
      by rw [hm.nsrc]; exact Nat.le_succ _, by rw [hm.nsrc]; exact Nat.lt_succ_self _,
      fun x hx => by rw [hm.inits]; exact Pkg04State05.initOf_append x h.nsrc hx _ _ (by simp), fun x hx => ?_⟩, ?_, ?_, ?_⟩⟩
    · unfold delTail
      simp only [hc]
      refine .bind (.getH _ _ _) ?_
      simp only [ht, ite_true]
      exact .bind (.ret e1 _ _) (f1.mono (fun x hx => .inr hx))
    · rw [hm.owned]; split
      · simp; omega
      · exact Iff.rfl
    · have := hm.new hk.fresh
      unfold Pkg04State05.cur at this ⊢; rw [f3 _ hsv]; exact this
    · rw [f2]; rw [hm.cur σ (hk.ver hr)]
    · exact fun x hx hv => f3 x hv

/-- A deletion of a property that neither the proxy nor any object of the prototype chain of the target has does nothing. -/
theorem delete_absent {h : H P} {i : Nat} {r : PR P} {k : PKey} (hs : srcOf r.sources k = none) (ht : tHas E h.objs r.target k = false) :
    delTail E i r k h = .ret (.ok () h) := by
  unfold delTail
  simp only [hs, M.bind, M.getH, Prg.bind, ht, Bool.false_eq_true, ite_false]
  rfl

/-! ### The invariant after the trap -/

/-- The check of an invariant after a run that completes: the memory and the values are those of the run, and the result is a `TypeError`
  when it fails. -/
theorem Does.verified {m : M P Unit} {h h' : H P} {σ σ' : Nat → SV P} {W : Nat → Prop} (hd : Does eq m h σ () h' σ' W) (b : H P → Bool) :
    ∃ A, (M.bind m (fun _ => M.bind M.getH (fun h => verify (b h))) h).exec eq σ = (if b h' = true then .ok () h' else .err .typeError h', A, σ') ∧
      ∀ x ∈ Prg.Act.written A, W x := by
  obtain ⟨A, e, w⟩ := hd
  refine ⟨A ++ [], ?_, fun x hx => w x (by simpa using hx)⟩
  rw [bind_ok e]
  show ((((verify (b h') : M P Unit) h').exec eq σ').1, A ++ ((verify (b h') h').exec eq σ').2.1, ((verify (b h') h').exec eq σ').2.2) = _
  unfold verify
  split <;> rfl

end SvelteReactivity.Pkg04State08
