/-
  Annex D.1, package 04-state-06: which state a run owns, and which programs CheckMutation never stops
  (sec-reactivity-owned-sources, sec-checkmutation).

  * `OwnInv`, `OwnOp`, `own_evalT`: during a run, the [[Version]] of a state proxy is an owned source if and only
    if the run created the proxy, whatever the program does: nested evaluations of deriveds, calls, reads that
    create the proxy of a nested object as if by the reaction that created its parent.
  * `Free`, `Quietly`, `quiet_evalT`: from a memory in which CheckMutation passes for every source (outside
    reactions, in an effect, inside `untrack` except in an eager effect), no program ends with
    `state_unsafe_mutation`, except by the evaluation of a derived that it creates in runes mode.
  * `op_evalT`: every program keeps the run and keeps the memory fresh.

  Clause references: sec-state-unsafe-mutation, sec-createsource, sec-createpropertysource, sec-untrack,
  sec-updatereaction.
-/
import SvelteReactivity.Pkg04State06Ops
import SvelteReactivity.Pkg04State05Programs

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type}

/-! ### Numbers of runs -/

theorem le_maxBorn : ∀ (l : List (PR P)) (i : Nat) (r : PR P), l[i]? = some r → r.born ≤ maxBorn l
  | [], _, _, h => by simp at h
  | a :: l, 0, r, h => by simp at h; subst h; exact Nat.le_max_left _ _
  | a :: l, i + 1, r, h => Nat.le_trans (le_maxBorn l i r (by simpa using h)) (Nat.le_max_right _ _)

/-- The number of a new run is not that of the run that created any proxy that exists. -/
theorem born_lt_newRun {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) : r.born < newRun h := by
  have := le_maxBorn h.prx i r hr
  unfold newRun; omega

theorem run_lt_newRun (h : H P) : h.run < newRun h := by unfold newRun; omega

variable [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool} {A : Option Mode → Prop}

/-! ### The run and the fresh sources -/

theorem sameRun_nested {k : RK} {h h' : H P} (hs : SameRun (beginRun k h) h') : SameRun h (backTo h h') :=
  ⟨rfl, rfl, rfl, fun _ hs => hs, hs.ver, hs.nsrc, fun _ hs => .inl hs⟩

theorem op_inRun {α : Type} (k : RK) {m : M P α} (hm : Op m) : Op (inRun k m) := by
  refine ⟨fun h => ?_, fun eq σ h hf => ?_⟩
  · unfold inRun
    refine Prg.All.bind (fun r hr => ?_) _ (hm.keeps (beginRun k h))
    cases r with
    | ok a h' => exact sameRun_nested hr
    | err e h' => exact sameRun_nested hr
  · have h1 := hm.fresh eq σ (beginRun k h) ⟨hf.unset, hf.inits, fun s hs => absurd hs List.not_mem_nil, hf.pos⟩
    have h2 := Prg.All.exec eq σ _ (hm.keeps (beginRun k h))
    unfold inRun
    rw [Prg.exec_bind]
    revert h1 h2
    generalize (m (beginRun k h)).exec eq σ = q
    obtain ⟨res, acts, σ1⟩ := q
    intro h1 h2
    cases res with
    | ok a h' => exact ⟨h1.unset, h1.inits, fun s hs => Nat.lt_of_lt_of_le (hf.owned s hs) h2.nsrc, h1.pos⟩
    | err e h' => exact ⟨h1.unset, h1.inits, fun s hs => Nat.lt_of_lt_of_le (hf.owned s hs) h2.nsrc, h1.pos⟩

theorem op_attempt {m : M P (LV P)} (hm : Op m) : Op (attemptM J m) := by
  refine ⟨fun h => ?_, fun eq σ h hf => ?_⟩
  · unfold attemptM
    refine Prg.All.bind (fun r hr => ?_) _ (hm.keeps h)
    cases r with
    | ok a h' => exact hr
    | err e h' => exact hr
  · have h1 := hm.fresh eq σ h hf
    unfold attemptM
    rw [Prg.exec_bind]
    revert h1
    generalize (m h).exec eq σ = q
    obtain ⟨res, acts, σ1⟩ := q
    intro h1
    cases res with
    | ok a h' => exact h1
    | err e h' => exact h1

theorem fresh_stateVar (raw : Bool) (v : XJ P) : FreshOp (stateVar E raw v) := by
  have := fresh_proxify E
  unfold stateVar
  fresh_auto

theorem op_print (s : String) : Op (printM s : M P Unit) :=
  ⟨Keeps.keep (fun h => by simp [printM, Prg.All, Res.mem]), FreshOp.keep (fun eq σ h => by simp [printM, Prg.exec, Res.mem])⟩

/-- Every program keeps the run and the memory fresh. -/
theorem lg_op (hE : EnvOp E) : Lg E J loaded (fun _ => True) (fun m => Op m) where
  pure := .pure
  typeError := .throw _
  rangeError := .throw _
  bind := bind_known (Q := fun m => Op m) (.throw _) .bind
  getVar := .getVar
  vGet := .vGet hE
  setVarX := .setVarX E
  setVal := .setVal hE
  delVal := .delVal hE
  pushVal := .pushVal hE
  objSet := .objSet E
  stateVar := fun raw v => ⟨keeps_stateVar raw v, fresh_stateVar raw v⟩
  alloc := fun arr => ⟨keeps_allocObj _, fresh_allocObj _⟩
  print := op_print
  untrack := fun hm => ⟨keeps_untrack _ hm.keeps, fresh_untrack _ hm.fresh⟩
  attempt := op_attempt
  inRun := fun _ _ hm => op_inRun _ hm

theorem op_evalT (hE : EnvOp E) (n : Nat) (t : Tm P) (ρ : Rho P) : Op (evalT E J loaded n t ρ) :=
  ((lg_op hE).evalT n t ρ (Tm.Der.all t) (RhoDer.all ρ)).1

theorem op_evalDs (hE : EnvOp E) (n : Nat) (ds : List (Dl P)) (ρ : Rho P) : Op (evalDs E J loaded n ds ρ) :=
  ((lg_op hE).evalDs n ds ρ (fun d _ => Dl.Der.all d) (RhoDer.all ρ)).1

/-! ### The state that a run owns -/

/-- The owned sources and the [[Version]]s are sources that exist, and, during a run, a proxy has an owned
  [[Version]] if and only if the run created it (sec-reactivity-owned-sources). -/
structure OwnInv (h : H P) : Prop where
  owned : ∀ s ∈ h.owned, s < h.nsrc
  ver : ∀ i r, prxAt h i = some r → r.version < h.nsrc
  own : h.rx.isSome = true → h.run ≠ 0 ∧ ∀ i r, prxAt h i = some r → (r.version ∈ h.owned ↔ r.born = h.run)

/-- The proxies of `h'` are those of `h`, which keep their [[Version]] and their creator, and new ones, created by
  the run of `h`, by a run that is nested in it, or as if outside of these. -/
def Born (h h' : H P) : Prop := ∀ i r', prxAt h' i = some r' →
  (∃ r, prxAt h i = some r ∧ r'.version = r.version ∧ r'.born = r.born) ∨
    (h.nsrc ≤ r'.version ∧ (r'.born = 0 ∨ h.run ≤ r'.born))

theorem Born.refl (h : H P) : Born h h := fun i r hr => .inl ⟨r, hr, rfl, rfl⟩

theorem Born.trans {h1 h2 h3 : H P} (a : Born h1 h2) (s : SameRun h1 h2) (b : Born h2 h3) : Born h1 h3 := by
  intro i r hr
  rcases b i r hr with ⟨r2, h1r, e1, e2⟩ | ⟨h1r, h2r⟩
  · rcases a i r2 h1r with ⟨r1, h3r, e3, e4⟩ | ⟨h3r, h4r⟩
    · exact .inl ⟨r1, h3r, e1.trans e3, e2.trans e4⟩
    · exact .inr ⟨by rw [e1]; exact h3r, by rw [e2]; exact h4r⟩
  · exact .inr ⟨Nat.le_trans s.nsrc h1r, by rw [← s.run]; exact h2r⟩

/-- What a run of an operation does with the proxies and their owner. -/
def OwnAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop :=
  OwnInv h → p.All (fun r => OwnInv r.mem ∧ Born h r.mem ∧ SameRun h r.mem)

namespace OwnAt
variable {α β : Type}

/-- An operation that leaves the proxies, the sources and the run. -/
theorem keep {h : H P} {p : Prg (SV P) (Res P α)} (hp : p.All (fun r => r.mem.prx = h.prx ∧ r.mem.rx = h.rx ∧
    r.mem.run = h.run ∧ r.mem.untrack = h.untrack ∧ r.mem.owned = h.owned ∧ r.mem.nsrc = h.nsrc)) : OwnAt h p := by
  intro hi
  refine Prg.All.imp (fun r ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) _ hp
  have hx : ∀ i, prxAt r.mem i = prxAt h i := fun i => by simp only [prxAt, h1]
  refine ⟨⟨by rw [h5, h6]; exact hi.owned, fun i r' hr => ?_, fun hrx => ?_⟩, fun i r' hr => .inl ⟨r', by rw [← hx]; exact hr, rfl, rfl⟩,
    h2, h3, h4, fun s hs => by rw [h5]; exact hs, fun j r' hr => ⟨r', by rw [hx]; exact hr, rfl⟩, by rw [h6]; exact Nat.le_refl _,
    fun s hs => .inl (by rw [← h5]; exact hs)⟩
  · rw [h6]; exact hi.ver i r' (by rw [← hx]; exact hr)
  · rw [h2] at hrx
    obtain ⟨a, b⟩ := hi.own hrx
    rw [h3, h5]
    exact ⟨a, fun i r' hr => b i r' (by rw [← hx]; exact hr)⟩

theorem bind {m : M P α} {f : α → M P β} (hf : ∀ a, Ev OwnAt (f a)) (hm : Ev OwnAt m) : Ev OwnAt (M.bind m f) := by
  intro h hi
  unfold M.bind
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hi)
  obtain ⟨h1, h2, h3⟩ := hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r ⟨a1, a2, a3⟩ => ⟨a1, h2.trans h3 a2, h3.trans a3⟩) _ (hf a h' h1)
  | err e h' => exact ⟨h1, h2, h3⟩

theorem newSrc (v : SV P) (own : Bool) : Ev OwnAt (M.newSrc v own : M P Nat) := by
  intro h hi
  have hk := Keeps.newSrc v own h
  simp only [M.newSrc, Prg.All, Res.mem] at hk ⊢
  refine ⟨⟨fun s hs => ?_, fun i r hr => Nat.lt_succ_of_lt (hi.ver i r hr), fun hrx => ?_⟩, fun i r hr => .inl ⟨r, hr, rfl, rfl⟩, hk⟩
  · split at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Nat.lt_succ_of_lt (hi.owned s hs)
      · simp at hs; subst hs; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hi.owned s hs)
  · obtain ⟨a, b⟩ := hi.own hrx
    refine ⟨a, fun i r hr => ?_⟩
    have := hi.ver i r hr
    have h2 := b i r hr
    split
    · rw [← h2]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.resolve_right (by omega), .inl⟩
    · exact h2

theorem addSource (i : Nat) (k : PKey) (s : Nat) : Ev OwnAt (addSource i k s : M P Unit) := by
  intro h hi
  have hk := keeps_addSource i k s h
  rw [addSource_eq] at hk ⊢
  simp only [Prg.All, Res.mem] at hk ⊢
  have hx : ∀ j r', prxAt (addSrcH i k s h) j = some r' → ∃ r, prxAt h j = some r ∧ r'.version = r.version ∧ r'.born = r.born := by
    intro j r' hj
    unfold addSrcH at hj
    cases hr : prxAt h i with
    | none => rw [hr] at hj; exact ⟨r', hj, rfl, rfl⟩
    | some r =>
      rw [hr] at hj
      by_cases hji : j = i
      · subst hji
        have := lset_self h.prx j { r with sources := r.sources ++ [(k, s)] } r hr
        simp only [prxAt] at hj this
        rw [this] at hj; cases hj
        exact ⟨r, hr, rfl, rfl⟩
      · simp only [prxAt, lset_getElem?_ne _ _ _ _ hji] at hj
        exact ⟨r', hj, rfl, rfl⟩
  have hf : (addSrcH i k s h).owned = h.owned ∧ (addSrcH i k s h).nsrc = h.nsrc ∧ (addSrcH i k s h).rx = h.rx ∧ (addSrcH i k s h).run = h.run := by
    unfold addSrcH; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine ⟨⟨by rw [f1, f2]; exact hi.owned, fun j r' hj => ?_, fun hrx => ?_⟩, fun j r' hj => .inl (hx j r' hj), hk⟩
  · obtain ⟨r, a, b, _⟩ := hx j r' hj
    rw [b, f2]; exact hi.ver j r a
  · rw [f3] at hrx
    obtain ⟨a, b⟩ := hi.own hrx
    rw [f4, f1]
    refine ⟨a, fun j r' hj => ?_⟩
    obtain ⟨r, c, d, e⟩ := hx j r' hj
    rw [d, e]; exact b j r c

theorem pure (a : α) : Ev OwnAt (M.pure a : M P α) := fun _ => keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem createProp (i : Nat) (k : PKey) (v : SV P) : Ev OwnAt (createProp i k v : M P Nat) := fun h =>
  bind (fun s => bind (fun _ => pure s) (addSource i k s)) (newSrc v _) h

/-- Steps 6 and 7 of CreateStateProxy: the new proxy is created by the run exactly when its [[Version]] is owned. -/
theorem mkProxyO (own : Bool) (t : XJ P) (arr : Bool) (h : H P) (ho : own = true → h.rx.isSome = true) :
    OwnAt h (mkProxyO E own t arr h) := by
  intro hi
  have hk := keeps_mkProxyO E own t arr h
  have key : ∀ (l : List (PR P)) (r0 r : PR P) (j : Nat), (l ++ [r0])[j]? = some r → l[j]? = some r ∨ r = r0 := by
    intro l r0 r j hj
    by_cases hlt : j < l.length
    · rw [List.getElem?_append_left hlt] at hj; exact .inl hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have := lt_of_getElem?_some hj
      simp only [List.length_singleton] at this
      have h0 : j - l.length = 0 := by omega
      rw [h0] at hj
      exact .inr (by simpa using hj.symm)
  have hrun : ∀ r0 : PR P, r0.born = (if own then h.run else 0) → r0.born = 0 ∨ h.run ≤ r0.born := by
    intro r0 h0; cases own <;> simp_all
  cases arr with
  | false =>
    simp only [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    refine ⟨⟨fun s hs => ?_, fun j r hr => ?_, fun hrx => ?_⟩, fun j r hr => ?_, hk⟩
    · split at hs
      · rcases List.mem_append.mp hs with hs | hs
        · exact Nat.lt_succ_of_lt (hi.owned s hs)
        · simp at hs; subst hs; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hi.owned s hs)
    · rcases key _ _ _ _ hr with hr | rfl
      · exact Nat.lt_succ_of_lt (hi.ver j r hr)
      · exact Nat.lt_succ_self _
    · obtain ⟨a, b⟩ := hi.own hrx
      refine ⟨a, fun j r hr => ?_⟩
      rcases key _ _ _ _ hr with hr | rfl
      · have := hi.ver j r hr
        rw [← b j r hr]
        cases own <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.resolve_right (by omega), .inl⟩
      · cases own
        · simp only [Bool.false_eq_true, ite_false]
          exact ⟨fun h => absurd (hi.owned _ h) (Nat.lt_irrefl _), fun h => absurd h.symm a⟩
        · simp
    · rcases key _ _ _ _ hr with hr | rfl
      · exact .inl ⟨r, hr, rfl, rfl⟩
      · exact .inr ⟨Nat.le_refl _, hrun _ rfl⟩
  | true =>
    simp only [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, ↓reduceIte] at hk ⊢
    refine ⟨⟨fun s hs => ?_, fun j r hr => ?_, fun hrx => ?_⟩, fun j r hr => ?_, hk⟩
    · show s < h.nsrc + 1 + 1
      split at hs
      · simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with (hs | hs) | hs
        · have := hi.owned s hs; omega
        · omega
        · omega
      · have := hi.owned s hs; omega
    · show r.version < h.nsrc + 1 + 1
      rcases key _ _ _ _ hr with hr | rfl
      · have := hi.ver j r hr; omega
      · show h.nsrc < h.nsrc + 1 + 1; omega
    · obtain ⟨a, b⟩ := hi.own hrx
      refine ⟨a, fun j r hr => ?_⟩
      rcases key _ _ _ _ hr with hr | rfl
      · have := hi.ver j r hr
        rw [← b j r hr]
        cases own <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_append, List.mem_singleton]
        exact ⟨fun h => by rcases h with (h | h) | h; exact h; omega; omega, fun h => .inl (.inl h)⟩
      · cases own
        · simp only [Bool.false_eq_true, ite_false]
          exact ⟨fun h => absurd (hi.owned _ h) (Nat.lt_irrefl _), fun h => absurd h.symm a⟩
        · simp
    · rcases key _ _ _ _ hr with hr | rfl
      · exact .inl ⟨r, hr, rfl, rfl⟩
      · exact .inr ⟨Nat.le_refl _, hrun _ rfl⟩

theorem proxifyO (own : Bool) (v : XJ P) (h : H P) (ho : own = true → h.rx.isSome = true) : OwnAt h (proxifyO E own v h) := by
  have hp : OwnAt h (M.pure v h : Prg (SV P) (Res P (XJ P))) := keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold StateExt.proxifyO
  split
  · exact hp
  · split
    · exact mkProxyO _ _ _ _ ho
    · exact mkProxyO _ _ _ _ ho
    · exact hp

end OwnAt

/-- The user functions leave the proxies to their owners. A hypothesis about the program. -/
structure EnvOwn (E : Env P) : Prop where
  fns : ∀ f t args, Ev OwnAt (E.fns f t args)
  toPrim : ∀ v, Ev OwnAt (E.toPrim v)

theorem prm_own (hE : EnvOwn E) : Prm E OwnAt where
  pure := fun _ _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  typeError := fun _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rangeError := fun _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  bind := .bind
  getH := fun _ => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  getS := fun s h => .keep (by unfold M.getS; split <;> exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  peekS := fun s h => .keep (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  setS := fun s v h => .keep (fun _ => by dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  setSrc := fun s v h => .keep (fun _ => by dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  createProp := .createProp
  check := fun s h => .keep (by unfold checkMutation; split <;> (try split) <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  proxify := fun v h => .proxifyO _ _ _ (fun ho => ho)
  nested := fun born v h => .proxifyO _ _ _ (fun ho => by
    simp only [ownAs, inReaction, Bool.and_eq_true] at ho; exact ho.1.1)
  newVar := fun v h => .newSrc v _ h
  objSet := fun i k v h => .keep (by unfold objSet; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  objDel := fun i k h => .keep (by unfold objDel; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  fns := hE.fns
  toPrim := hE.toPrim

/-- A run starts owning no proxy. -/
theorem ownInv_begin {h : H P} (hv : ∀ i r, prxAt h i = some r → r.version < h.nsrc) (k : RK) : OwnInv (beginRun k h) :=
  ⟨fun _ hs => absurd hs List.not_mem_nil, hv, fun _ => ⟨by show newRun h ≠ 0; unfold newRun; omega, fun i r hr =>
    ⟨fun hs => absurd hs List.not_mem_nil, fun hb => absurd (born_lt_newRun (h := h) hr) (by
      have : r.born = newRun h := hb
      omega)⟩⟩⟩

theorem own_inRun {α : Type} (k : RK) {m : M P α} (hm : Ev OwnAt m) : Ev OwnAt (inRun k m) := by
  intro h hi
  have key : ∀ h', OwnInv h' ∧ Born (beginRun k h) h' ∧ SameRun (beginRun k h) h' →
      OwnInv (backTo h h') ∧ Born h (backTo h h') ∧ SameRun h (backTo h h') := by
    rintro h' ⟨a, b, c⟩
    have hn : h.nsrc ≤ h'.nsrc := c.nsrc
    refine ⟨⟨fun s hs => Nat.lt_of_lt_of_le (hi.owned s hs) hn, a.ver, fun hrx => ?_⟩, fun i r hr => ?_, sameRun_nested c⟩
    · obtain ⟨d, e⟩ := hi.own hrx
      refine ⟨d, fun i r hr => ?_⟩
      show r.version ∈ h.owned ↔ r.born = h.run
      rcases b i r hr with ⟨r0, f1, f2, f3⟩ | ⟨f1, f2⟩
      · rw [f2, f3]; exact e i r0 f1
      · have f1 : h.nsrc ≤ r.version := f1
        have f2 : r.born = 0 ∨ newRun h ≤ r.born := f2
        have := run_lt_newRun h
        exact ⟨fun hs => absurd (hi.owned _ hs) (by omega), fun hb => by omega⟩
    · rcases b i r hr with ⟨r0, f1, f2, f3⟩ | ⟨f1, f2⟩
      · exact .inl ⟨r0, f1, f2, f3⟩
      · have f2 : r.born = 0 ∨ newRun h ≤ r.born := f2
        have := run_lt_newRun h
        exact .inr ⟨f1, by omega⟩
  unfold inRun
  refine Prg.All.bind (fun r hr => ?_) _ (hm (beginRun k h) (ownInv_begin hi.ver k))
  cases r with
  | ok a h' => exact key h' hr
  | err e h' => exact key h' hr

theorem own_untrack {α : Type} {m : M P α} (hm : Ev OwnAt m) : Ev OwnAt (StateExt.untrack m) := by
  intro h hi
  have key : ∀ h', OwnInv h' ∧ Born { h with untrack := true } h' ∧ SameRun { h with untrack := true } h' →
      OwnInv { h' with untrack := h.untrack } ∧ Born h { h' with untrack := h.untrack } ∧ SameRun h { h' with untrack := h.untrack } :=
    fun h' ⟨a, b, c⟩ => ⟨⟨a.owned, a.ver, a.own⟩, b, c.rx, c.run, rfl, c.owned, c.ver, c.nsrc, c.newOwned⟩
  unfold StateExt.untrack
  refine Prg.All.bind (fun r hr => ?_) _ (hm { h with untrack := true } ⟨hi.owned, hi.ver, hi.own⟩)
  cases r with
  | ok a h' => exact key h' hr
  | err e h' => exact key h' hr

theorem own_attempt {m : M P (LV P)} (hm : Ev OwnAt m) : Ev OwnAt (attemptM J m) := by
  intro h hi
  unfold attemptM
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hi)
  cases r with
  | ok a h' => exact hr
  | err e h' => exact hr

theorem lg_own (hE : EnvOwn E) : Lg E J loaded (fun _ => True) (fun m => Ev OwnAt m) :=
  have L := prm_own hE
  { pure := L.pure, typeError := L.typeError, rangeError := L.rangeError
    bind := bind_known (Q := fun m => Ev OwnAt m) L.typeError (fun hm hf => L.bind hf hm)
    getVar := L.getVar, vGet := L.vGet, setVarX := L.setVarX, setVal := L.setVal, delVal := L.delVal
    pushVal := L.pushVal, objSet := L.objSet, stateVar := L.stateVar
    alloc := fun arr h => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    print := fun s h => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    untrack := own_untrack, attempt := own_attempt, inRun := fun _ _ hm => own_inRun _ hm }

/-- **A run owns exactly the proxies that it created**, after any part of any program. -/
theorem own_evalT (hE : EnvOwn E) (n : Nat) (t : Tm P) (ρ : Rho P) : Ev OwnAt (evalT E J loaded n t ρ) :=
  ((lg_own hE).evalT n t ρ (Tm.Der.all t) (RhoDer.all ρ)).1

theorem own_evalDs (hE : EnvOwn E) (n : Nat) (ds : List (Dl P)) (ρ : Rho P) : Ev OwnAt (evalDs E J loaded n ds ρ) :=
  ((lg_own hE).evalDs n ds ρ (fun d _ => Dl.Der.all d) (RhoDer.all ρ)).1

/-! ### Programs that CheckMutation never stops -/

/-- CheckMutation passes for every source: no reaction runs, or an effect that may write, or the code is inside
  `untrack` and the reaction is not an eager effect (steps 1, 2 and 4 of sec-checkmutation). -/
def Free (h : H P) : Prop := h.rx = none ∨ h.rx = some .effect ∨ (h.untrack = true ∧ h.rx ≠ some .eager)

theorem Free.check {h : H P} (hf : Free h) (s : Nat) : checkMutation s h = .ret (.ok () h) := by
  rcases hf with h1 | h1 | ⟨h1, h2⟩
  · simp [checkMutation, h1]
  · simp [checkMutation, h1]
  · unfold checkMutation
    split
    · rfl
    · rename_i k hk
      have : k ≠ .eager := fun e => h2 (by rw [hk, e])
      simp [h1, this]

theorem Free.same {h h' : H P} (hf : Free h) (hs : SameRun h h') : Free h' := by
  unfold Free; rw [hs.rx, hs.untrack]; exact hf

/-- The result is not the exception of CheckMutation. -/
def NotUnsafe {α : Type} (r : Res P α) : Prop := ∀ h, r ≠ .err (.rt "state_unsafe_mutation") h

/-- From a memory where CheckMutation passes, the run keeps the run and never throws `state_unsafe_mutation`. -/
def QuietAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop :=
  Free h → p.All (fun r => SameRun h r.mem ∧ NotUnsafe r)

theorem quiet_bind {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Ev QuietAt (f a)) (hm : Ev QuietAt m) :
    Ev QuietAt (M.bind m f) := by
  intro h hi
  unfold M.bind
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hi)
  obtain ⟨h1, h2⟩ := hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r ⟨a1, a2⟩ => ⟨h1.trans a1, a2⟩) _ (hf a h' (hi.same h1))
  | err e h' => exact ⟨h1, fun h he => h2 h (by cases he; rfl)⟩

/-- An operation that keeps the run and never throws. -/
theorem quiet_total {α : Type} {m : M P α} (hk : Keeps m) (ht : ∀ h, (m h).All (fun r => ∃ a h', r = .ok a h')) : Ev QuietAt m := by
  intro h _
  have key : ∀ (p : Prg (SV P) (Res P α)), p.All (fun r => SameRun h r.mem) → p.All (fun r => ∃ a h', r = .ok a h') →
      p.All (fun r => SameRun h r.mem ∧ NotUnsafe r) := by
    intro p
    induction p with
    | ret a => rintro h1 ⟨a, h', rfl⟩; exact ⟨h1, fun _ he => by cases he⟩
    | get s k ih => exact fun h1 h2 v => ih v (h1 v) (h2 v)
    | peek s k ih => exact fun h1 h2 v => ih v (h1 v) (h2 v)
    | set s v k ih => exact ih
  exact key _ (hk h) (ht h)

/-- The user functions do not write state as CheckMutation forbids. A hypothesis about the program. -/
structure EnvQuiet (E : Env P) : Prop where
  fns : ∀ f t args, Ev QuietAt (E.fns f t args)
  toPrim : ∀ v, Ev QuietAt (E.toPrim v)

theorem proxifyO_total (own : Bool) (v : XJ P) (h : H P) : (proxifyO E own v h).All (fun r => ∃ a h', r = .ok a h') := by
  unfold proxifyO
  split
  · exact ⟨_, _, rfl⟩
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem createProp_total (i : Nat) (k : PKey) (v : SV P) (h : H P) : (createProp i k v h).All (fun r => ∃ a h', r = .ok a h') := by
  simp only [createProp, M.bind, M.newSrc, Prg.bind, addSource_eq]
  exact ⟨_, _, rfl⟩

theorem prm_quiet (hE : EnvQuiet E) : Prm E QuietAt where
  pure := fun _ => quiet_total (.pure _) (fun _ => ⟨_, _, rfl⟩)
  typeError := fun h _ => ⟨.refl h, fun _ he => by cases he⟩
  rangeError := fun h _ => ⟨.refl h, fun _ he => by cases he⟩
  bind := quiet_bind
  getH := quiet_total .getH (fun _ => ⟨_, _, rfl⟩)
  getS := fun s => quiet_total (.getS s) (fun h => by unfold M.getS; split <;> exact fun _ => ⟨_, _, rfl⟩)
  peekS := fun s => quiet_total (.peekS s) (fun h _ => ⟨_, _, rfl⟩)
  setS := fun s v => quiet_total (.setS s v) (fun h _ => by dsimp only; split <;> exact ⟨_, _, rfl⟩)
  setSrc := fun s v => quiet_total (Op.setSrc _ s v).keeps (fun h _ => by dsimp only; split <;> exact ⟨_, _, rfl⟩)
  createProp := fun i k v => quiet_total (keeps_createProp i k v) (createProp_total i k v)
  check := fun s h hf => by rw [hf.check s]; exact ⟨.refl h, fun _ he => by cases he⟩
  proxify := fun v => quiet_total (keeps_proxify E v) (fun h => proxifyO_total _ v h)
  nested := fun born v => quiet_total (fun h => keeps_proxifyO E _ v h) (fun h => proxifyO_total _ v h)
  newVar := fun v => quiet_total (fun h => Keeps.newSrc v _ h) (fun h => ⟨_, _, rfl⟩)
  objSet := fun i k v => quiet_total (Op.objSet E i k v).keeps (fun h => by unfold objSet; split <;> exact ⟨_, _, rfl⟩)
  objDel := fun i k => quiet_total (Op.objDel i k).keeps (fun h => by unfold objDel; split <;> exact ⟨_, _, rfl⟩)
  fns := hE.fns
  toPrim := hE.toPrim

theorem quiet_untrack {α : Type} {m : M P α} (hm : ∀ h : H P, Free { h with untrack := true } → (m { h with untrack := true }).All
      (fun r => SameRun { h with untrack := true } r.mem ∧ NotUnsafe r)) (h : H P) (hf : Free { h with untrack := true }) :
    (StateExt.untrack m h).All (fun r => SameRun h r.mem ∧ NotUnsafe r) := by
  unfold StateExt.untrack
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hf)
  obtain ⟨c, h2⟩ := hr
  cases r with
  | ok a h' => exact ⟨⟨c.rx, c.run, rfl, c.owned, c.ver, c.nsrc, c.newOwned⟩, fun _ he => by cases he⟩
  | err e h' => exact ⟨⟨c.rx, c.run, rfl, c.owned, c.ver, c.nsrc, c.newOwned⟩, fun h he => h2 h' (by cases he; rfl)⟩

theorem Free.untrack {h : H P} (hf : Free h) : Free { h with untrack := true } := by
  rcases hf with h1 | h1 | ⟨_, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨rfl, h2⟩)

theorem quiet_inRun {α : Type} {m : M P α} (hm : Ev QuietAt m) (h : H P) :
    (inRun .effect m h).All (fun r => SameRun h r.mem ∧ NotUnsafe r) := by
  unfold inRun
  refine Prg.All.bind (fun r hr => ?_) _ (hm (beginRun .effect h) (.inr (.inl rfl)))
  obtain ⟨c, h2⟩ := hr
  cases r with
  | ok a h' => exact ⟨sameRun_nested c, fun _ he => by cases he⟩
  | err e h' => exact ⟨sameRun_nested c, fun h he => h2 h' (by cases he; rfl)⟩

theorem quiet_attempt {m : M P (LV P)} (hm : Ev QuietAt m) : Ev QuietAt (attemptM J m) := by
  intro h hf
  unfold attemptM
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hf)
  cases r with
  | ok a h' => exact hr
  | err e h' => exact ⟨hr.1, fun _ he => by cases he⟩

/-- The deriveds of a program that the check does not apply to: those created in a component of a mode for which the
  runes flag is false (a legacy-mode component). -/
def Unchecked (loaded : Bool) (c : Option Mode) : Prop := runesFlag loaded c = false

theorem lg_quiet (hE : EnvQuiet E) : Lg E J loaded (Unchecked loaded) (fun m => Ev QuietAt m) :=
  have L := prm_quiet hE
  { pure := L.pure, typeError := L.typeError, rangeError := L.rangeError
    bind := bind_known (Q := fun m => Ev QuietAt m) L.typeError (fun hm hf => L.bind hf hm)
    getVar := L.getVar, vGet := L.vGet, setVarX := L.setVarX, setVal := L.setVal, delVal := L.delVal
    pushVal := L.pushVal, objSet := L.objSet, stateVar := L.stateVar
    alloc := fun arr => quiet_total (keeps_allocObj _) (fun _ => ⟨_, _, rfl⟩)
    print := fun s => quiet_total (op_print s).keeps (fun _ => ⟨_, _, rfl⟩)
    untrack := fun hm h hf => quiet_untrack (fun h hf => hm _ hf) h hf.untrack
    attempt := quiet_attempt
    inRun := fun c hc hm h _ => by
      have hc : runesFlag loaded c = false := hc
      rw [hc]; exact quiet_inRun hm h }

/-- **A program that no check applies to never throws `state_unsafe_mutation`.** From a memory in which
  CheckMutation passes (outside every reaction, in an effect, inside `untrack`), no path of the evaluation of any
  program ends with it, whatever the program declares, assigns, deletes and calls, when the only deriveds that it
  creates are those of legacy-mode components. -/
theorem quiet_evalT (hE : EnvQuiet E) (n : Nat) (t : Tm P) (ρ : Rho P) (ht : t.Der (Unchecked loaded))
    (hρ : RhoDer (Unchecked loaded) ρ) : Ev QuietAt (evalT E J loaded n t ρ) :=
  ((lg_quiet hE).evalT n t ρ ht hρ).1

end SvelteReactivity.Pkg04State06
