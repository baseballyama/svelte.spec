/-
  Annex D.1, package 04-state-06: a run does not own the property sources of a proxy that it did not create
  (step 1 of sec-createpropertysource).

  * `SrcInv`: in a run, no property source of a proxy that another run (or no run) created is owned.
  * `src_evalT`, `src_evalDs`: every program keeps it, through nested deriveds, `untrack` and `try`. So a read of
    a property of such a proxy is tracked wherever it is performed in the run (`Pkg04State06Reads`).

  Clause references: sec-createpropertysource, sec-reactivity-owned-sources, sec-createsource, sec-get.
-/
import SvelteReactivity.Pkg04State06Own

namespace SvelteReactivity.Pkg04State06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {J : JS P} {loaded : Bool}

/-- The owned sources and the property sources of the proxies are sources that exist, and, during a run, a property
  source of a proxy that the run did not create is not owned. -/
structure SrcInv (h : H P) : Prop where
  owned : ∀ s ∈ h.owned, s < h.nsrc
  src : ∀ i r, prxAt h i = some r → ∀ ks ∈ r.sources, ks.2 < h.nsrc
  foreign : h.rx.isSome = true → ∀ i r, prxAt h i = some r → r.born ≠ h.run → ∀ ks ∈ r.sources, ks.2 ∉ h.owned

/-- The property sources of `h'` are those of `h`, with the same creator of the proxy, and new ones. -/
def SrcGrow (h h' : H P) : Prop := ∀ i r', prxAt h' i = some r' → ∀ ks ∈ r'.sources,
  (∃ r, prxAt h i = some r ∧ r'.born = r.born ∧ ks ∈ r.sources) ∨ h.nsrc ≤ ks.2

theorem SrcGrow.trans {h1 h2 h3 : H P} (a : SrcGrow h1 h2) (hn : h1.nsrc ≤ h2.nsrc) (b : SrcGrow h2 h3) : SrcGrow h1 h3 := by
  intro i r hr ks hk
  rcases b i r hr ks hk with ⟨r2, h4, h5, h6⟩ | h4
  · rcases a i r2 h4 ks h6 with ⟨r1, h7, h8, h9⟩ | h7
    · exact .inl ⟨r1, h7, h5.trans h8, h9⟩
    · exact .inr h7
  · exact .inr (Nat.le_trans hn h4)

/-- What a run of an operation does with the property sources. -/
def SrcAt {α : Type} (h : H P) (p : Prg (SV P) (Res P α)) : Prop :=
  SrcInv h → p.All (fun r => SrcInv r.mem ∧ SrcGrow h r.mem ∧ SameRun h r.mem)

namespace SrcAt
variable {α β : Type}

/-- An operation that leaves the proxies, the sources and the run. -/
theorem keep {h : H P} {p : Prg (SV P) (Res P α)} (hp : p.All (fun r => r.mem.prx = h.prx ∧ r.mem.rx = h.rx ∧
    r.mem.run = h.run ∧ r.mem.untrack = h.untrack ∧ r.mem.owned = h.owned ∧ r.mem.nsrc = h.nsrc)) : SrcAt h p := by
  intro hi
  refine Prg.All.imp (fun r ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) _ hp
  have hx : ∀ i, prxAt r.mem i = prxAt h i := fun i => by simp only [prxAt, h1]
  refine ⟨⟨by rw [h5, h6]; exact hi.owned, fun i r' hr => ?_, fun hrx i r' hr hb => ?_⟩,
    fun i r' hr ks hk => .inl ⟨r', by rw [← hx]; exact hr, rfl, hk⟩,
    h2, h3, h4, fun s hs => by rw [h5]; exact hs, fun j r' hr => ⟨r', by rw [hx]; exact hr, rfl⟩, by rw [h6]; exact Nat.le_refl _,
    fun s hs => .inl (by rw [← h5]; exact hs)⟩
  · rw [h6]; exact hi.src i r' (by rw [← hx]; exact hr)
  · rw [h5]; exact hi.foreign (by rw [← h2]; exact hrx) i r' (by rw [← hx]; exact hr) (by rw [← h3]; exact hb)

theorem bind {m : M P α} {f : α → M P β} (hf : ∀ a, Ev SrcAt (f a)) (hm : Ev SrcAt m) : Ev SrcAt (M.bind m f) := by
  intro h hi
  unfold M.bind
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hi)
  obtain ⟨h1, h2, h3⟩ := hr
  cases r with
  | ok a h' => exact Prg.All.imp (fun r ⟨a1, a2, a3⟩ => ⟨a1, h2.trans h3.nsrc a2, h3.trans a3⟩) _ (hf a h' h1)
  | err e h' => exact ⟨h1, h2, h3⟩

theorem newSrc_eq (v : SV P) (own : Bool) (h : H P) : ∃ h', M.newSrc v own h = .ret (.ok h.nsrc h') ∧ h'.prx = h.prx ∧
    h'.nsrc = h.nsrc + 1 ∧ h'.rx = h.rx ∧ h'.run = h.run ∧ h'.owned = (if own = true then h.owned ++ [h.nsrc] else h.owned) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem newSrc (v : SV P) (own : Bool) : Ev SrcAt (M.newSrc v own : M P Nat) := by
  intro h hi
  have hk := Keeps.newSrc v own h
  simp only [M.newSrc, Prg.All, Res.mem] at hk ⊢
  refine ⟨⟨fun s hs => ?_, fun i r hr ks hks => Nat.lt_succ_of_lt (hi.src i r hr ks hks), fun hrx i r hr hb ks hks => ?_⟩,
    fun i r hr ks hks => .inl ⟨r, hr, rfl, hks⟩, hk⟩
  · split at hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact Nat.lt_succ_of_lt (hi.owned s hs)
      · simp at hs; subst hs; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hi.owned s hs)
  · have h1 := hi.src i r hr ks hks
    have h2 := hi.foreign hrx i r hr hb ks hks
    split
    · simp only [List.mem_append, List.mem_singleton]
      rintro (h3 | h3)
      · exact h2 h3
      · omega
    · exact h2

/-- Adding a source to a proxy: a new one, which the run owns only if it created the proxy. -/
theorem createProp (i : Nat) (k : PKey) (v : SV P) : Ev SrcAt (createProp i k v : M P Nat) := by
  intro h hi
  have hk := keeps_createProp i k v h
  obtain ⟨own, hown⟩ : ∃ own, (match prxAt h i with | some r => ownAs h r.born | none => false) = own := ⟨_, rfl⟩
  have h0 := newSrc v own h hi
  obtain ⟨h1, e1, e2, e3, e4, e5, e6⟩ := newSrc_eq v own h
  have he : StateExt.createProp i k v h = .ret (.ok h.nsrc (addSrcH i k h.nsrc h1)) := by
    unfold StateExt.createProp
    cases hr : prxAt h i with
    | none => simp only [hr] at hown ⊢; rw [hown]; simp only [M.bind, e1, Prg.bind, addSource_eq, M.pure]
    | some r => simp only [hr] at hown ⊢; rw [hown]; simp only [M.bind, e1, Prg.bind, addSource_eq, M.pure]
  rw [e1] at h0
  obtain ⟨a1, _, _⟩ := h0
  have a1 : SrcInv h1 := a1
  rw [he] at hk ⊢
  have hk : SameRun h (addSrcH i k h.nsrc h1) := hk
  show SrcInv (addSrcH i k h.nsrc h1) ∧ SrcGrow h (addSrcH i k h.nsrc h1) ∧ SameRun h (addSrcH i k h.nsrc h1)
  have hx : ∀ j r', prxAt (addSrcH i k h.nsrc h1) j = some r' → ∃ r, prxAt h j = some r ∧ r'.born = r.born ∧
      ∀ ks ∈ r'.sources, ks ∈ r.sources ∨ (ks.2 = h.nsrc ∧ i = j) := by
    intro j r' hj
    have hp : prxAt h1 = prxAt h := by funext n; simp only [prxAt, e2]
    unfold addSrcH at hj
    cases hr : prxAt h1 i with
    | none => rw [hr] at hj; exact ⟨r', by rw [← hp]; exact hj, rfl, fun ks h => .inl h⟩
    | some r =>
      rw [hr] at hj
      by_cases hji : j = i
      · subst hji
        have := lset_self h1.prx j { r with sources := r.sources ++ [(k, h.nsrc)] } r hr
        simp only [prxAt] at hj this
        rw [this] at hj; cases hj
        refine ⟨r, by rw [← hp]; exact hr, rfl, fun ks hks => ?_⟩
        rcases List.mem_append.mp hks with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; subst h; exact .inr ⟨rfl, rfl⟩
      · simp only [prxAt, lset_getElem?_ne _ _ _ _ hji] at hj
        exact ⟨r', by rw [← hp]; exact hj, rfl, fun ks h => .inl h⟩
  have hf : (addSrcH i k h.nsrc h1).owned = h1.owned ∧ (addSrcH i k h.nsrc h1).nsrc = h1.nsrc ∧ (addSrcH i k h.nsrc h1).rx = h1.rx ∧
      (addSrcH i k h.nsrc h1).run = h1.run := by
    unfold addSrcH; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4⟩ := hf
  refine ⟨⟨by rw [f1, f2]; exact a1.owned, fun j r' hj ks hks => ?_, fun hrx j r' hj hb ks hks => ?_⟩, fun j r' hj ks hks => ?_, hk⟩
  · obtain ⟨r, b1, _, b3⟩ := hx j r' hj
    rw [f2, e3]
    rcases b3 ks hks with h2 | ⟨h2, _⟩
    · exact Nat.lt_succ_of_lt (hi.src j r b1 ks h2)
    · omega
  · obtain ⟨r, b1, b2, b3⟩ := hx j r' hj
    rw [f3, e4] at hrx
    rw [f4, e5, b2] at hb
    rw [f1, e6]
    rcases b3 ks hks with h2 | ⟨h2, rfl⟩
    · have h3 := hi.foreign hrx j r b1 hb ks h2
      have h4 := hi.src j r b1 ks h2
      split
      · simp only [List.mem_append, List.mem_singleton]
        rintro (h5 | h5)
        · exact h3 h5
        · omega
      · exact h3
    · have : own = false := by
        rw [← hown, b1]
        simp [ownAs, hb]
      subst this
      rw [h2]
      exact fun h5 => absurd (hi.owned _ h5) (Nat.lt_irrefl _)
  · obtain ⟨r, b1, b2, b3⟩ := hx j r' hj
    rcases b3 ks hks with h2 | ⟨h2, _⟩
    · exact .inl ⟨r, b1, b2, h2⟩
    · exact .inr (by omega)

/-- Steps 6 and 7 of CreateStateProxy. -/
theorem mkProxyO (own : Bool) (t : XJ P) (arr : Bool) (h : H P) : SrcAt h (mkProxyO E own t arr h) := by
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
  cases arr with
  | false =>
    simp only [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    refine ⟨⟨fun s hs => ?_, fun j r hr ks hks => ?_, fun hrx j r hr hb ks hks => ?_⟩, fun j r hr ks hks => ?_, hk⟩
    · show s < h.nsrc + 1
      split at hs
      · simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | hs
        · have := hi.owned s hs; omega
        · omega
      · have := hi.owned s hs; omega
    · rcases key _ _ _ _ hr with hr | rfl
      · exact Nat.lt_succ_of_lt (hi.src j r hr ks hks)
      · exact absurd hks List.not_mem_nil
    · rcases key _ _ _ _ hr with hr | rfl
      · have h1 := hi.src j r hr ks hks
        have h2 := hi.foreign hrx j r hr hb ks hks
        split
        · simp only [List.mem_append, List.mem_singleton]
          rintro (h3 | h3)
          · exact h2 h3
          · omega
        · exact h2
      · exact absurd hks List.not_mem_nil
    · rcases key _ _ _ _ hr with hr | rfl
      · exact .inl ⟨r, hr, rfl, hks⟩
      · exact absurd hks List.not_mem_nil
  | true =>
    simp only [StateExt.mkProxyO, Pure.pure, Bind.bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.All,
      Res.mem, ↓reduceIte] at hk ⊢
    refine ⟨⟨fun s hs => ?_, fun j r hr ks hks => ?_, fun hrx j r hr hb ks hks => ?_⟩, fun j r hr ks hks => ?_, hk⟩
    · show s < h.nsrc + 1 + 1
      split at hs
      · simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with (hs | hs) | hs
        · have := hi.owned s hs; omega
        · omega
        · omega
      · have := hi.owned s hs; omega
    · show ks.2 < h.nsrc + 1 + 1
      rcases key _ _ _ _ hr with hr | rfl
      · have := hi.src j r hr ks hks; omega
      · simp only [List.mem_singleton] at hks; subst hks; show h.nsrc + 1 < h.nsrc + 1 + 1; omega
    · rcases key _ _ _ _ hr with hr | rfl
      · have h1 := hi.src j r hr ks hks
        have h2 := hi.foreign hrx j r hr hb ks hks
        split
        · simp only [List.mem_append, List.mem_singleton]
          rintro ((h3 | h3) | h3)
          · exact h2 h3
          · omega
          · omega
        · exact h2
      · simp only [List.mem_singleton] at hks; subst hks
        cases own
        · exact fun h3 => absurd (hi.owned _ h3) (Nat.not_lt.mpr (Nat.le_succ _))
        · exact absurd rfl hb
    · rcases key _ _ _ _ hr with hr | rfl
      · exact .inl ⟨r, hr, rfl, hks⟩
      · simp only [List.mem_singleton] at hks; subst hks; exact .inr (Nat.le_succ _)

theorem proxifyO (own : Bool) (v : XJ P) (h : H P) : SrcAt h (proxifyO E own v h) := by
  have hp : SrcAt h (M.pure v h : Prg (SV P) (Res P (XJ P))) := keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold StateExt.proxifyO
  split
  · exact hp
  · split
    · exact mkProxyO _ _ _ _
    · exact mkProxyO _ _ _ _
    · exact hp

end SrcAt

/-- The user functions leave the property sources to their owners. A hypothesis about the program. -/
structure EnvSrc (E : Env P) : Prop where
  fns : ∀ f t args, Ev SrcAt (E.fns f t args)
  toPrim : ∀ v, Ev SrcAt (E.toPrim v)

theorem prm_src (hE : EnvSrc E) : Prm E SrcAt where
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
  proxify := fun v h => .proxifyO _ _ _
  nested := fun born v h => .proxifyO _ _ _
  newVar := fun v h => .newSrc v _ h
  objSet := fun i k v h => .keep (by unfold objSet; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  objDel := fun i k h => .keep (by unfold objDel; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  fns := hE.fns
  toPrim := hE.toPrim

/-- A run starts owning nothing. -/
theorem srcInv_begin {h : H P} (hv : ∀ i r, prxAt h i = some r → ∀ ks ∈ r.sources, ks.2 < h.nsrc) (k : RK) : SrcInv (beginRun k h) :=
  ⟨fun _ hs => absurd hs List.not_mem_nil, hv, fun _ _ _ _ _ _ _ => List.not_mem_nil⟩

theorem src_inRun {α : Type} (k : RK) {m : M P α} (hm : Ev SrcAt m) : Ev SrcAt (inRun k m) := by
  intro h hi
  have key : ∀ h', SrcInv h' ∧ SrcGrow (beginRun k h) h' ∧ SameRun (beginRun k h) h' →
      SrcInv (backTo h h') ∧ SrcGrow h (backTo h h') ∧ SameRun h (backTo h h') := by
    rintro h' ⟨a, b, c⟩
    refine ⟨⟨fun s hs => Nat.lt_of_lt_of_le (hi.owned s hs) c.nsrc, a.src, fun hrx i r hr hb ks hks => ?_⟩, b, sameRun_nested c⟩
    rcases b i r hr ks hks with ⟨r0, f1, f2, f3⟩ | f1
    · exact hi.foreign hrx i r0 f1 (by rw [← f2]; exact hb) ks f3
    · have f1 : h.nsrc ≤ ks.2 := f1
      exact fun hs => absurd (hi.owned _ hs) (Nat.not_lt.mpr f1)
  unfold inRun
  refine Prg.All.bind (fun r hr => ?_) _ (hm (beginRun k h) (srcInv_begin hi.src k))
  cases r with
  | ok a h' => exact key h' hr
  | err e h' => exact key h' hr

theorem src_untrack {α : Type} {m : M P α} (hm : Ev SrcAt m) : Ev SrcAt (StateExt.untrack m) := by
  intro h hi
  have key : ∀ h', SrcInv h' ∧ SrcGrow { h with untrack := true } h' ∧ SameRun { h with untrack := true } h' →
      SrcInv { h' with untrack := h.untrack } ∧ SrcGrow h { h' with untrack := h.untrack } ∧ SameRun h { h' with untrack := h.untrack } :=
    fun h' ⟨a, b, c⟩ => ⟨⟨a.owned, a.src, a.foreign⟩, b, c.rx, c.run, rfl, c.owned, c.ver, c.nsrc, c.newOwned⟩
  unfold StateExt.untrack
  refine Prg.All.bind (fun r hr => ?_) _ (hm { h with untrack := true } ⟨hi.owned, hi.src, hi.foreign⟩)
  cases r with
  | ok a h' => exact key h' hr
  | err e h' => exact key h' hr

theorem src_attempt {m : M P (LV P)} (hm : Ev SrcAt m) : Ev SrcAt (attemptM J m) := by
  intro h hi
  unfold attemptM
  refine Prg.All.bind (fun r hr => ?_) _ (hm h hi)
  cases r with
  | ok a h' => exact hr
  | err e h' => exact hr

theorem lg_src (hE : EnvSrc E) : Lg E J loaded (fun _ => True) (fun m => Ev SrcAt m) :=
  have L := prm_src hE
  { pure := L.pure, typeError := L.typeError, rangeError := L.rangeError
    bind := bind_known (Q := fun m => Ev SrcAt m) L.typeError (fun hm hf => L.bind hf hm)
    getVar := L.getVar, vGet := L.vGet, setVarX := L.setVarX, setVal := L.setVal, delVal := L.delVal
    pushVal := L.pushVal, objSet := L.objSet, stateVar := L.stateVar
    alloc := fun arr h => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    print := fun s h => .keep ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    untrack := src_untrack, attempt := src_attempt, inRun := fun _ _ hm => src_inRun _ hm }

/-- **A run does not own the property sources of the proxies that it did not create**, after any part of any
  program. -/
theorem src_evalT (hE : EnvSrc E) (n : Nat) (t : Tm P) (ρ : Rho P) : Ev SrcAt (evalT E J loaded n t ρ) :=
  ((lg_src hE).evalT n t ρ (Tm.Der.all t) (RhoDer.all ρ)).1

theorem src_evalDs (hE : EnvSrc E) (n : Nat) (ds : List (Dl P)) (ρ : Rho P) : Ev SrcAt (evalDs E J loaded n ds ρ) :=
  ((lg_src hE).evalDs n ds ρ (fun d _ => Dl.Der.all d) (RhoDer.all ρ)).1

end SvelteReactivity.Pkg04State06
