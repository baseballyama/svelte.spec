/-
  Annex D.1, package 06-props-06: the other readers of a state proxy, and the evaluation itself, which emits no warning.

  Requirement ids: props.mutate.proxy, bindable.mutation, props.mutate.warning (sec-props-mutation, sec-bindable).

  `Pkg06Props06Effects.lean` says that the readers of the property that a mutation assigns are updated. An assignment to a state proxy changes more state than that:

  * `proxy_new_key_schedules`: a property that the object did not have: what reads the keys depends on [[Version]];
  * `proxy_index_length_schedules`: an index at or beyond the end of an array: what reads its `length`;
  * `proxy_length_schedules`, `proxy_removed_schedules`: `length` of an array: what reads it, and what reads an element that the assignment removes;
  * `keepW_plain`, `mutation_bound_none`, `mutation_production_none`: the evaluation emits no warning, so that a mutation of a bound prop, or one in production mode, emits none at all.

  Clause references: sec-props-mutation, sec-bindable, sec-stateproxyset, sec-internalset, sec-markreactions.
-/
import SvelteReactivity.Pkg06Props06Effects
import SvelteReactivity.Pkg15Components04Element

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SvelteReactivity.Pkg06Props06

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05

variable {P : Type} [DecidableEq P] {E : Env P}

/-! ### Changes -/

/-- A run changes a source, or leaves its value. -/
theorem same_or_changes {S α : Type} (eq : Nat → S → S → Bool) (x : Nat) : ∀ (p : Prg S α) (σ : Nat → S), (p.exec eq σ).2.2 x = σ x ∨ p.Changes eq x σ
  | .ret _, _ => .inl rfl
  | .get s k, σ => same_or_changes eq x (k (σ s)) σ
  | .peek s k, σ => same_or_changes eq x (k (σ s)) σ
  | .set t v k, σ => by
    by_cases h : t = x ∧ eq t v (σ t) = false
    · exact .inr (.inl h)
    · have hv : (if eq t v (σ t) = true then σ else fset σ t v) x = σ x := by
        split
        · rfl
        · rename_i hn; exact fset_ne _ _ (fun hx => h ⟨hx.symm, by simpa using hn⟩)
      rcases same_or_changes eq x k (if eq t v (σ t) = true then σ else fset σ t v) with h1 | h1
      · exact .inl (h1.trans hv)
      · exact .inr (.inr h1)

section seq
variable {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {eq : Nat → SV P → SV P → Bool} {σ σ1 : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))} {x : Nat}

/-- A sequence changes a source if its second operation does, from the memory and the values that the first one leaves. That may be shown with the value that the source had before: if the first operation
  changed it, the sequence does. -/
theorem bindR_changes (hm : (m h).exec eq σ = (.ok a h1, A, σ1)) (hf : σ1 x = σ x → (f a h1).Changes eq x σ1) : (M.bind m f h).Changes eq x σ := by
  rcases same_or_changes eq x (m h) σ with h2 | h2
  · rw [hm] at h2
    refine Rows46Fin.changes_bind_right eq x _ σ (m h) ?_
    rw [hm]; exact hf h2
  · exact Prg.Changes.bind eq x _ σ _ h2

theorem bindL_changes (hm : (m h).Changes eq x σ) : (M.bind m f h).Changes eq x σ := Prg.Changes.bind eq x _ σ _ hm
end seq

/-- **The Sets of a program outside reactions that change a source schedule its readers**, direct or through deriveds. -/
theorem setAll_changes {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) {α : Type} {s e : Nat} (he : e < g.nEff) : ∀ (p : Prg (SV P) α) (st : St (SV P)), Reachable g st →
    st.live e = true → e ∉ st.held → EffDependsOn st (.src s) e → p.Changes g.srcEquals s st.src.val → e ∈ (setAll g (setsOf (p.exec g.srcEquals st.src.val).2.1) st).sched
  | .ret _, _, _, _, _, _, hc => hc.elim
  | .get t k, st, hr, hl, hh, hd, hc => setAll_changes hgr hrm he (k (st.src.val t)) st hr hl hh hd hc
  | .peek t k, st, hr, hl, hh, hd, hc => setAll_changes hgr hrm he (k (st.src.val t)) st hr hl hh hd hc
  | .set t v k, st, hr, hl, hh, hd, hc => by
    simp only [Prg.exec, setsOf, setAll]
    rcases hc with ⟨rfl, hne⟩ | hc
    · exact setAll_sched_mono _ _ (propagation_effects hgr hrm hr t v (by rw [hne]; simp) e he hl hh hd).2
    · obtain ⟨a1, a2, _⟩ := set_life g st t v
      have := setAll_changes hgr hrm he k (set g st t v) (.set t v hr) (by simp only [St.live, a1, a2]; exact hl) (by rw [set_held]; exact hh)
        (dependsOn_set st t v hd) (by rw [set_src_val_eq]; exact hc)
      rw [set_src_val_eq] at this
      exact this

theorem top_changes_schedules {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (body : M P Unit) {st : St (SV P)} (hr : Reachable g st) {h : H P} (hm : st.src.val cell = .mem h)
    {s e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e) (hc : (body (endRun h)).Changes g.srcEquals s st.src.val) :
    e ∈ (topRun g (top body) st).sched := by
  rw [top_acts _ st h hm]
  exact set_sched_mono _ _ _ (setAll_changes hgr hrm he _ st hr hl hh hd hc)

/-- What StateProxySet changes, the mutation changes. -/
theorem mutate_changes (hE : EnvQuiet E) {I : Inst P} (hA : ∀ k, QuietOp (propGet I.args k)) {m : Mutation P} (hu : m.upd.Quiet) {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P}
    {h h2 : H P} {o v : XJ P} (hc : Computes E eq σ I.args m h o v h2) {i : Nat} (hi : proxyOf E o = some i) {x : Nat} (hx : (psetX E i m.last.key v h2).Changes eq x σ) :
    (mutate E I m h).Changes eq x σ := by
  obtain ⟨h1, c1, c2⟩ := hc
  obtain ⟨B1, e1, _, _⟩ := QuietOp.run (quiet_receiver hA hE m) c1
  obtain ⟨B2, e2, _, _⟩ := QuietOp.run (quiet_upd hE hu o m.last.key) c2
  unfold mutate plain
  refine bindL_changes (bindR_changes e1 (fun _ => bindR_changes e2 (fun _ => ?_)))
  rw [putMember_proxy hi]
  exact bindL_changes hx

/-! ### The parts of StateProxySet -/

/-- A later memory in which the proxy `i` has the record `r`, with sources added. -/
structure Later (i : Nat) (r : PR P) (h h' : H P) : Prop where
  ext : Ext h h'
  objs : h'.objs = h.objs
  prx : ∃ l, prxAt h' i = some { r with sources := r.sources ++ l }

theorem Later.refl {i : Nat} {r : PR P} {h : H P} (hp : prxAt h i = some r) : Later i r h h := ⟨.refl h, rfl, [], by simpa using hp⟩

theorem Later.src {i : Nat} {r r' : PR P} {h h' : H P} (hl : Later i r h h') (hp : prxAt h' i = some r') :
    r'.version = r.version ∧ r'.isArray = r.isArray ∧ r'.target = r.target ∧ ∀ k s, srcOf r.sources k = some s → srcOf r'.sources k = some s := by
  obtain ⟨l, h1⟩ := hl.prx
  rw [hp] at h1; cases h1
  exact ⟨rfl, rfl, rfl, fun k s hs => Rows46Gap.srcOf_app_some _ _ k s hs⟩

theorem Later.trans {i : Nat} {r r' : PR P} {h h1 h2 : H P} (a : Later i r h h1) (hp : prxAt h1 i = some r') (b : Later i r' h1 h2) : Later i r h h2 := by
  obtain ⟨l, h3⟩ := a.prx
  obtain ⟨l', h4⟩ := b.prx
  rw [hp] at h3; cases h3
  exact ⟨a.ext.trans b.ext, b.objs.trans a.objs, l ++ l', by rw [h4]; simp⟩

theorem later_proxify (v : XJ P) {i : Nat} {r : PR P} {h : H P} (hp : prxAt h i = some r) : ∃ pv h', proxify E v h = .ret (.ok pv h') ∧ Later i r h h' := by
  obtain ⟨w, h', t, h1, h2, h3, _⟩ := Pkg15Components04.proxify_objs E v h
  refine ⟨w, h', h1, ?_, h2, [], ?_⟩
  · have := ((QuietOp.proxifyO E (inReaction h) v).quiet (fun _ _ _ => true) (fun _ => .missing) h).2.2
    have h1' : proxifyO E (inReaction h) v h = .ret (.ok w h') := h1
    rw [h1'] at this; exact this
  · unfold prxAt at hp ⊢
    rw [h3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1, hp]; simp

theorem later_added {i : Nat} {r : PR P} {h : H P} (hp : prxAt h i = some r) (k : PKey) (v : SV P) : Later i r h (Rows46Fin.addedMem h i r k v) := by
  refine ⟨⟨⟨[], by simp [Rows46Fin.addedMem]⟩, fun j q hq => ?_, rfl, Nat.le_succ _, ⟨[(h.nsrc, v)], rfl, by simp⟩⟩, rfl, _, Rows46Fin.addedMem_prx h i r k v hp⟩
  by_cases hj : j = i
  · subst hj; rw [hp] at hq; cases hq; exact ⟨_, Rows46Fin.addedMem_prx h j r k v hp, rfl⟩
  · refine ⟨q, ?_, rfl⟩
    show (lset h.prx i _)[j]? = some q
    rw [lset_getElem?_ne _ _ _ _ hj]; exact hq

theorem setS_run (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) : ∃ A σ1, (M.setS s v h).exec eq σ = (.ok () h, A, σ1) :=
  ⟨_, _, Prod.ext (Rows46Fin.setS_res eq σ h s v) rfl⟩

theorem setSrc_run (O : POracle P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) : ∃ A σ1, (setSrc O s v h).exec eq σ = (.ok () h, A, σ1) := by
  unfold setSrc; simp only [Prg.exec]; split <;> exact ⟨_, _, rfl⟩

theorem bump_run (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (r : PR P) : ∃ A σ1, (bumpVersion r h).exec eq σ = (.ok () h, A, σ1) :=
  ⟨_, _, Prod.ext (Rows46Fin.bumpVersion_exec eq σ h r).1 rfl⟩

theorem extendLen_run (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (r : PR P) (k : PKey) : ∃ A σ1, (extendLen E r k h).exec eq σ = (.ok () h, A, σ1) := by
  cases k with
  | idx n =>
    cases hs : srcOf r.sources PKey.length with
    | none => exact ⟨[], σ, by simp only [extendLen, hs]; rfl⟩
    | some ls =>
      cases ha : r.isArray with
      | false => exact ⟨[], σ, by simp only [extendLen, hs, ha, Bool.false_eq_true, ite_false]; rfl⟩
      | true =>
        simp only [extendLen, hs, ha, ite_true, M.bind_eq, M.pure_eq]
        by_cases hc : n ≥ lenOfSV E (M.resolve h ls (σ ls))
        · obtain ⟨A, σ1, h1⟩ := setS_run eq σ h ls (.js (.prim (E.O.ofNat (n + 1))))
          refine ⟨.peek ls :: A, σ1, ?_⟩
          simp only [M.bind, M.peekS, Prg.bind, Prg.exec, hc, ite_true, h1]
        · refine ⟨[.peek ls], σ, ?_⟩
          simp only [M.bind, M.peekS, Prg.bind, Prg.exec, hc, ite_false, M.pure]
          rfl
  | str x => exact ⟨[], σ, by simp only [extendLen]; rfl⟩
  | sym x => exact ⟨[], σ, by simp only [extendLen]; rfl⟩

/-! ### A property that the object did not have -/

/-- The key is not a property of the state proxy: it has no source, or a source that holds `~missing~`; the target does not have it, and nothing that the target inherits makes the assignment fail. -/
structure NewKey (E : Env P) (h : H P) (σ : Nat → SV P) (r : PR P) (k : PKey) : Prop where
  missing : ∀ s, srcOf r.sources k = some s → cur h σ s = .missing
  own : tGop E h.objs r.target k = none
  inherited : inhIgnored E h.objs r.target k = false

/-- StateProxySet for a new key ends with the steps 10.a and 10.b, from a later memory. A source that they change, given the value that it had at the start, is changed by the assignment. -/
theorem newKey_tail {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {k : PKey} {x : Nat} (hp : prxAt h i = some r) (hrx : h.rx = none)
    (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hn : NewKey E h σ r k) (v : XJ P)
    (ht : ∀ r' h' σ', prxAt h' i = some r' → Later i r h h' → σ' x = σ x → (M.bind (extendLen E r' k) (fun _ => bumpVersion r') h').Changes eq x σ') :
    (psetX E i k v h).Changes eq x σ := by
  have hc : checkMutation r.version h = .ret (.ok () h) := by simp [checkMutation, hrx]
  have hcx : (checkMutation r.version h).exec eq σ = (.ok () h, [], σ) := by rw [hc]; rfl
  have tail : ∀ (h' : H P) (σ' : Nat → SV P), Later i r h h' → σ' x = σ x →
      (M.bind (M.getH : M P (H P)) (fun h => match prxAt h i with
        | some r' => M.bind (extendLen E r' k) (fun _ => bumpVersion r')
        | none => M.pure ()) h').Changes eq x σ' := by
    intro h' σ' hl hx
    obtain ⟨l, hl'⟩ := hl.prx
    refine bindR_changes (a := h') (h1 := h') (A := []) (σ1 := σ') rfl (fun _ => ?_)
    rw [hl']
    exact ht _ h' σ' hl' hl hx
  cases hs : srcOf r.sources k with
  | some s =>
    have hpx : psetX E i k v h = M.bind (checkMutation r.version) (fun _ => psetHit E i r k s v) h := by
      unfold psetX; simp only [hp, hs, hk, ite_false]
    rw [hpx]
    refine bindR_changes hcx (fun _ => ?_)
    unfold psetHit
    refine bindR_changes (a := cur h σ s) (h1 := h) (A := [.peek s]) (σ1 := σ) rfl (fun _ => ?_)
    obtain ⟨pv, h1, e1, l1⟩ := later_proxify (E := E) v hp
    refine bindR_changes (a := pv) (h1 := h1) (A := []) (σ1 := σ) (by rw [e1]; rfl) (fun _ => ?_)
    obtain ⟨A, σ1, e2⟩ := setSrc_run E.O eq σ h1 s (.js pv)
    refine bindR_changes e2 (fun hx => ?_)
    refine bindR_changes (a := h1) (h1 := h1) (A := []) (σ1 := σ1) rfl (fun _ => ?_)
    have hcs : callSetter E i r k v h1.objs = M.pure () := by
      unfold callSetter; rw [l1.objs, hn.own]
    rw [hcs]
    refine bindR_changes (a := ()) (h1 := h1) (A := []) (σ1 := σ1) rfl (fun _ => ?_)
    rw [ite_eq_left (hn.missing s hs)]
    exact tail h1 σ1 l1 hx
  | none =>
    have hpx : psetX E i k v h = pset E i k v h := by unfold psetX; simp only [hp, hs]
    rw [hpx]
    simp only [pset, hp, M.bind_eq, M.pure_eq]
    refine bindR_changes hcx (fun _ => ?_)
    refine bindR_changes (a := h) (h1 := h) (A := []) (σ1 := σ) rfl (fun _ => ?_)
    simp only [hk, ite_false, hn.own, hn.inherited, Option.isSome_none, Bool.or_self]
    simp only [psetTail, hs, M.bind_eq, M.pure_eq]
    have l0 := later_added hp k (.js .undef)
    have hp1 := Rows46Fin.addedMem_prx h i r k (.js .undef) hp
    obtain ⟨pv, h1, e1, l1⟩ := later_proxify (E := E) v hp1
    obtain ⟨A, σ1, e2⟩ := setS_run eq σ h1 h.nsrc (.js pv)
    have l2 := l0.trans hp1 l1
    refine bindR_changes (a := h.nsrc) (h1 := Rows46Fin.addedMem h i r k (.js .undef)) (A := []) (σ1 := σ) (by rw [Rows46Fin.createProp_top h i r k _ hp hrx]; rfl) (fun _ => ?_)
    refine bindR_changes (a := pv) (h1 := h1) (A := []) (σ1 := σ) (by rw [e1]; rfl) (fun _ => ?_)
    refine bindR_changes e2 (fun hx => ?_)
    refine bindR_changes (a := false) (h1 := h1) (A := []) (σ1 := σ1) rfl (fun _ => ?_)
    refine bindR_changes (a := h1) (h1 := h1) (A := []) (σ1 := σ1) rfl (fun _ => ?_)
    simp only [l2.objs, hn.own, Bool.not_false, ite_true]
    exact tail h1 σ1 l2 hx

/-- **Adding a property changes [[Version]]**, for a key that never had a source and for one that was deleted. -/
theorem newKey_version {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {k : PKey} (hp : prxAt h i = some r) (hrx : h.rx = none)
    (hk : ¬ (r.isArray = true ∧ k = PKey.length)) (hn : NewKey E h σ r k) (hv : r.version < h.nsrc) (v : XJ P) : (psetX E i k v h).Changes eq r.version σ := by
  refine newKey_tail hp hrx hk hn v (fun r' h' σ' hp' hl _ => ?_)
  obtain ⟨h1, _⟩ := hl.src hp'
  obtain ⟨A, σ1, e1⟩ := extendLen_run (E := E) eq σ' h' r' k
  refine bindR_changes e1 (fun _ => ?_)
  rw [← h1]
  refine Pkg15Components04.bump_changes eq r' σ1 h' (by rw [h1]; exact Nat.lt_of_lt_of_le hv hl.ext.nsrc) (fun n w hw => ?_)
  rw [hEq] at hw
  cases w <;> simp_all [svEq]

/-- The numbers of different lengths are different, and ToUint32 gives the length (ECMA-262, for the lengths of arrays). -/
structure Lengths (E : Env P) : Prop where
  strict : ∀ a b, E.O.strictEq (E.O.ofNat a) (E.O.ofNat b) = decide (a = b)
  toU32 : ∀ a, a < 2 ^ 32 → E.O.toU32 (E.O.ofNat a) = a

/-- A Set of `length` to another length is a change. -/
theorem setLen_changes (hN : Lengths E) {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {σ : Nat → SV P} {h : H P} {ls a b : Nat} (hs : ls < h.nsrc)
    (hc : cur h σ ls = .js (.prim (E.O.ofNat a))) (hab : b ≠ a) : (M.setS ls (.js (.prim (E.O.ofNat b))) h).Changes eq ls σ := by
  have hne : svEq E.O (.js (.prim (E.O.ofNat b))) (.js (.prim (E.O.ofNat a))) = false := by
    show E.O.strictEq (E.O.ofNat b) (E.O.ofNat a) = false
    rw [hN.strict]; simpa using hab
  have hobj : E.O.ofNat a ≠ E.O.ofNat b := fun hh => by
    have h1 := hN.strict b a
    have h2 := hN.strict b b
    rw [hh, h2] at h1
    simp [hab] at h1
  refine Pkg15Components04.setS_changes eq ls _ σ h hs ?_ (fun hu => ?_)
  · rw [hEq]
    unfold cur at hc
    cases hx : σ ls with
    | unset => exact svEq_unset _ _
    | _ => rw [hx] at hc; simp only [M.resolve] at hc; rw [hc]; exact hne
  · unfold cur at hc
    rw [hu] at hc; simp only [M.resolve] at hc
    rw [hc]; simpa using hobj

/-- **Assigning an index at or beyond the end of an array changes its `length`.** -/
theorem newIndex_length (hN : Lengths E) {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {j a ls : Nat} (hp : prxAt h i = some r)
    (hrx : h.rx = none) (harr : r.isArray = true) (hn : NewKey E h σ r (.idx j)) (hls : srcOf r.sources PKey.length = some ls) (hs : ls < h.nsrc)
    (hc : cur h σ ls = .js (.prim (E.O.ofNat a))) (ha : a < 2 ^ 32) (haj : a ≤ j) (v : XJ P) : (psetX E i (.idx j) v h).Changes eq ls σ := by
  refine newKey_tail hp hrx (by simp [PKey.length]) hn v (fun r' h' σ' hp' hl hx => ?_)
  obtain ⟨_, h2, _, h3⟩ := hl.src hp'
  have hc' : cur h' σ' ls = .js (.prim (E.O.ofNat a)) := by
    have : cur h' σ' ls = cur h' σ ls := by unfold cur; rw [hx]
    rw [this, hl.ext.cur σ hs, hc]
  refine bindL_changes ?_
  simp only [extendLen, h3 _ _ hls, h2, harr, ite_true, M.bind_eq, M.pure_eq]
  refine bindR_changes (a := cur h' σ' ls) (h1 := h') (A := [.peek ls]) (σ1 := σ') rfl (fun _ => ?_)
  have hle : j ≥ lenOfSV E (cur h' σ' ls) := by rw [hc']; simp only [lenOfSV]; rw [hN.toU32 a ha]; exact haj
  rw [ite_eq_left hle]
  exact setLen_changes hN hEq (Nat.lt_of_lt_of_le hs hl.ext.nsrc) hc' (by omega)

/-! ### `length` of an array -/

theorem truncOne_run (eq : Nat → SV P → SV P → Bool) {i : Nat} {r : PR P} {h : H P} (hp : prxAt h i = some r) (hrx : h.rx = none) (n : Nat) (σ : Nat → SV P) :
    ∃ b h' A σ1, (truncOne E i n h).exec eq σ = (.ok b h', A, σ1) ∧ Later i r h h' := by
  unfold truncOne
  simp only [hp]
  cases hs : srcOf r.sources (.idx n) with
  | some s =>
    obtain ⟨A, σ1, e1⟩ := setS_run eq σ h s .missing
    refine ⟨decide (cur h σ s ≠ .missing), h, .peek s :: A, σ1, ?_, .refl hp⟩
    dsimp only
    rw [bind_ok (a := cur h σ s) (h1 := h) (A := [.peek s]) (σ1 := σ) rfl, bind_ok e1]
    simp [M.pure, Prg.exec]
  | none =>
    dsimp only
    split
    · refine ⟨true, Rows46Fin.addedMem h i r (.idx n) .missing, [], σ, ?_, later_added hp (.idx n) .missing⟩
      rw [bind_ok (a := h.nsrc) (h1 := Rows46Fin.addedMem h i r (.idx n) .missing) (A := []) (σ1 := σ) (by rw [Rows46Fin.createProp_top h i r _ _ hp hrx]; rfl)]
      rfl
    · exact ⟨false, h, [], σ, rfl, .refl hp⟩

theorem truncate_run (eq : Nat → SV P → SV P → Bool) {i : Nat} : ∀ (ns : List Nat) {r : PR P} {h : H P}, prxAt h i = some r → h.rx = none → ∀ (σ : Nat → SV P),
    ∃ b h' A σ1, (truncate E i ns h).exec eq σ = (.ok b h', A, σ1) ∧ Later i r h h'
  | [], _, h, hp, _, σ => ⟨false, h, [], σ, rfl, .refl hp⟩
  | n :: ns, r, h, hp, hrx, σ => by
    obtain ⟨b, h1, A, σ1, e1, l1⟩ := truncOne_run (E := E) eq hp hrx n σ
    obtain ⟨l, hp1⟩ := l1.prx
    obtain ⟨b', h2, A', σ2, e2, l2⟩ := truncate_run eq ns hp1 (l1.ext.rx.trans hrx) σ1
    refine ⟨b || b', h2, A ++ A', σ2, ?_, l1.trans hp1 l2⟩
    simp only [truncate, M.bind_eq, M.pure_eq]
    rw [bind_ok e1, bind_ok e2]
    simp only [M.pureStd_app, Prg.exec, List.append_nil]

/-- The removal of the elements changes the source of each of them that has a value. -/
theorem truncate_changes {eq : Nat → SV P → SV P → Bool} (hEq : Strict E eq) {i j s : Nat} : ∀ (ns : List Nat) {r : PR P} {h : H P}, prxAt h i = some r → h.rx = none →
    srcOf r.sources (.idx j) = some s → s < h.nsrc → ∀ (σ : Nat → SV P), cur h σ s ≠ .missing → j ∈ ns → (truncate E i ns h).Changes eq s σ
  | [], _, _, _, _, _, _, _, _, hj => nomatch hj
  | n :: ns, r, h, hp, hrx, hsr, hs, σ, hc, hj => by
    simp only [truncate, M.bind_eq, M.pure_eq]
    by_cases hjn : j = n
    · subst hjn
      refine bindL_changes ?_
      unfold truncOne
      simp only [hp, hsr]
      refine bindR_changes (a := cur h σ s) (h1 := h) (A := [.peek s]) (σ1 := σ) rfl (fun _ => bindL_changes ?_)
      refine Pkg15Components04.setS_changes eq s .missing σ h hs ?_ (fun hu => ?_)
      · rw [hEq]
        unfold cur at hc
        cases hx : σ s with
        | missing => rw [hx] at hc; exact absurd rfl hc
        | _ => rfl
      · unfold cur at hc; rw [hu] at hc; exact hc
    · obtain ⟨b, h1, A, σ1, e1, l1⟩ := truncOne_run (E := E) eq hp hrx n σ
      obtain ⟨l, hp1⟩ := l1.prx
      refine bindR_changes e1 (fun hx => bindL_changes ?_)
      refine truncate_changes hEq ns hp1 (l1.ext.rx.trans hrx) ((l1.src hp1).2.2.2 _ _ hsr) (Nat.lt_of_lt_of_le hs l1.ext.nsrc) σ1 ?_ ?_
      · have : cur h1 σ1 s = cur h1 σ s := by unfold cur; rw [hx]
        rw [this, l1.ext.cur σ hs]; exact hc
      · rcases List.mem_cons.mp hj with h2 | h2
        · exact absurd h2 hjn
        · exact h2

section len
variable {eq : Nat → SV P → SV P → Bool} {σ : Nat → SV P} {h : H P} {i : Nat} {r : PR P} {ls a : Nat} {q : P}

/-- StateProxySet for `length` of an array: the check, the removal of the elements from the new length to the old one, [[Version]], and the source of `length`. -/
theorem psetX_length (hp : prxAt h i = some r) (harr : r.isArray = true) (hls : srcOf r.sources PKey.length = some ls) :
    psetX E i PKey.length (.prim q) h = (M.bind (checkMutation r.version) (fun _ => M.bind M.getH (fun h0 => M.bind (toLen E (.prim q)) (fun n => M.bind (M.peekS ls) (fun l =>
      M.bind (truncate E i (List.range' n (lenOfSV E l - n))) (fun removed => M.bind (if removed then bumpVersion r else M.pure ()) (fun _ =>
        psetTail E i r PKey.length (.prim (E.O.ofNat n)) ((tGop E h0.objs r.target PKey.length).isSome || inhIgnored E h0.objs r.target PKey.length)))))))) h := by
  unfold psetX
  simp only [hp, hls, harr, and_self, ite_true, pset, M.bind_eq, M.pure_eq]
  refine congrFun (congrArg (M.bind _) (funext fun _ => congrArg (M.bind _) (funext fun _ => congrArg (M.bind _) (funext fun _ => congrArg (M.bind _) (funext fun _ => congrArg (M.bind _)
    (funext fun removed => ?_)))))) h
  cases removed <;> rfl

theorem toLen_run (hq : E.O.numIs q (E.O.toU32 q) = true) : (toLen E (.prim q) h).exec eq σ = (.ok (E.O.toU32 q) h, [], σ) := by
  simp only [toLen, hq, ite_true]; rfl

/-- **Assigning another length to `length` changes it.** -/
theorem length_changes (hN : Lengths E) (hEq : Strict E eq) (hp : prxAt h i = some r) (hrx : h.rx = none) (harr : r.isArray = true) (hls : srcOf r.sources PKey.length = some ls)
    (hs : ls < h.nsrc) (hc : cur h σ ls = .js (.prim (E.O.ofNat a))) (hq : E.O.numIs q (E.O.toU32 q) = true) (hqa : E.O.toU32 q ≠ a) :
    (psetX E i PKey.length (.prim q) h).Changes eq ls σ := by
  rw [psetX_length hp harr hls]
  have hcx : (checkMutation r.version h).exec eq σ = (.ok () h, [], σ) := by simp [checkMutation, hrx, Prg.exec]
  refine bindR_changes hcx (fun _ => bindR_changes (a := h) (h1 := h) (A := []) (σ1 := σ) rfl (fun _ => bindR_changes (toLen_run hq) (fun _ =>
    bindR_changes (a := cur h σ ls) (h1 := h) (A := [.peek ls]) (σ1 := σ) rfl (fun _ => ?_))))
  obtain ⟨b, h1, A, σ1, e1, l1⟩ := truncate_run (E := E) eq (List.range' (E.O.toU32 q) (lenOfSV E (cur h σ ls) - E.O.toU32 q)) hp hrx σ
  refine bindR_changes e1 (fun hx1 => ?_)
  have hb : ∃ A σ2, ((if b then bumpVersion r else M.pure ()) h1).exec eq σ1 = (.ok () h1, A, σ2) := by
    cases b
    · exact ⟨[], σ1, rfl⟩
    · exact bump_run eq σ1 h1 r
  obtain ⟨A2, σ2, e2⟩ := hb
  refine bindR_changes e2 (fun hx2 => ?_)
  simp only [psetTail, hls, M.bind_eq, M.pure_eq]
  have hcur : cur h1 σ2 ls = .js (.prim (E.O.ofNat a)) := by
    have : cur h1 σ2 ls = cur h1 σ ls := by unfold cur; rw [hx2, hx1]
    rw [this, l1.ext.cur σ hs, hc]
  refine bindR_changes (a := cur h1 σ2 ls) (h1 := h1) (A := [.peek ls]) (σ1 := σ2) rfl (fun _ => ?_)
  have hpr : proxify E (.prim (E.O.ofNat (E.O.toU32 q))) h1 = .ret (.ok (.prim (E.O.ofNat (E.O.toU32 q))) h1) := by
    simp [proxify, proxifyO, isStateProxy, kindOf, M.pure, M.pureStd_app]
  refine bindR_changes (a := .prim (E.O.ofNat (E.O.toU32 q))) (h1 := h1) (A := []) (σ1 := σ2) (by rw [hpr]; rfl) (fun _ => bindL_changes ?_)
  exact setLen_changes hN hEq (Nat.lt_of_lt_of_le hs l1.ext.nsrc) hcur hqa

/-- **Assigning a smaller length to `length` changes the elements that it removes.** -/
theorem removed_changes (hN : Lengths E) (hEq : Strict E eq) (hp : prxAt h i = some r) (hrx : h.rx = none) (harr : r.isArray = true) (hls : srcOf r.sources PKey.length = some ls)
    (hc : cur h σ ls = .js (.prim (E.O.ofNat a))) (ha : a < 2 ^ 32) (hq : E.O.numIs q (E.O.toU32 q) = true) {j s : Nat} (hj : E.O.toU32 q ≤ j) (hja : j < a)
    (hsr : srcOf r.sources (.idx j) = some s) (hs : s < h.nsrc) (hv : cur h σ s ≠ .missing) : (psetX E i PKey.length (.prim q) h).Changes eq s σ := by
  rw [psetX_length hp harr hls]
  have hcx : (checkMutation r.version h).exec eq σ = (.ok () h, [], σ) := by simp [checkMutation, hrx, Prg.exec]
  refine bindR_changes hcx (fun _ => bindR_changes (a := h) (h1 := h) (A := []) (σ1 := σ) rfl (fun _ => bindR_changes (toLen_run hq) (fun _ =>
    bindR_changes (a := cur h σ ls) (h1 := h) (A := [.peek ls]) (σ1 := σ) rfl (fun _ => bindL_changes ?_))))
  refine truncate_changes hEq _ hp hrx hsr hs σ hv ?_
  have hL : lenOfSV E (cur h σ ls) = a := by rw [hc]; exact hN.toU32 a ha
  rw [hL, List.mem_range'_1]
  omega
end len

/-! ### On the machine -/

section machine
variable {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hO : Strict E g.srcEquals) (hE : EnvQuiet E) {I : Inst P} (hA : ∀ k, QuietOp (propGet I.args k)) {m : Mutation P}
  (hu : m.upd.Quiet) {st : St (SV P)} (hr : Reachable g st) {h h2 : H P} (hm : st.src.val cell = .mem h) {o v : XJ P} (hc : Computes E g.srcEquals st.src.val I.args m (endRun h) o v h2)
  {i : Nat} (hi : proxyOf E o = some i) {r : PR P} (hp : prxAt h2 i = some r)
include hgr hrm hO hE hA hu hr hm hc hi hp

theorem computes_rx : h2.rx = none := (mutate_run hE hA hu hc).1.rx.trans rfl

/-- **A mutation that adds a property to a state proxy updates everything that reads the keys of the object** (props.mutate.proxy). In every reachable state, let a component evaluate an assignment or an update expression rooted at a prop,
  whose object is the state proxy `i`, and which does not have the property (`NewKey`): it never had it, or it was deleted. Then every live effect that depends on [[Version]] of the proxy, as what enumerates its keys does, is scheduled, in whatever component. -/
theorem proxy_new_key_schedules (hk : ¬ (r.isArray = true ∧ m.last.key = PKey.length)) (hn : NewKey E h2 st.src.val r m.last.key) (hv : r.version < h2.nsrc)
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src r.version) e) : e ∈ (topRun g (top (mutate E I m)) st).sched :=
  top_changes_schedules hgr hrm _ hr hm he hl hh hd (mutate_changes hE hA hu hc hi (newKey_version hO hp (computes_rx hgr hrm hO hE hA hu hr hm hc hi hp) hk hn hv v))

/-- **A mutation that assigns an index at or beyond the end of an array updates what reads its `length`** (props.mutate.proxy). -/
theorem proxy_index_length_schedules (hN : Lengths E) (harr : r.isArray = true) {j a ls : Nat} (hk : m.last.key = .idx j) (hn : NewKey E h2 st.src.val r (.idx j)) (hls : srcOf r.sources PKey.length = some ls)
    (hs : ls < h2.nsrc) (hcur : cur h2 st.src.val ls = .js (.prim (E.O.ofNat a))) (ha : a < 2 ^ 32) (haj : a ≤ j)
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src ls) e) : e ∈ (topRun g (top (mutate E I m)) st).sched :=
  top_changes_schedules hgr hrm _ hr hm he hl hh hd (mutate_changes hE hA hu hc hi (by
    rw [hk]; exact newIndex_length hN hO hp (computes_rx hgr hrm hO hE hA hu hr hm hc hi hp) harr hn hls hs hcur ha haj v))

/-- **A mutation that assigns another length to `length` of an array updates what reads it** (props.mutate.proxy), the case that `proxy_mutation_schedules` leaves out. -/
theorem proxy_length_schedules (hN : Lengths E) (harr : r.isArray = true) {a ls : Nat} {q : P} (hk : m.last.key = PKey.length) (hvq : v = .prim q) (hq : E.O.numIs q (E.O.toU32 q) = true)
    (hls : srcOf r.sources PKey.length = some ls) (hs : ls < h2.nsrc) (hcur : cur h2 st.src.val ls = .js (.prim (E.O.ofNat a))) (hqa : E.O.toU32 q ≠ a)
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src ls) e) : e ∈ (topRun g (top (mutate E I m)) st).sched :=
  top_changes_schedules hgr hrm _ hr hm he hl hh hd (mutate_changes hE hA hu hc hi (by
    rw [hk, hvq]; exact length_changes hN hO hp (computes_rx hgr hrm hO hE hA hu hr hm hc hi hp) harr hls hs hcur hq hqa))

/-- **A mutation that makes an array shorter updates what reads an element that it removes** (props.mutate.proxy). -/
theorem proxy_removed_schedules (hN : Lengths E) (harr : r.isArray = true) {a ls : Nat} {q : P} (hk : m.last.key = PKey.length) (hvq : v = .prim q) (hq : E.O.numIs q (E.O.toU32 q) = true)
    (hls : srcOf r.sources PKey.length = some ls) (hcur : cur h2 st.src.val ls = .js (.prim (E.O.ofNat a))) (ha : a < 2 ^ 32) {j s : Nat} (hj : E.O.toU32 q ≤ j) (hja : j < a)
    (hsr : srcOf r.sources (.idx j) = some s) (hs : s < h2.nsrc) (hv : cur h2 st.src.val s ≠ .missing)
    {e : Nat} (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : EffDependsOn st (.src s) e) : e ∈ (topRun g (top (mutate E I m)) st).sched :=
  top_changes_schedules hgr hrm _ hr hm he hl hh hd (mutate_changes hE hA hu hc hi (by
    rw [hk, hvq]; exact removed_changes hN hO hp (computes_rx hgr hrm hO hE hA hu hr hm hc hi hp) harr hls hcur ha hq hj hja hsr hs hv))

end machine

/-! ### The evaluation emits no warning -/

/-- Proves `KeepW` of a composite operation from the hypotheses and the lemmas in the context: sequences and branches. -/
syntax "keepw" : tactic
macro_rules
  | `(tactic| keepw) => `(tactic| repeat' (first
      | with_reducible exact KeepW.pure _
      | with_reducible exact KeepW.pure' _
      | with_reducible exact KeepW.throw _
      | with_reducible exact KeepW.getH
      | with_reducible exact KeepW.getS _
      | with_reducible exact KeepW.peekS _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | with_reducible refine KeepW.bind ?_ (fun _ => ?_)
      | split))

namespace KeepW

theorem setS (s : Nat) (v : SV P) : KeepW (M.setS s v : M P Unit) := by
  intro h; unfold M.setS; intro w; dsimp only; split
  · exact rfl
  · exact rfl

theorem setSrc (O : POracle P) (s : Nat) (v : SV P) : KeepW (Pkg04State05.setSrc O s v : M P Unit) := by
  intro h; unfold Pkg04State05.setSrc; intro w; dsimp only; split
  · exact rfl
  · exact rfl

theorem setSafe (O : POracle P) (s : Nat) (v : XJ P) : KeepW (Pkg06Props06.setSafe O s v : M P Unit) := by
  intro h; unfold Pkg06Props06.setSafe; intro w; dsimp only; split
  · exact rfl
  · exact rfl

theorem checkMutation (s : Nat) : KeepW (StateExt.checkMutation s : M P Unit) := by
  intro h
  rcases checkMutation_cases s h with h1 | h1
  · rw [h1]; exact rfl
  · rw [h1]; exact rfl

theorem proxify (v : XJ P) : KeepW (StateExt.proxify E v) := of_mem (F := fun h => StateExt.proxifyO E (inReaction h) v) (fun h => proxifyO E _ v)

theorem bumpVersion (r : PR P) : KeepW (StateExt.bumpVersion r : M P Unit) := bind (peekS _) (fun _ => setS _ _)

theorem extendLen (r : PR P) (k : PKey) : KeepW (StateExt.extendLen E r k) := by
  unfold StateExt.extendLen
  split
  · split
    · refine bind (peekS _) (fun _ => ?_)
      split
      · exact setS _ _
      · exact pure' _
    · exact pure' _
  · exact pure' _

theorem truncOne (i n : Nat) : KeepW (StateExt.truncOne E i n) := by
  intro h
  unfold StateExt.truncOne
  split
  · exact pure _ h
  · split
    · exact bind (peekS _) (fun _ => bind (setS _ _) (fun _ => pure _)) h
    · split
      · exact bind (createProp _ _ _) (fun _ => pure _) h
      · exact pure _ h

theorem truncate (i : Nat) : ∀ ns : List Nat, KeepW (StateExt.truncate E i ns)
  | [] => pure' _
  | n :: ns => bind (truncOne i n) (fun _ => bind (truncate i ns) (fun _ => pure' _))

/-- The conversions of objects to primitives emit no warning themselves (a hypothesis about the program). -/
def Prims (E : Env P) : Prop := ∀ v, KeepW (E.toPrim v)

theorem toLen (hT : Prims E) (v : XJ P) : KeepW (StateExt.toLen E v) := by
  unfold StateExt.toLen
  split
  · split
    · exact pure' _
    · exact throw _
  · exact throw _
  · refine bind (hT _) (fun _ => bind (hT _) (fun _ => ?_))
    split
    · exact pure' _
    · exact throw _

variable (hE : EnvKeepW E)
include hE

theorem psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) : KeepW (StateExt.psetTail E i r k v has0) := by
  have h1 := fun i k v => @createProp P _ i k v; have h2 := fun v => @proxify P _ E v; have h3 := fun s v => @setS P _ s v
  have h4 := fun r k => @extendLen P _ E r k; have h5 := fun r => @bumpVersion P _ r; have h6 : ∀ f t args, KeepW (E.fns f t args) := hE
  unfold StateExt.psetTail
  simp only [M.bind_eq, M.pure_eq]
  keepw

theorem pset (hT : Prims E) (i : Nat) (k : PKey) (v : XJ P) : KeepW (StateExt.pset E i k v) := by
  intro h
  unfold StateExt.pset
  split
  · exact pure _ h
  · refine app ?_ h
    have h1 := fun s => @checkMutation P _ s; have h2 := fun v => @toLen P _ E hT v; have h3 := fun i l => @truncate P _ E i l
    have h4 := fun i r k v b => @psetTail P _ E hE i r k v b; have h5 := fun r => @bumpVersion P _ r
    simp only [M.bind_eq, M.pure_eq]
    keepw

theorem psetX (hT : Prims E) (i : Nat) (k : PKey) (v : XJ P) : KeepW (Pkg04State05.psetX E i k v) := by
  intro h
  unfold Pkg04State05.psetX
  split
  · exact pure _ h
  · split
    · exact pset hE hT _ _ _ h
    · split
      · exact pset hE hT _ _ _ h
      · refine app (bind (checkMutation _) (fun _ => ?_)) h
        unfold psetHit
        refine bind (peekS _) (fun _ => bind (proxify _) (fun _ => bind (setSrc _ _ _) (fun _ => bind getH (fun _ => bind ?_ (fun _ => ?_)))))
        · unfold callSetter
          split
          · exact bind (hE _ _ _) (fun _ => pure _)
          · exact pure _
        · split
          · refine bind getH (fun _ => ?_)
            split
            · exact bind (extendLen _ _) (fun _ => bumpVersion _)
            · exact pure _
          · exact pure _

theorem proxySetX (hT : Prims E) (i : Nat) (k : PKey) (v : XJ P) : KeepW (Pkg04State05.proxySetX E i k v) := by
  unfold Pkg04State05.proxySetX
  refine bind (psetX hE hT _ _ _) (fun _ => bind getH (fun _ => ?_))
  split
  · split
    · exact pure _
    · exact throw _
  · exact pure _

theorem putMember (hT : Prims E) (o : XJ P) (k : PKey) (v : XJ P) : KeepW (Pkg06Props06.putMember E o k v) := by
  have hv : KeepW (setVal E o k v) := by
    unfold setVal
    split
    · exact proxySetX hE hT _ _ _
    · split
      · intro h; unfold objSet; split
        · exact rfl
        · exact rfl
      · exact pure _
  unfold Pkg06Props06.putMember
  split
  · exact throw _
  · split
    · exact proxySetX hE hT _ _ _
    · intro h
      dsimp only
      split
      · exact bind (hE _ _ _) (fun _ => pure _) h
      · exact pure _ h
  · exact hv

theorem getMember (o : XJ P) (k : PKey) : KeepW (Pkg06Props06.getMember E o k) := by
  unfold Pkg06Props06.getMember; split
  · exact throw _
  · exact vGet hE _ _

theorem walk : ∀ (ks : List PKey) (o : XJ P), KeepW (Pkg06Props06.walk E o ks)
  | [], _ => pure _
  | k :: ks, o => bind (getMember hE o k) (fun v => walk ks v)

end KeepW

theorem keepW_readLocal {A : Args P} (hA : ∀ k, KeepW (propGet A k)) (d : Field P) : KeepW (readLocal A d) := by
  have hp : KeepW (propValue A d) := .bind (hA _) (fun _ => .pure _)
  unfold readLocal
  split
  · refine .bind (.getS _) (fun v => ?_)
    split
    · exact .pure _
    · exact hp
  · exact hp

/-- The operation of an update expression emits no warning itself. -/
def Upd.KeepW : Upd P → Prop
  | .assign _ => True
  | .update f => ∀ v, Pkg06Props06.KeepW (f v)

/-- **The evaluation of an assignment or an update expression emits no warning**, for every member chain, every object, state proxies and `length` of arrays included, if the functions of the program that it calls emit none: the only
  warning of a mutation is the one of the check of development mode. -/
theorem keepW_plain (hE : EnvKeepW E) (hT : KeepW.Prims E) {A : Args P} (hA : ∀ k, KeepW (propGet A k)) {m : Mutation P} (hu : m.upd.KeepW) : KeepW (plain E A m) := by
  unfold plain receiver
  refine .bind (.bind ?_ (fun o => KeepW.walk hE _ o)) (fun r => .bind ?_ (fun v => KeepW.putMember hE hT _ _ _))
  · unfold readRoot
    split
    · exact keepW_readLocal hA _
    · exact hA _
  · unfold Upd.run
    split
    · exact .pure _
    · rename_i f hf
      rw [hf] at hu
      exact .bind (KeepW.getMember hE _ _) hu

/-- A mutation in production mode emits no warning (props.mutate.warning, last sentence), if the setter that it may call emits none. -/
theorem mutation_production_none (hE : EnvKeepW E) (hT : KeepW.Prims E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW)
    (hs : ∀ d set v, notified I m.root = some (d, set) → KeepW (set v)) (hdev : I.dev = false) : KeepW (mutate E I m) := by
  unfold mutate
  refine .bind (keepW_plain hE hT hA hu) (fun _ => .bind ?_ (fun _ => ?_))
  · unfold notify
    split
    · rename_i d set hn
      exact .bind (keepW_readLocal hA d) (fun v => hs d set v hn)
    · exact .pure _
  · unfold check
    split
    · exact .pure _
    · simp only [hdev, Bool.false_and, Bool.false_eq_true, ite_false]; exact .pure _

/-- **A mutation of a bound prop emits no warning at all** (bindable.mutation), in development mode, for every member chain, whether or not its objects are state proxies, in every state, also if it throws. The hypotheses say that the functions of the program that it calls,
  getters, setters, conversions, emit none themselves. -/
theorem mutation_bound_none (hE : EnvKeepW E) (hT : KeepW.Prims E) {I : Inst P} (hA : ∀ k, KeepW (propGet I.args k)) {m : Mutation P} (hu : m.upd.KeepW) {d : Field P} (hroot : m.root = .prop d)
    {store : Bool} {get : M P (XJ P)} {set : XJ P → M P Unit} (hb : argOf I.args d.key = some (.bind store get set)) (hs : ∀ v, KeepW (set v))
    (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) : ((mutate E I m h).exec eq σ).1.mem.warns = h.warns := by
  refine mutation_bound_warns E hroot hb (mutation_production_none hE hT (I := prod I) hA hu ?_ rfl) h
  intro d' set' v hn
  have hn : notified I m.root = some (d', set') := hn
  unfold notified at hn
  rw [hroot] at hn
  simp only [setterOf, hb] at hn
  split at hn
  · rename_i s1 set1 h1
    split at h1
    · cases h1
      by_cases hl : (store || I.legacyParent) = true
      · rw [ite_eq_left hl] at hn; cases hn; exact hs v
      · rw [ite_eq_right hl] at hn; cases hn
    · cases h1
  · cases hn

end SvelteReactivity.Pkg06Props06
