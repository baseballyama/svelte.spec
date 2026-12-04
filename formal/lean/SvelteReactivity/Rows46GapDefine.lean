/-
  Annex D.1, chapters 04 and 06 on the machine, second part (sec-annex-d-lean-rows-04-06-gaps):
  `Object.defineProperty` on a state proxy beyond a new key that is not an index
  (state.proxy.define-value, sec-stateproxydefineownproperty).

  * `pdefine_existing_changes`, `treach_define_existing_reruns`: redefining a key that has a source,
    with a primitive value that [[Equals]] finds different, performs a Set of that source that
    changes it (step 7), so in every state that programs reach with teardowns every live effect
    that read the key is scheduled;
  * `pdefine_existing_same`, `ireach_define_existing_same`: redefining a key with the primitive it
    holds changes nothing, so in every state of `IReach` the state is unchanged but for the cache of
    the deriveds, and no effect is scheduled (step 1 of sec-internalset);
  * `pdefine_index_len_changes`, `treach_define_index_reruns`: defining a new index at or beyond the
    length of an array state proxy changes the `length` source (step 8 performs step 10.a of
    sec-stateproxyset), so every live effect that read the length is scheduled;
  * `pdefine_existing_proxy`, `treach_define_object_proxy`: redefining a present key with a plain
    object or an array stores a state proxy of it (step 7, CreateStateProxy): in the state that the
    event handler leaves, the value of the source of the key is a state proxy whose target is the
    object.

  The current values are those of the sources as the memory resolves them (`M.resolve`): a source
  that a first read created and that no Set has written since holds its initial value
  (sec-createsource), so these theorems cover keys and lengths that have never been written.

  Simplifications: the definitions are at the top level (ActiveReaction null); the new primitive
  value, and for the index the new length, are not `NaN` (StrictEquals finds them equal to
  themselves, an assumption on the oracle); for the index, the target has no such index and the
  new length differs from the current one; for the object, the key was present (the case where the reference implementation
  conforms, see the NOTE after state.proxy.define-value).

  Clause references: sec-stateproxydefineownproperty, sec-stateproxyset, sec-createstateproxy,
  sec-createpropertysource, sec-set, sec-internalset, sec-markreactions, state.proxy.define-value,
  state.proxy.get-tracking, state.array.length.
-/
import SvelteReactivity.Rows46GapDev

namespace SvelteReactivity.StateExt.Rows46Gap

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- A source found by `srcOf` is in the list (sec-state-proxy-records). -/
theorem srcOf_mem : ∀ (l : List (PKey × Nat)) (k : PKey) (s : Nat), srcOf l k = some s → (k, s) ∈ l
  | [], _, _, hs => by simp [srcOf] at hs
  | (k', s') :: l, k, s, hs => by
    simp only [srcOf] at hs
    split at hs
    · rename_i he; cases hs; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (srcOf_mem l k s hs)

/-- The source of a key of a record of a well-formed memory is a source of the runtime: below the
  next source and not the memory cell (sec-state-proxy-records). -/
theorem srcOf_lt (E : Env P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (k : PKey) (s : Nat) (hs : srcOf r.sources k = some s) : 0 < s ∧ s < h.nsrc :=
  hw.srcs _ ((allSrcs_mem (show h.prx[i]? = some r from hr)).2 _ (srcOf_mem _ k s hs))

/-- A source found in a list is found in any extension of it (sec-createpropertysource step 2). -/
theorem srcOf_app_some : ∀ (l l' : List (PKey × Nat)) (k : PKey) (s : Nat), srcOf l k = some s →
    srcOf (l ++ l') k = some s
  | [], _, _, _, hs => by simp [srcOf] at hs
  | (k', s') :: l, l', k, s, hs => by
    simp only [srcOf, List.cons_append] at hs ⊢
    split at hs
    · rename_i he; simp [he, hs]
    · rename_i he; simp only [he, ite_false]; exact srcOf_app_some l l' k s hs

/-- The initial value of an older source is unchanged by CreateSource (sec-createsource). -/
theorem initOf_app_ne : ∀ (l : List (Nat × SV P)) (n x : Nat) (v : SV P), n ≠ x →
    M.initOf (l ++ [(n, v)]) x = M.initOf l x
  | [], n, x, v, hn => by simp [M.initOf, hn]
  | (a, b) :: l, n, x, v, hn => by
    simp only [List.cons_append, M.initOf]
    split
    · rfl
    · exact initOf_app_ne l n x v hn

/-! ### Redefining a key that has a source -/

/-- **Redefining a key changes its source (state.proxy.define-value, step 7 of
  sec-stateproxydefineownproperty).** Outside any reaction, `Object.defineProperty(p, k, { value })`
  with a primitive value, for a key that has a source `s` (not `length` of an array), performs a Set
  of `s` that changes it when [[Equals]] finds the value different from the current one. -/
theorem pdefine_existing_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hlt : s < h.nsrc) (hne : eq s (.js (.prim p)) (σ s) = false)
    (hun : σ s = .unset → M.initOf h.inits s ≠ .js (.prim p)) :
    (pdefine E i k ⟨some (.prim p), none, none, none, false⟩ h).Changes eq s σ := by
  have hni : ¬ (σ s = .unset ∧ M.resolve h s (σ s) = .js (.prim p)) := by
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact hun h1 h2
  simp only [pdefine, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl,
    ite_false, hs, M.peekS, M.pure, proxify, proxifyO, isStateProxy, kindOf, M.setS, Prg.Changes,
    Bool.false_eq_true, or_self, reduceCtorEq, M.pureStd_app, Option.isSome_none, ite_true]
  simp only [hlt, hni, true_and, not_false_eq_true, ite_true, Prg.bind, Prg.Changes]
  exact Or.inl hne

/-- **Redefining a key that an effect read re-runs it, on the machine (state.proxy.define-value,
  state.proxy.get-tracking).** In every state that programs reach with teardowns, an event handler
  `Object.defineProperty(p, k, { value })` with a primitive value (not `NaN`) that [[Equals]]
  (StrictEquals) finds different from the current value of the key, for a key of a proxy of the
  memory that has a source, schedules every live effect, not held by a batch, that depends on that
  source (as every reaction that read the key does, `pget_src`, Theorem D). The current value is the
  value of the source as the memory resolves it: the value the machine holds, or, for a source that
  no Set has written since a first read created it, its initial value (sec-createsource). -/
theorem treach_define_existing_reruns {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hpp : E.O.strictEq p p = true)
    (hne : svEq E.O (.js (.prim p)) (M.resolve h s (st.src.val s)) = false)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src s) :
    e ∈ (topRun g (top (pdefine E i k ⟨some (.prim p), none, none, none, false⟩)) st).sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hlt := (srcOf_lt E h hw i r hr k s hs).2
  obtain ⟨hne', hun⟩ := svEq_resolve_split E.O h s st.src.val _ (by simpa [svEq, xjEq] using hpp) hne
  exact top_write_schedules hgr hrm (treach_sreach hreach) hm _ s e he hl hh hd
    (pdefine_existing_changes E g.srcEquals st.src.val (endRun h) i r k p s hr hs hnl rfl hlt
      (by rw [hEq]; exact hne') hun)

/-! ### Redefining a key with the value it holds -/

/-- **Redefining a key with the value it holds changes nothing (state.proxy.define-value, step 7 of
  sec-stateproxydefineownproperty, step 1 of sec-internalset).** Outside any reaction,
  `Object.defineProperty(p, k, { value })` with the primitive (not `NaN`) that the source of the key
  holds, as the memory resolves it, performs no Set that changes a source, and leaves the memory
  as it was, whether the invariant check of ECMA-262 10.5.6 passes or throws. -/
theorem pdefine_existing_same (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) (hpp : E.O.strictEq p p = true)
    (hcur : M.resolve h s (σ s) = .js (.prim p)) :
    (∀ x, ¬ (pdefine E i k ⟨some (.prim p), none, none, none, false⟩ h).Changes eq x σ) ∧
      ((pdefine E i k ⟨some (.prim p), none, none, none, false⟩ h).exec eq σ).1.mem = h := by
  simp only [pdefine, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl,
    ite_false, hs, M.peekS, M.pure, proxify, proxifyO, isStateProxy, kindOf, M.setS,
    Bool.false_eq_true, or_self, reduceCtorEq, M.pureStd_app, Option.isSome_none, ite_true]
  have hnm : M.resolve h s (σ s) ≠ SV.missing := by rw [hcur]; exact fun hc => nomatch hc
  by_cases hu : σ s = .unset
  · have hr0 : M.resolve h s .unset = .js (.prim p) := by rw [← hu]; exact hcur
    rw [hu] at hnm
    simp only [Prg.Changes, Prg.exec, hu, hr0, hnm, and_self, not_true_eq_false, and_false, ite_false, Prg.bind,
      ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, M.getH, M.bind]
    constructor
    · intro x
      split <;> simp [pure, M.pure, M.throw, Prg.Changes]
    · split <;> simp [pure, M.pure, M.throw, Prg.exec, Res.mem]
  · have hjs : σ s = .js (.prim p) := by rw [← resolve_written h s (σ s) hu]; exact hcur
    have hself : eq s (.js (.prim p)) (σ s) = true := by rw [hEq, hjs]; simpa [svEq, xjEq] using hpp
    rw [resolve_written h s (σ s) hu] at hnm
    simp only [Prg.Changes, Prg.exec, hjs, reduceCtorEq, false_and, not_false_eq_true, and_true, Prg.bind,
      resolve_written h s _ (show SV.js (XJ.prim p) ≠ SV.unset from fun hc => nomatch hc)]
    rw [hjs] at hnm
    simp only [ne_eq, hnm, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
      M.getH, M.bind]
    cases hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (XJ.prim p) <;>
    constructor
    all_goals try intro x
    all_goals repeat' split
    all_goals simp_all [pure, M.pure, M.throw, Prg.Changes, Prg.bind, Prg.exec, Res.mem]
/-- **Redefining a key with the value it holds re-runs nothing, in every reachable state
  (state.proxy.define-value, reactivity.equality.object-identity).** In every state of `IReach`, an
  event handler `Object.defineProperty(p, k, { value })` with the primitive (not `NaN`) that the key
  holds leaves the state of the machine as it was but for the cache of the deriveds: no source
  changes and no effect is scheduled. -/
theorem ireach_define_existing_same {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hrefl : ∀ v, g.srcEquals cell (.mem v) (.mem v) = true) {st : St (SV P)} (hreach : IReach E n0 g st)
    {h : H P} (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) (hpp : E.O.strictEq p p = true)
    (hcur : M.resolve h s (st.src.val s) = .js (.prim p)) :
    ∃ ds, topRun g (top (pdefine E i k ⟨some (.prim p), none, none, none, false⟩)) st = { st with ds := ds } := by
  obtain ⟨h1, h2⟩ := pdefine_existing_same E g.srcEquals st.src.val (endRun h) i r k p s hr hs hnl rfl hEq hpp hcur
  exact top_nochange (g := g) _ st h hm (hrefl h) h1 (by rw [h2, endRun_idem, ireach_idle hg hreach hm])

/-! ### Defining an index beyond the length -/

/-- **Defining an index at or beyond the length changes the length (state.proxy.define-value,
  state.array.length, step 8 of sec-stateproxydefineownproperty, step 10.a of sec-stateproxyset).**
  Outside any reaction, `Object.defineProperty(a, j, { value })` with a primitive value, on an array
  state proxy whose `length` has the source `ls` holding a length `n ≤ j`, for an index that has no
  source and that the target does not have, performs a Set of `ls` that changes it, when the new
  length `j + 1` is a different value ([[Equals]]). -/
theorem pdefine_index_len_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (j : Nat) (p : P) (hr : prxAt h i = some r) (harr : r.isArray = true)
    (hs : srcOf r.sources (.idx j) = none) (ls : Nat) (hls : srcOf r.sources PKey.length = some ls)
    (hrx : h.rx = none) (ht : tGop E h.objs r.target (.idx j) = none) (hlt : ls < h.nsrc)
    (hlen : lenOfSV E (M.resolve h ls (σ ls)) ≤ j)
    (hne : eq ls (.js (.prim (E.O.ofNat (j + 1)))) (σ ls) = false)
    (hun : σ ls = .unset → M.initOf h.inits ls ≠ .js (.prim (E.O.ofNat (j + 1)))) :
    (pdefine E i (.idx j) ⟨some (.prim p), none, none, none, false⟩ h).Changes eq ls σ := by
  have hr' : h.prx[i]? = some r := hr
  have hnl : ¬ (r.isArray = true ∧ (PKey.idx j) = PKey.length) := by simp [PKey.length]
  have hl : (lset h.prx i { r with sources := r.sources ++ [(.idx j, h.nsrc)] })[i]? =
      some { r with sources := r.sources ++ [(.idx j, h.nsrc)] } := lset_self _ _ _ r hr'
  simp only [pdefine, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl,
    ite_false, hs, ht, Option.isSome_none, createProp, ownAs, inReaction, hrx, M.newSrc, addSource, prxAt, hr',
    M.pure, proxify, proxifyO, isStateProxy, kindOf, M.setS, Prg.Changes, Bool.false_eq_true, Bool.not_false,
    ite_true, M.pureStd_app, Option.isSome, Bool.and_false, Bool.false_and, reduceCtorEq, hl,
    false_or, or_self, ite_false, Nat.lt_succ_self, true_and]
  have hlsn : ls ≠ h.nsrc := by omega
  have hls' := srcOf_app_some r.sources [(.idx j, h.nsrc)] PKey.length ls hls
  have hres : ∀ (h' : H P), h'.inits = h.inits ++ [(h.nsrc, SV.js XJ.undef)] → ∀ σ' : Nat → SV P,
      σ' ls = σ ls → M.resolve h' ls (σ' ls) = M.resolve h ls (σ ls) := by
    intro h' hi σ' he
    rw [he]
    cases hv : σ ls <;> simp [M.resolve, hi, initOf_app_ne _ _ _ _ (Ne.symm hlsn)]
  have tail : ∀ σ' : Nat → SV P, σ' ls = σ ls → ∀ (rest : Unit → M P Unit) (h' : H P),
      h'.inits = h.inits ++ [(h.nsrc, SV.js XJ.undef)] → ls < h'.nsrc →
      Prg.Changes eq ls σ' (M.bind (extendLen E ⟨r.target, r.sources ++ [(.idx j, h.nsrc)], r.version, r.isArray, r.born⟩
        (.idx j)) rest h') := by
    intro σ' hσ rest h' hi hn
    simp only [extendLen, hls', harr, ite_true, M.bind_eq, M.bind, M.peekS, Prg.bind, Prg.Changes]
    rw [hres h' hi σ' hσ, ite_eq_left_of_eq_true _ _ (eq_true hlen)]
    simp only [M.setS, Prg.bind, Prg.Changes]
    split
    · exact Or.inl ⟨rfl, by rw [hσ]; exact hne⟩
    · rename_i hc
      exfalso
      apply hc
      refine ⟨hn, fun ⟨hu, hv⟩ => ?_⟩
      rw [hres h' hi σ' hσ] at hv
      rw [hσ] at hu
      rw [hu] at hv
      exact hun hu (by simpa [M.resolve] using hv)
  have hl2 : (lset h.prx i ⟨r.target, r.sources ++ [(.idx j, h.nsrc)], r.version, r.isArray, r.born⟩)[i]? =
      some ⟨r.target, r.sources ++ [(.idx j, h.nsrc)], r.version, r.isArray, r.born⟩ := hl
  split
  · simp only [Prg.bind, Prg.Changes]
    right
    rw [hl2]
    have hσ : (if eq h.nsrc (SV.js (XJ.prim p)) (σ h.nsrc) = true then σ else fset σ h.nsrc (SV.js (XJ.prim p))) ls =
        σ ls := by
      split
      · rfl
      · exact fset_ne _ _ hlsn
    generalize (if eq h.nsrc (SV.js (XJ.prim p)) (σ h.nsrc) = true then σ else fset σ h.nsrc (SV.js (XJ.prim p))) = σ' at hσ ⊢
    exact tail σ' hσ _ _ rfl (by show ls < h.nsrc + 1; omega)
  · simp only [Prg.bind]
    rw [hl2]
    exact tail σ rfl _ _ rfl (by show ls < h.nsrc + 1; omega)

/-- **Defining an index beyond the length re-runs the readers of the length, on the machine
  (state.proxy.define-value, state.array.length).** In every state that programs reach with
  teardowns, an event handler `Object.defineProperty(a, j, { value })` with a primitive value, on an
  array state proxy of the memory whose `length` holds a primitive `q` whose ToUint32 is at most `j`
  (as the memory resolves it: the initial length of an array that has never grown, sec-createsource),
  for an index that has no source and that the target does not have, schedules every live effect,
  not held by a batch, that depends on the `length` source, when the new length `j + 1` is a
  different value (StrictEquals; the Number `j + 1` is not `NaN`, so it equals itself). -/
theorem treach_define_index_reruns {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (j : Nat) (p : P) (hr : prxAt h i = some r)
    (harr : r.isArray = true) (hs : srcOf r.sources (.idx j) = none) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (ht : tGop E h.objs r.target (.idx j) = none)
    (q : P) (hq : M.resolve h ls (st.src.val ls) = .js (.prim q)) (hlen : E.O.toU32 q ≤ j)
    (hEq : ∀ v w, g.srcEquals ls v w = svEq E.O v w)
    (hrefl : E.O.strictEq (E.O.ofNat (j + 1)) (E.O.ofNat (j + 1)) = true)
    (hne : E.O.strictEq (E.O.ofNat (j + 1)) q = false)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src ls) :
    e ∈ (topRun g (top (pdefine E i (.idx j) ⟨some (.prim p), none, none, none, false⟩)) st).sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hlt := (srcOf_lt E h hw i r hr _ ls hls).2
  obtain ⟨hne', hun⟩ := svEq_resolve_split E.O h ls st.src.val (.js (.prim (E.O.ofNat (j + 1))))
    (by simpa [svEq, xjEq] using hrefl) (by rw [hq]; simpa [svEq, xjEq] using hne)
  exact top_write_schedules hgr hrm (treach_sreach hreach) hm _ ls e he hl hh hd
    (pdefine_index_len_changes E g.srcEquals st.src.val (endRun h) i r j p hr harr hs ls hls rfl ht hlt
      (by show lenOfSV E (M.resolve h ls (st.src.val ls)) ≤ j; rw [hq]; simpa [lenOfSV] using hlen)
      (by rw [hEq]; exact hne') hun)

/-! ### The value is stored as a state proxy -/

/-- CreateStateProxy of a plain object or an array creates the proxy that it returns, with the
  object as [[Target]] (sec-createstateproxy steps 6 and 7). -/
theorem proxify_target (E : Env P) (o : XJ P) (h : H P) (hrx : h.rx = none)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array) (n : Nat) (h1 : H P)
    (hp : proxify E o h = .ret (.ok (.prx n) h1)) :
    ∃ r', prxAt h1 n = some r' ∧ r'.target = o := by
  have hns : isStateProxy E o = false := by
    cases o with
    | ext a =>
      rcases hk with hk | hk <;> simp only [kindOf, Option.some.injEq] at hk <;> simp [isStateProxy, hk]
    | prx a => rcases hk with hk | hk <;> simp [kindOf] at hk
    | _ => rfl
  unfold proxify proxifyO at hp
  simp only [hns, Bool.false_eq_true, ite_false] at hp
  rcases hk with hk | hk <;> simp only [hk] at hp <;>
    simp [mkProxyO, M.bind, M.getH, M.newSrc, M.setH, M.pure, inReaction, hrx] at hp <;>
    obtain ⟨rfl, rfl⟩ := hp <;> simp [prxAt]

/-- **Redefining a present key with an object stores a state proxy of it
  (state.proxy.define-value, step 7 of sec-stateproxydefineownproperty).** Outside any reaction,
  `Object.defineProperty(p, k, { value: o })` with a plain object or an array `o`, for a key that has
  a source `s` whose value is not `~missing~` (not `length` of an array), leaves, whether the
  invariant check of ECMA-262 10.5.6 then passes or throws, the value of `s` resolved to a state
  proxy whose [[Target]] is `o`, in the memory that the run ends with. -/
theorem pdefine_existing_proxy (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (o : XJ P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hlt : s < h.nsrc) (hpres : M.resolve h s (σ s) ≠ .missing)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    ∃ n r', M.resolve (endRun ((pdefine E i k ⟨some o, none, none, none, false⟩ h).exec eq σ).1.mem) s
        (((pdefine E i k ⟨some o, none, none, none, false⟩ h).exec eq σ).2.2 s) = .js (.prx n) ∧
      prxAt ((pdefine E i k ⟨some o, none, none, none, false⟩ h).exec eq σ).1.mem n = some r' ∧ r'.target = o := by
  obtain ⟨n, h1, hpx, hrx1, _, _, hn1⟩ := proxify_ret E o h hrx hk
  obtain ⟨r', hr', ht'⟩ := proxify_target E o h hrx hk n h1 hpx
  have hpres' : decide (M.resolve h s (σ s) ≠ SV.missing) = true := by simp [hpres]
  simp only [pdefine, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl,
    ite_false, hs, M.peekS, M.pure, M.pureStd_app, Bool.false_eq_true, or_self, reduceCtorEq]
  rw [hpx]
  simp only [Prg.bind, Prg.exec]
  rw [Prg.exec_bind]
  have hm1 : ((M.setS s (.js (.prx n)) h1).exec eq σ).1 = .ok () h1 := by
    simp only [M.setS, Prg.exec]; split <;> simp [Prg.exec]
  have hv := setS_proxy_value E eq σ h1 s (Nat.lt_of_lt_of_le hlt hn1) (.prx n) rfl hEq
  revert hm1 hv
  generalize (M.setS s (.js (.prx n)) h1).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  intro hm1 hv
  simp only at hm1 hv
  subst hm1
  simp only [hpres', Bool.not_true, Bool.false_eq_true, ite_false, M.getH, M.bind, Prg.bind]
  refine ⟨n, r', ?_, ?_, ht'⟩
  · split <;> simpa [M.pure, M.throw, Prg.exec, Res.mem] using hv
  · split <;> simpa [M.pure, M.throw, Prg.exec, Res.mem] using hr'

/-- **The stored object is a state proxy of it, on the machine (state.proxy.define-value).** In every
  state that programs reach with teardowns, an event handler `Object.defineProperty(p, k, { value: o })`
  with a plain object or an array `o`, for a key of a proxy of the memory that has a source whose
  value is not `~missing~`, leaves in the memory cell a memory in which the value of that source is
  a state proxy whose [[Target]] is `o`: a later read of `p[k]` returns a state proxy, so reading its
  properties is tracked (state.proxy.get-deep-tracked). -/
theorem treach_define_object_proxy {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (o : XJ P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hpres : M.resolve h s (st.src.val s) ≠ .missing)
    (hk : kindOf E h.objs o = some .plain ∨ kindOf E h.objs o = some .array)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) :
    ∃ m n r', (topRun g (top (pdefine E i k ⟨some o, none, none, none, false⟩)) st).src.val cell = .mem m ∧
      M.resolve m s ((topRun g (top (pdefine E i k ⟨some o, none, none, none, false⟩)) st).src.val s) =
        .js (.prx n) ∧ prxAt m n = some r' ∧ r'.target = o := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have ⟨hs0, hlt⟩ := srcOf_lt E h hw i r hr k s hs
  obtain ⟨c1, c2⟩ := top_cell g hg.cell (pdefine E i k ⟨some o, none, none, none, false⟩) st h hm
  obtain ⟨n, r', e1, e2, e3⟩ := pdefine_existing_proxy E g.srcEquals st.src.val (endRun h) i r k o s hr hs hnl rfl
    hlt (by simpa [M.resolve, endRun] using hpres) hk hEq
  refine ⟨_, n, r', c1, ?_, ?_, e3⟩
  · rw [c2 s (by unfold cell; omega)]; exact e1
  · simpa [prxAt, endRun] using e2

end SvelteReactivity.StateExt.Rows46Gap
