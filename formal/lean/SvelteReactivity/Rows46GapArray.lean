/-
  Annex D.1, chapters 04 and 06 on the machine, second part (sec-annex-d-lean-rows-04-06-gaps): a
  mutating method of `Array.prototype` at the top level (state.array.methods, state.array.length).

  `Rows46Array.lean` transcribed the mutating methods over the internal methods of proxies and
  proved Theorem AM for them inside deriveds and block effects; at the top level only the general
  Theorem W applied. Here `push` of one element at the top level, on an array state proxy whose
  `length` holds a length `n` and whose index `n` has no source and is not an own or inherited
  property of the target, performs a Set of the `length` source that changes it: the Set of index
  `n` creates its source, and step 10.a of sec-stateproxyset sets the length to `n + 1`
  (`push_len_changes`). So in every state that programs reach with teardowns, every live effect that
  read the length is scheduled (`treach_push_reruns`).

  The length is the value of the `length` source as the memory resolves it: the initial length of
  an array that has never grown (sec-createsource) is covered.

  Simplifications: one element; the new length `n + 1` differs from the current value and is not
  `NaN` (StrictEquals finds it equal to itself, an assumption on the oracle); the contents after the
  call ("the same contents as on an ordinary array") are not proved.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-createpropertysource,
  sec-internalset, sec-markreactions, state.array.methods, state.array.length.
-/
import SvelteReactivity.Rows46GapDefine

namespace SvelteReactivity.StateExt.Rows46Gap

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- **Assigning an index at or beyond the length changes the length (state.array.length, step 10.a
  of sec-stateproxyset).** Outside any reaction, assigning a primitive to an index `j` that has no
  source and that the target neither has nor inherits, on an array state proxy whose `length` has the
  source `ls` holding a length at most `j`, performs a Set of `ls` that changes it, when the new length
  `j + 1` is a different value ([[Equals]]). -/
theorem pset_index_len_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (j : Nat) (p : P) (hr : prxAt h i = some r) (harr : r.isArray = true)
    (hs : srcOf r.sources (.idx j) = none) (ls : Nat) (hls : srcOf r.sources PKey.length = some ls)
    (hrx : h.rx = none) (ht : tGop E h.objs r.target (.idx j) = none)
    (hig : inhIgnored E h.objs r.target (.idx j) = false) (hlt : ls < h.nsrc)
    (hlen : lenOfSV E (M.resolve h ls (σ ls)) ≤ j)
    (hne : eq ls (.js (.prim (E.O.ofNat (j + 1)))) (σ ls) = false)
    (hun : σ ls = .unset → M.initOf h.inits ls ≠ .js (.prim (E.O.ofNat (j + 1)))) :
    (pset E i (.idx j) (.prim p) h).Changes eq ls σ := by
  have hr' : h.prx[i]? = some r := hr
  have hnl : ¬ (r.isArray = true ∧ (PKey.idx j) = PKey.length) := by simp [PKey.length]
  have hl : (lset h.prx i { r with sources := r.sources ++ [(.idx j, h.nsrc)] })[i]? =
      some { r with sources := r.sources ++ [(.idx j, h.nsrc)] } := lset_self _ _ _ r hr'
  simp only [pset, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl,
    ite_false, psetTail, hs, ht, hig, Option.isSome_none, Bool.false_or, createProp, ownAs, inReaction, hrx,
    M.newSrc, addSource, prxAt, hr', M.pure, proxify, proxifyO, isStateProxy, kindOf, M.setS, Prg.Changes,
    Bool.false_eq_true, Bool.not_false, Bool.true_or, ite_true, M.pureStd_app, Option.isSome, Bool.and_false,
    Bool.false_and, reduceCtorEq, hl, false_or, or_self, Nat.lt_succ_self, true_and]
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
  have ht' : tGop E h.objs r.target (.idx j) = none := ht
  split
  · simp only [Prg.bind, Prg.Changes]
    right
    simp only [ht', M.getH, M.bind, Prg.bind]
    rw [hl2]
    have hσ : (if eq h.nsrc (SV.js (XJ.prim p)) (σ h.nsrc) = true then σ else fset σ h.nsrc (SV.js (XJ.prim p))) ls =
        σ ls := by
      split
      · rfl
      · exact fset_ne _ _ hlsn
    generalize (if eq h.nsrc (SV.js (XJ.prim p)) (σ h.nsrc) = true then σ else fset σ h.nsrc (SV.js (XJ.prim p))) = σ' at hσ ⊢
    exact tail σ' hσ _ _ rfl (by show ls < h.nsrc + 1; omega)
  · simp only [Prg.bind, ht', M.getH, M.bind]
    rw [hl2]
    exact tail σ rfl _ _ rfl (by show ls < h.nsrc + 1; omega)

/-- **`push` changes the length (state.array.methods, state.array.length).** Outside any reaction,
  `a.push(v)` with a primitive `v`, on an array state proxy whose `length` source holds, as the
  memory resolves it, a primitive whose ToUint32 is `n` (the initial length of an array that has
  never grown, sec-createsource), and whose index `n` has no source and is neither an own nor an
  inherited property of the target, reads the length (ECMA-262 23.1.3.23 step 2) and then, in the Set
  of index `n`, performs a Set of the `length` source that changes it, when the new length `n + 1`
  is a different value ([[Equals]]). -/
theorem push_len_changes (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (hr : prxAt h i = some r) (harr : r.isArray = true) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : M.resolve h ls (σ ls) = .js (.prim q))
    (hrx : h.rx = none) (hu : h.untrack = false) (ho : ls ∉ h.owned)
    (hs : srcOf r.sources (.idx (E.O.toU32 q)) = none)
    (ht : tGop E h.objs r.target (.idx (E.O.toU32 q)) = none)
    (hig : inhIgnored E h.objs r.target (.idx (E.O.toU32 q)) = false) (hlt : ls < h.nsrc)
    (hne : eq ls (.js (.prim (E.O.ofNat (E.O.toU32 q + 1)))) (σ ls) = false)
    (hun : σ ls = .unset → M.initOf h.inits ls ≠ .js (.prim (E.O.ofNat (E.O.toU32 q + 1)))) (p : P) :
    (pushA E (.prx i) [.prim p] h).Changes eq ls σ := by
  have hr' : h.prx[i]? = some r := hr
  simp only [pushA, aLen, M.bind, vGet, proxyOf, pget, hr, hls, M.getS, hu, ho, false_or, ite_false,
    Prg.bind, Prg.Changes, M.pure, hq, decode, lenOfJ]
  simp only [Bool.false_eq_true, or_self, ite_false, Prg.bind, Prg.Changes, hq]
  refine Prg.Changes.bind _ _ _ _ _ ?_
  simp only [List.length_singleton, List.range_one, forL, M.bind, Nat.add_zero, List.getD_cons_zero]
  refine Prg.Changes.bind _ _ _ _ _ ?_
  refine Prg.Changes.bind _ _ _ _ _ ?_
  exact pset_index_len_changes E eq σ h i r (E.O.toU32 q) p hr harr hs ls hls hrx ht hig hlt
    (by rw [hq]; simp [lenOfSV]) hne hun

/-- **`push` at the top level re-runs the readers of the length, on the machine
  (state.array.methods, state.array.length).** In every state that programs reach with teardowns, an
  event handler `a.push(v)` with a primitive `v`, on an array state proxy of the memory whose
  `length` holds, as the memory resolves it, a primitive `q` whose ToUint32 is `n` (the initial
  length of an array that has never grown, sec-createsource), whose index `n` has no source and is
  neither an own nor an inherited property of the target, schedules every live effect, not held by
  a batch, that depends on the `length` source, when the new length `n + 1` is a different value
  (StrictEquals; the Number `n + 1` is not `NaN`, so it equals itself). -/
theorem treach_push_reruns {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (harr : r.isArray = true) (ls : Nat) (hls : srcOf r.sources PKey.length = some ls) (q : P)
    (hq : M.resolve h ls (st.src.val ls) = .js (.prim q)) (hs : srcOf r.sources (.idx (E.O.toU32 q)) = none)
    (ht : tGop E h.objs r.target (.idx (E.O.toU32 q)) = none)
    (hig : inhIgnored E h.objs r.target (.idx (E.O.toU32 q)) = false)
    (hEq : ∀ v w, g.srcEquals ls v w = svEq E.O v w)
    (hrefl : E.O.strictEq (E.O.ofNat (E.O.toU32 q + 1)) (E.O.ofNat (E.O.toU32 q + 1)) = true)
    (hne : E.O.strictEq (E.O.ofNat (E.O.toU32 q + 1)) q = false) (p : P)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src ls) :
    e ∈ (topRun g (top (M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()))) st).sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hlt := (srcOf_lt E h hw i r hr _ ls hls).2
  obtain ⟨hne', hun⟩ := svEq_resolve_split E.O h ls st.src.val (.js (.prim (E.O.ofNat (E.O.toU32 q + 1))))
    (by simpa [svEq, xjEq] using hrefl) (by rw [hq]; simpa [svEq, xjEq] using hne)
  refine top_write_schedules hgr hrm (treach_sreach hreach) hm _ ls e he hl hh hd ?_
  exact Prg.Changes.bind _ _ _ _ _ (push_len_changes E g.srcEquals st.src.val (endRun h) i r hr harr ls hls q hq
    rfl rfl (by simp [endRun]) hs ht hig hlt (by rw [hEq]; exact hne') hun p)

end SvelteReactivity.StateExt.Rows46Gap
