/-
  Annex D.1, chapters 04 and 06 on the machine, third part (sec-annex-d-lean-rows-04-06-fin): the
  contents of an array state proxy after `push` at the top level (state.array.methods,
  state.array.length).

  sec-annex-d-lean-rows-04-06-gaps proved that `push` of one element at the top level re-runs the
  readers of the length (`treach_push_reruns`), but not what the array holds after the call. Here
  the whole call of the ECMA-262 transcription `pushA` (ECMA-262 23.1.3.23: LengthOfArrayLike, the
  [[Set]] of index `n`, the [[Set]] of `length` to `n + 1`) is run from the memory of the machine:

  * `pset_push_exec`: the [[Set]] of index `n` (sec-stateproxyset steps 6 and 10): a source for the
    index is created (CreatePropertySource) and holds the value, the `length` source holds `n + 1`
    (step 10.a), [[Version]] is incremented (step 10.b), and no other source is written;
  * `proxySet_len_same`: the final [[Set]] of `length` to the value it already holds changes no
    source and truncates nothing (step 5 of sec-stateproxyset);
  * `pushA_contents`: `a.push(v)` returns `n + 1`; afterwards index `n` holds `v` (or a primitive
    StrictEquals to it), `length` holds the Number `n + 1`, and every other source but [[Version]]
    holds what it held: the elements below `n` are unchanged, as for an ordinary array;
  * `treach_push_contents`: the same, on the machine, in every state that programs reach with
    teardowns, for the state that the event handler `a.push(v)` leaves.

  The answers of ECMAScript about Numbers that the call needs are hypotheses on the oracle (never
  axioms): ToUint32 of the Number `n + 1` is `n + 1`, ToNumber finds it equal to `n + 1` (step 5 of
  sec-stateproxyset), and the Number `n + 1` is not the old length `q`. The invariant checks of the
  Proxy [[Set]] (ECMA-262 10.5.9) pass, `length` of the target is not an accessor with a setter
  (true of every Array), and the index `n` is neither an own nor an inherited property of the target.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-createpropertysource,
  sec-createsource, sec-internalset, sec-reactivity-agent-state, state.array.methods,
  state.array.length.
-/
import SvelteReactivity.Rows46FinDefine

namespace SvelteReactivity.StateExt.Rows46Fin

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- InternalSet of a source below the next source that [[Equals]] finds different from its value,
  and that is not a first write of its initial value, writes it (sec-internalset steps 1 and 2). -/
theorem setS_exact (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P)
    (hs : s < h.nsrc) (hne : eq s v (σ s) = false) (hun : ¬ (σ s = .unset ∧ M.resolve h s (σ s) = v)) :
    ((M.setS s v h).exec eq σ).2.2 = fset σ s v := by
  simp only [M.setS, Prg.exec]
  split
  · simp [Prg.exec, hne]
  · rename_i hc
    exact absurd ⟨hs, hun⟩ hc

/-- InternalSet of `s` leaves every other source as it is (sec-internalset). -/
theorem setS_other (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) :
    ∀ x, x ≠ s → ((M.setS s v h).exec eq σ).2.2 x = σ x := by
  intro x hx
  simp only [M.setS, Prg.exec]
  split
  · simp only [Prg.exec]; split
    · rfl
    · exact fset_ne _ _ hx
  · rfl

/-- The increment of [[Version]] (step 10.b of sec-stateproxyset, step 8 of
  sec-stateproxydefineownproperty) leaves the memory as it is and writes no source but [[Version]]. -/
theorem bumpVersion_exec (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (r : PR P) :
    ((bumpVersion r h).exec eq σ).1 = .ok () h ∧
      ∀ x, x ≠ r.version → ((bumpVersion r h).exec eq σ).2.2 x = σ x := by
  simp only [bumpVersion, M.bind_eq, M.bind, M.peekS, Prg.bind, Prg.exec]
  exact ⟨setS_res eq σ h _ _, setS_other eq σ h _ _⟩

/-- **The [[Set]] of index `n` in `push` (sec-stateproxyset steps 6, 10.a and 10.b,
  sec-createpropertysource).** Outside any reaction, on an array state proxy whose `length` source
  `ls` holds the primitive `q` with ToUint32 at most `n`, for an index `n` that has no source and is
  neither an own nor an inherited property of the target: a property source is created for `n`
  (`addedMem`) and holds `v` or a primitive StrictEquals to it, `ls` holds the Number `n + 1`, and no
  source but these two and [[Version]] is written. -/
theorem pset_push_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (n : Nat) (p : P) (hr : prxAt h i = some r) (harr : r.isArray = true)
    (hs : srcOf r.sources (.idx n) = none) (ls : Nat) (hls : srcOf r.sources PKey.length = some ls)
    (hrx : h.rx = none) (ht : tGop E h.objs r.target (.idx n) = none)
    (hig : inhIgnored E h.objs r.target (.idx n) = false) (hlt : ls < h.nsrc) (hvn : r.version < h.nsrc)
    (hvl : r.version ≠ ls) (q : P) (hq : M.resolve h ls (σ ls) = .js (.prim q)) (hqn : E.O.toU32 q ≤ n)
    (hEqN : ∀ v w, eq h.nsrc v w = svEq E.O v w)
    (hne : eq ls (.js (.prim (E.O.ofNat (n + 1)))) (σ ls) = false) (hqne : q ≠ E.O.ofNat (n + 1)) :
    ((pset E i (.idx n) (.prim p) h).exec eq σ).1 = .ok () (addedMem h i r (.idx n) (.js .undef)) ∧
      ((pset E i (.idx n) (.prim p) h).exec eq σ).2.2 ls = .js (.prim (E.O.ofNat (n + 1))) ∧
      HoldsEq E.O (M.resolve (addedMem h i r (.idx n) (.js .undef)) h.nsrc
        (((pset E i (.idx n) (.prim p) h).exec eq σ).2.2 h.nsrc)) p ∧
      (∀ x, x ≠ h.nsrc → x ≠ ls → x ≠ r.version → ((pset E i (.idx n) (.prim p) h).exec eq σ).2.2 x = σ x) := by
  have hnl : ¬ (r.isArray = true ∧ (PKey.idx n) = PKey.length) := by simp [PKey.length]
  simp only [pset, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH, hnl,
    ite_false, psetTail, hs, ht, hig, Option.isSome_none, Bool.false_or, createProp_top h i r _ _ hr hrx,
    M.pure, proxify, proxifyO, isStateProxy, kindOf, M.pureStd_app, Bool.not_false, ite_true, Bool.true_or,
    ite_self, Prg.bind_ret, Bool.false_eq_true, ite_false]
  have hn1 : h.nsrc < (addedMem h i r (.idx n) (.js .undef)).nsrc := by simp [addedMem]
  have hobj : (addedMem h i r (.idx n) (.js .undef)).objs = h.objs := rfl
  have hr1 := addedMem_prx h i r (.idx n) (.js .undef) hr
  have hres1 : ∀ σ' : Nat → SV P, σ' ls = σ ls →
      M.resolve (addedMem h i r (.idx n) (.js .undef)) ls (σ' ls) = M.resolve h ls (σ ls) := by
    intro σ' he; rw [he]
    have : h.nsrc ≠ ls := by omega
    cases σ ls <;> simp [M.resolve, addedMem, initOf_app_ne _ _ _ _ this]
  generalize addedMem h i r (.idx n) (.js .undef) = h1 at hn1 hobj hr1 hres1 ⊢
  rw [Prg.exec_bind]
  obtain ⟨a1, a2, a3⟩ := setS_prim_exec E eq σ h1 h.nsrc hn1 p hEqN
  generalize (M.setS h.nsrc (.js (.prim p)) h1).exec eq σ = qq at a1 a2 a3
  obtain ⟨res, acts, σ1⟩ := qq
  simp only at a1 a2 a3
  subst a1
  have hls1 := srcOf_app_some r.sources [(.idx n, h.nsrc)] PKey.length ls hls
  simp only [hobj, ht, M.getH, Prg.bind, hr1, extendLen, hls1, harr, ite_true, M.bind, M.peekS, Prg.exec]
  have hσ1 : σ1 ls = σ ls := a2 ls (by omega)
  have hl : M.resolve h1 ls (σ1 ls) = .js (.prim q) := by rw [hres1 σ1 hσ1, hq]
  simp only [M.bind_eq, M.bind, M.peekS, Prg.bind, Prg.exec]
  rw [hl]
  have hge : n ≥ lenOfSV E (.js (.prim q)) := hqn
  rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
  rw [Prg.exec_bind, setS_res]
  have hun : ¬ (σ1 ls = .unset ∧ M.resolve h1 ls (σ1 ls) = .js (.prim (E.O.ofNat (n + 1)))) := by
    rintro ⟨_, h2⟩; rw [hl] at h2; exact hqne (by cases h2; rfl)
  have hx := setS_exact eq σ1 h1 ls _ (by omega) (by rw [hσ1]; exact hne) hun
  rw [hx]
  simp only
  obtain ⟨b1, b2⟩ := bumpVersion_exec eq (fset σ1 ls (.js (.prim (E.O.ofNat (n + 1))))) h1
    { r with sources := r.sources ++ [(.idx n, h.nsrc)], isArray := true }
  refine ⟨b1, ?_, ?_, fun x h1x h2x h3x => ?_⟩
  · rw [b2 ls (Ne.symm hvl)]; simp
  · rw [b2 h.nsrc (by simp; omega), fset_ne _ _ (by omega)]; exact a3
  · rw [b2 x h3x, fset_ne _ _ h2x]; exact a2 x h1x

/-- Writing back the value a source holds changes nothing (sec-internalset). -/
theorem fset_same (σ : Nat → SV P) (s : Nat) : fset σ s (σ s) = σ := by
  funext x; by_cases hx : x = s
  · subst hx; simp [fset]
  · exact fset_ne _ _ hx

/-- **The final [[Set]] of `length` in `push` (sec-stateproxyset step 5, state.array.length).**
  Outside any reaction, assigning to `length` the Number it already holds (whose ToUint32 and
  ToNumber are `m`) changes no source and truncates nothing, when `length` of the target is not an
  accessor with a setter and the invariant check of ECMA-262 10.5.9 passes. -/
theorem proxySet_len_same (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (m : Nat) (hr : prxAt h i = some r) (harr : r.isArray = true)
    (ls : Nat) (hls : srcOf r.sources PKey.length = some ls) (hrx : h.rx = none)
    (hσ : σ ls = .js (.prim (E.O.ofNat m))) (hlt : ls < h.nsrc)
    (hu32 : E.O.toU32 (E.O.ofNat m) = m) (hnum : E.O.numIs (E.O.ofNat m) m = true)
    (hset : ∀ gt f e c, tGop E h.objs r.target PKey.length ≠ some (.acc gt (some f) e c))
    (hinv : E.inv.set (tGop E h.objs r.target PKey.length) (.prim (E.O.ofNat m)) = true) :
    ((proxySet E i PKey.length (.prim (E.O.ofNat m)) h).exec eq σ).1 = .ok () h ∧
      ((proxySet E i PKey.length (.prim (E.O.ofNat m)) h).exec eq σ).2.2 = σ := by
  have hal : r.isArray = true ∧ PKey.length = PKey.length := ⟨harr, rfl⟩
  simp only [proxySet, pset, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH,
    hal, ite_true, toLen, hu32, hnum, M.pure, M.pureStd_app, Prg.bind_ret, hls, M.peekS]
  simp only [and_self, ite_true, M.bind, M.pureStd_app, Prg.bind_ret, M.peekS, Prg.bind, Prg.exec, hσ, M.resolve,
    lenOfSV, hu32, Nat.sub_self, List.range'_zero, truncate, M.pure_app, Bool.false_eq_true, ite_false, psetTail, hls,
    proxify, proxifyO, isStateProxy, kindOf, M.getH, M.setS, hlt, reduceCtorEq, false_and, not_false_eq_true,
    and_true, ite_true]
  have hv : (if eq ls (SV.js (XJ.prim (E.O.ofNat m))) (σ ls) = true then σ
      else fset σ ls (SV.js (XJ.prim (E.O.ofNat m)))) = σ := by
    split
    · rfl
    · rw [← hσ]; exact fset_same σ ls

  simp only [M.bind_eq, M.bind, M.peekS, Prg.bind, Prg.exec, hσ, M.resolve, proxify, proxifyO, isStateProxy,
    kindOf, M.pure, M.pureStd_app, M.setS, hlt, reduceCtorEq, false_and, not_false_eq_true, and_true, ite_true,
    Prg.bind_ret, M.getH, ne_eq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hσ] at hv
  rw [hv]
  simp [hr, hinv, M.pure, Prg.exec, M.throw]

/-- A sequence whose first operation completes with `a` and the memory `h'`, leaving the values
  `σ'` (sec-reactivity-error-operations). -/
theorem exec_bindM {α β : Type} (m : M P α) (f : α → M P β) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (a : α) (h' : H P) (σ' : Nat → SV P)
    (h1 : ((m h).exec eq σ).1 = .ok a h') (h2 : ((m h).exec eq σ).2.2 = σ') :
    ((M.bind m f h).exec eq σ).1 = ((f a h').exec eq σ').1 ∧
      ((M.bind m f h).exec eq σ).2.2 = ((f a h').exec eq σ').2.2 := by
  unfold M.bind
  rw [Prg.exec_bind]
  generalize hq : (m h).exec eq σ = q at h1 h2
  obtain ⟨res, acts, σ1⟩ := q
  simp only at h1 h2
  subst h1; subst h2
  exact ⟨rfl, rfl⟩

/-- LengthOfArrayLike of an array state proxy whose `length` has a source holding a primitive `q`
  (sec-stateproxyget): ToUint32 of `q`, nothing changed. -/
theorem aLen_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (i : Nat)
    (r : PR P) (hr : prxAt h i = some r) (ls : Nat) (hls : srcOf r.sources PKey.length = some ls) (q : P)
    (hq : M.resolve h ls (σ ls) = .js (.prim q)) :
    ((aLen E (.prx i) h).exec eq σ).1 = .ok (E.O.toU32 q) h ∧ ((aLen E (.prx i) h).exec eq σ).2.2 = σ := by
  have hv : vGet E (.prx i) PKey.length = pget E i PKey.length := by simp [vGet, proxyOf]
  have hp : ((pget E i PKey.length h).exec eq σ).1 = .ok (.prim q) h ∧
      ((pget E i PKey.length h).exec eq σ).2.2 = σ := by
    by_cases hc : h.untrack = true ∨ ls ∈ h.owned
    · rw [pget_src_untracked E eq σ h i r _ ls hr hls hc, hq]; exact ⟨rfl, rfl⟩
    · have hu : h.untrack = false := by cases hh : h.untrack; rfl; exact absurd (Or.inl hh) hc
      rw [pget_src E eq σ h i r _ ls hr hls hu (fun hm => hc (Or.inr hm)), hq]; exact ⟨rfl, rfl⟩
  unfold aLen
  rw [hv]
  obtain ⟨c1, c2⟩ := exec_bindM _ (fun l => M.pure (lenOfJ E l)) eq σ h _ h σ hp.1 hp.2
  rw [c1, c2]
  exact ⟨rfl, rfl⟩

/-- **The contents after `push` (state.array.methods, state.array.length).** Outside any reaction,
  `a.push(v)` with a primitive `v`, on an array state proxy whose `length` source `ls` holds, as the
  memory resolves it, a primitive `q` with ToUint32 `n`, and whose index `n` has no source and is
  neither an own nor an inherited property of the target: the call returns `n + 1`; the memory then
  has a new source for index `n` (`addedMem`), which holds `v` or a primitive StrictEquals to it;
  `ls` holds the Number `n + 1`; and every other source but [[Version]] holds what it held, so the
  elements below `n` are unchanged. -/
theorem pushA_contents (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (p : P) (hr : prxAt h i = some r) (harr : r.isArray = true) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (hrx : h.rx = none) (q : P)
    (hq : M.resolve h ls (σ ls) = .js (.prim q))
    (hs : srcOf r.sources (.idx (E.O.toU32 q)) = none) (ht : tGop E h.objs r.target (.idx (E.O.toU32 q)) = none)
    (hig : inhIgnored E h.objs r.target (.idx (E.O.toU32 q)) = false) (hlt : ls < h.nsrc)
    (hvn : r.version < h.nsrc) (hvl : r.version ≠ ls) (hEqN : ∀ v w, eq h.nsrc v w = svEq E.O v w)
    (hne : eq ls (.js (.prim (E.O.ofNat (E.O.toU32 q + 1)))) (σ ls) = false)
    (hu32 : E.O.toU32 (E.O.ofNat (E.O.toU32 q + 1)) = E.O.toU32 q + 1)
    (hnum : E.O.numIs (E.O.ofNat (E.O.toU32 q + 1)) (E.O.toU32 q + 1) = true)
    (hset : ∀ gt f e c, tGop E h.objs r.target PKey.length ≠ some (.acc gt (some f) e c))
    (hinvI : E.inv.set none (.prim p) = true)
    (hinvL : E.inv.set (tGop E h.objs r.target PKey.length) (.prim (E.O.ofNat (E.O.toU32 q + 1))) = true) :
    ((pushA E (.prx i) [.prim p] h).exec eq σ).1 =
        .ok (E.O.toU32 q + 1) (addedMem h i r (.idx (E.O.toU32 q)) (.js .undef)) ∧
      ((pushA E (.prx i) [.prim p] h).exec eq σ).2.2 ls = .js (.prim (E.O.ofNat (E.O.toU32 q + 1))) ∧
      HoldsEq E.O (M.resolve (addedMem h i r (.idx (E.O.toU32 q)) (.js .undef)) h.nsrc
        (((pushA E (.prx i) [.prim p] h).exec eq σ).2.2 h.nsrc)) p ∧
      (∀ x, x ≠ h.nsrc → x ≠ ls → x ≠ r.version → ((pushA E (.prx i) [.prim p] h).exec eq σ).2.2 x = σ x) := by
  have hqne : q ≠ E.O.ofNat (E.O.toU32 q + 1) := by
    intro he
    have h2 := congrArg E.O.toU32 he
    rw [hu32] at h2
    omega
  obtain ⟨l1, l2⟩ := aLen_exec E eq σ h i r hr ls hls q hq
  unfold pushA
  obtain ⟨c1, c2⟩ := exec_bindM _ _ eq σ h _ h σ l1 l2
  rw [c1, c2]
  generalize hn : E.O.toU32 q = n at hs ht hig hne hqne hu32 hnum hinvL ⊢
  obtain ⟨p1, p2, p3, p4⟩ := pset_push_exec E eq σ h i r n p hr harr hs ls hls hrx ht hig hlt hvn hvl q hq
    (by omega) hEqN hne hqne
  have hr1 := addedMem_prx h i r (.idx n) (.js .undef) hr
  -- the [[Set]] of index `n`, with the invariant check of ECMA-262 10.5.9
  have hps : ((proxySet E i (.idx n) (.prim p) h).exec eq σ).1 = .ok () (addedMem h i r (.idx n) (.js .undef)) ∧
      ((proxySet E i (.idx n) (.prim p) h).exec eq σ).2.2 = ((pset E i (.idx n) (.prim p) h).exec eq σ).2.2 := by
    unfold proxySet
    simp only [M.bind_eq]
    rw [(exec_bindM (pset E i (.idx n) (.prim p)) _ eq σ h () _ _ p1 rfl).1,
      (exec_bindM (pset E i (.idx n) (.prim p)) _ eq σ h () _ _ p1 rfl).2]
    have hobj : (addedMem h i r (.idx n) (.js .undef)).objs = h.objs := rfl
    simp [M.bind, M.getH, Prg.bind, hr1, hobj, ht, hinvI, Prg.exec, M.pure]
  have hfor : forL (fun j => vSet E (.prx i) (.idx (n + j)) ([XJ.prim p].getD j .undef)) (List.range [XJ.prim p].length) =
      M.bind (proxySet E i (.idx n) (.prim p)) (fun _ => M.pure ()) := by
    simp [forL, vSet, proxyOf]
  rw [hfor]
  obtain ⟨e1, e2⟩ := exec_bindM (M.bind (proxySet E i (.idx n) (.prim p)) (fun _ => M.pure ()))
    (fun _ => M.bind (setLenA E (.prx i) (n + [XJ.prim p].length)) (fun _ => M.pure (n + [XJ.prim p].length)))
    eq σ h () (addedMem h i r (.idx n) (.js .undef)) ((pset E i (.idx n) (.prim p) h).exec eq σ).2.2
    (by obtain ⟨f1, _⟩ := exec_bindM _ (fun _ => M.pure ()) eq σ h () _ _ hps.1 hps.2; rw [f1]; rfl)
    (by obtain ⟨_, f2⟩ := exec_bindM _ (fun _ => M.pure ()) eq σ h () _ _ hps.1 hps.2; rw [f2]; rfl)
  rw [e1, e2]
  generalize hσ2 : ((pset E i (.idx n) (.prim p) h).exec eq σ).2.2 = σ2 at p2 p3 p4
  have hsl : setLenA E (.prx i) (n + [XJ.prim p].length) = proxySet E i PKey.length (.prim (E.O.ofNat (n + 1))) := by
    simp [setLenA, vSet, proxyOf]
  rw [hsl]
  have hhas : (addedMem h i r (.idx n) (.js .undef)).rx = none := hrx
  obtain ⟨g1, g2⟩ := proxySet_len_same E eq σ2 (addedMem h i r (.idx n) (.js .undef)) i
    { r with sources := r.sources ++ [(.idx n, h.nsrc)] } (n + 1) hr1 harr ls
    (srcOf_app_some r.sources _ PKey.length ls hls) hhas p2 (by simp [addedMem]; omega) hu32 hnum
    (fun gt f e c => hset gt f e c) hinvL
  obtain ⟨k1, k2⟩ := exec_bindM _ (fun _ => M.pure (n + [XJ.prim p].length)) eq σ2 _ () _ σ2 g1 g2
  rw [k1, k2]
  simp only [M.pure, Prg.exec, List.length_singleton]
  exact ⟨trivial, p2, p3, p4⟩

/-- **The contents after `push`, on the machine (state.array.methods, state.array.length).** In every
  state that programs reach with teardowns, the event handler `a.push(v)` with a primitive `v`, on an
  array state proxy of the memory whose `length` holds, as the memory resolves it, a primitive `q`
  with ToUint32 `n` (the initial length of an array that has never grown is covered,
  sec-createsource), whose index `n` has no source and is neither an own nor an inherited property of
  the target, leaves in the memory cell a memory in which the proxy has a source for index `n` that
  holds `v` (or a primitive StrictEquals to it), its `length` holds the Number `n + 1`, and every
  source other than these two, [[Version]] and the memory cell holds what it held: the elements
  below `n` are those of the array before the call, as for an ordinary array. -/
theorem treach_push_contents {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (p : P) (hr : prxAt h i = some r) (harr : r.isArray = true) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : M.resolve h ls (st.src.val ls) = .js (.prim q))
    (hs : srcOf r.sources (.idx (E.O.toU32 q)) = none) (ht : tGop E h.objs r.target (.idx (E.O.toU32 q)) = none)
    (hig : inhIgnored E h.objs r.target (.idx (E.O.toU32 q)) = false)
    (hEqN : ∀ v w, g.srcEquals h.nsrc v w = svEq E.O v w) (hEqL : ∀ v w, g.srcEquals ls v w = svEq E.O v w)
    (hrefl : E.O.strictEq (E.O.ofNat (E.O.toU32 q + 1)) (E.O.ofNat (E.O.toU32 q + 1)) = true)
    (hnq : E.O.strictEq (E.O.ofNat (E.O.toU32 q + 1)) q = false)
    (hu32 : E.O.toU32 (E.O.ofNat (E.O.toU32 q + 1)) = E.O.toU32 q + 1)
    (hnum : E.O.numIs (E.O.ofNat (E.O.toU32 q + 1)) (E.O.toU32 q + 1) = true)
    (hset : ∀ gt f e c, tGop E h.objs r.target PKey.length ≠ some (.acc gt (some f) e c))
    (hinvI : E.inv.set none (.prim p) = true)
    (hinvL : E.inv.set (tGop E h.objs r.target PKey.length) (.prim (E.O.ofNat (E.O.toU32 q + 1))) = true) :
    ∃ m r', (topRun g (top (M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()))) st).src.val cell = .mem m ∧
      prxAt m i = some r' ∧ srcOf r'.sources (.idx (E.O.toU32 q)) = some h.nsrc ∧
      srcOf r'.sources PKey.length = some ls ∧
      M.resolve m ls ((topRun g (top (M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()))) st).src.val ls) =
        .js (.prim (E.O.ofNat (E.O.toU32 q + 1))) ∧
      HoldsEq E.O (M.resolve m h.nsrc
        ((topRun g (top (M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()))) st).src.val h.nsrc)) p ∧
      ∀ x, x ≠ cell → x ≠ h.nsrc → x ≠ ls → x ≠ r.version →
        (topRun g (top (M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()))) st).src.val x = st.src.val x := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hlt := (srcOf_lt E h hw i r hr _ ls hls).2
  have hvn := (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2
  have hvl := version_ne_src E h hw i r hr _ ls hls
  obtain ⟨hne', hun⟩ := svEq_resolve_split E.O h ls st.src.val (.js (.prim (E.O.ofNat (E.O.toU32 q + 1))))
    (by simpa [svEq, xjEq] using hrefl) (by rw [hq]; simpa [svEq, xjEq] using hnq)
  obtain ⟨a1, a2, a3, a4⟩ := pushA_contents E g.srcEquals st.src.val (endRun h) i r p hr harr ls hls rfl q
    (by simpa [M.resolve, endRun] using hq) hs ht hig hlt hvn hvl hEqN (by rw [hEqL]; exact hne') hu32 hnum
    hset hinvI hinvL
  obtain ⟨b1, b2⟩ := exec_bindM (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()) g.srcEquals st.src.val (endRun h)
    _ _ _ a1 rfl
  obtain ⟨c1, c2⟩ := top_cell g hg.cell (M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ())) st h hm
  have hb2 : ((M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()) (endRun h)).exec g.srcEquals st.src.val).2.2 =
      ((pushA E (.prx i) [.prim p] (endRun h)).exec g.srcEquals st.src.val).2.2 := by rw [b2]; rfl
  have hb1 : ((M.bind (pushA E (.prx i) [.prim p]) (fun _ => M.pure ()) (endRun h)).exec g.srcEquals st.src.val).1 =
      .ok () (addedMem (endRun h) i r (.idx (E.O.toU32 q)) (.js .undef)) := by rw [b1]; rfl
  refine ⟨endRun (addedMem (endRun h) i r (.idx (E.O.toU32 q)) (.js .undef)),
    { r with sources := r.sources ++ [(.idx (E.O.toU32 q), (endRun h).nsrc)] }, ?_,
    addedMem_prx (endRun h) i r _ _ hr, srcOf_app_new _ _ _ hs, srcOf_app_some _ _ _ _ hls, ?_, ?_, ?_⟩
  · rw [c1, hb1]; rfl
  · rw [c2 ls (by have := (srcOf_lt E h hw i r hr _ ls hls).1; unfold cell; omega), hb2, a2]; rfl
  · rw [c2 h.nsrc (by have := hw.pos; unfold cell; omega), hb2]; simpa [M.resolve, endRun, addedMem] using a3
  · intro x hx1 hx2 hx3 hx4
    rw [c2 x hx1, hb2]; exact a4 x hx2 hx3 hx4

/-- **The value after defining a deleted key (state.proxy.define-value, steps 4, 6, 7 and 8 of
  sec-stateproxydefineownproperty).** For a key that is not an index and whose source holds `~missing~`
  (after `delete p[k]`), `Object.defineProperty(p, k, { value })` with a primitive leaves the record of the
  proxy as it was, and the source of the key holds the value or a primitive that StrictEquals finds equal
  to it (step 7, then step 1 of sec-internalset), after the [[Version]] increment of step 8. -/
theorem pdefine_missing_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (hrx : h.rx = none) (hlt : s < h.nsrc) (hvs : r.version ≠ s) (hmiss : M.resolve h s (σ s) = .missing)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    ((pdefine E i k (valDesc (.prim p)) h).exec eq σ).1 = .ok () h ∧
      HoldsEq E.O (M.resolve h s (((pdefine E i k (valDesc (.prim p)) h).exec eq σ).2.2 s)) p := by
  have hext : ∀ r' : PR P, extendLen E r' k = M.pure () := by
    intro r'
    cases k with
    | idx n => exact absurd rfl (hk n)
    | str x => simp [extendLen]; rfl
    | sym x => simp [extendLen]; rfl
  have hr' : h.prx[i]? = some r := hr
  simp only [pdefine, valDesc, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH,
    hnl, ite_false, hs, M.peekS, M.pure, proxify, proxifyO, isStateProxy, kindOf, M.pureStd_app,
    Bool.false_eq_true, or_self, reduceCtorEq]
  simp only [Prg.exec, hmiss, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ite_true]
  rw [Prg.exec_bind]
  obtain ⟨a1, _, a3⟩ := setS_prim_exec E eq σ h s hlt p hEq
  generalize (M.setS s (.js (.prim p)) h).exec eq σ = q at a1 a3
  obtain ⟨res, acts, σ1⟩ := q
  simp only at a1 a3
  subst a1
  simp only [M.bind, M.getH, Prg.bind, hr, hext, M.pure]
  rw [Prg.exec_bind]
  obtain ⟨b1, b2⟩ := bumpVersion_exec eq σ1 h r
  generalize (bumpVersion r h).exec eq σ1 = q at b1 b2
  obtain ⟨res, acts, σ2⟩ := q
  simp only at b1 b2
  subst b1
  simp only [M.bind, M.getH, Prg.bind, hinv, ite_true, M.pureStd_app, Prg.exec]
  refine ⟨trivial, ?_⟩
  rw [b2 s (Ne.symm hvs)]; exact a3

end SvelteReactivity.StateExt.Rows46Fin
