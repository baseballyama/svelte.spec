/-
  Annex D.1, chapters 04 and 06 on the machine, third part (sec-annex-d-lean-rows-04-06-fin):
  `Object.defineProperty` on a state proxy, the cases that sec-annex-d-lean-rows-04-06-gaps left
  (state.proxy.define-value, sec-stateproxydefineownproperty).

  * the value after a definition: for a key that is present (it has a source that does not hold
    `~missing~`, or no source and the target has it, as an index below the length of an array
    has), with a primitive value, the source of the key holds, as the memory resolves it, the value
    or a primitive that StrictEquals finds equal to it (step 1 of sec-internalset keeps the old one),
    and no other source changes (`pdefine_present_exec`, `pdefine_target_exec`): so in every state of
    `TReach` the handler leaves that value in the source and re-runs no effect that depends only on
    other sources, such as the readers of the `length` of an array when the index is below the
    length (`treach_define_present`, `treach_define_target`); a read of the key after the definition
    returns the value, also when the target has an accessor for the key: the getter is not called
    (`pget_after_define` for one execution; `treach_define_present_read` and
    `treach_define_target_read` of Rows46FinReach for the state that the handler leaves);
  * a key whose source holds `~missing~` (a deleted key that is not an index): the definition
    increments [[Version]] (step 8), so every effect that read the keys is scheduled
    (`pdefine_missing_version`, `treach_define_missing_reruns`), and the source then holds the value
    (`pdefine_missing_exec` of Rows46FinArray, `treach_define_missing_value` of Rows46FinReach).

  Not proved here: an object for a key that has no source (stored as a state proxy, step 7), a
  deleted index, and a new index at or beyond the length beyond the re-run of the readers of the
  length (sec-annex-d-lean-rows-04-06-gaps).

  None of these assumes that the value is not `NaN`: where [[Equals]] keeps the old value, the
  theorems say so (the value read is then StrictEquals to the new one).

  Simplifications: at the top level (ActiveReaction null); the invariant check of ECMA-262 10.5.6
  passes (`E.inv.define`, an oracle of ECMAScript); `~missing~` is for keys that are not indices
  (for an index, step 8 also performs step 10.a of sec-stateproxyset, proved in
  sec-annex-d-lean-rows-04-06-gaps for the length only); [[Equals]] of each source involved,
  including the source that CreatePropertySource is about to create (`h.nsrc`), is StrictEquals
  (`hEq`, a hypothesis on the graph: `TGraph` fixes [[Equals]] of the memory cell only).

  Clause references: sec-stateproxydefineownproperty, sec-stateproxyset, sec-stateproxyget,
  sec-createstateproxy, sec-createpropertysource, sec-createsource, sec-set, sec-internalset,
  sec-markreactions, state.proxy.define-value, state.proxy.get-tracking, state.proxy.ownkeys,
  state.array.length.
-/
import SvelteReactivity.Rows46FinQuiet

namespace SvelteReactivity.StateExt.Rows46Fin

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46 SvelteReactivity.StateExt.Rows46Gap

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The descriptor `{ value: v }` (with `writable`, `enumerable` and `configurable` absent or true:
  the only kind that step 1 of sec-stateproxydefineownproperty accepts). -/
def valDesc (v : XJ P) : DIn P := ⟨some v, none, none, none, false⟩

/-- What InternalSet leaves in a source after Set(`s`, `.js (.prim p)`) (step 1 of sec-internalset):
  the value, or the primitive it held, when [[Equals]] (StrictEquals) finds the two equal. -/
def HoldsEq (O : POracle P) (v : SV P) (p : P) : Prop :=
  ∃ q, v = .js (.prim q) ∧ (q = p ∨ O.strictEq p q = true)

/-- InternalSet of a primitive to an existing source (sec-internalset): the memory is unchanged, no
  other source changes, and the source holds, as the memory resolves it, the primitive or one that
  StrictEquals finds equal to it. -/
theorem setS_prim_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat)
    (hs : s < h.nsrc) (p : P) (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    ((M.setS s (.js (.prim p)) h).exec eq σ).1 = .ok () h ∧
      (∀ x, x ≠ s → ((M.setS s (.js (.prim p)) h).exec eq σ).2.2 x = σ x) ∧
      HoldsEq E.O (M.resolve h s (((M.setS s (.js (.prim p)) h).exec eq σ).2.2 s)) p := by
  simp only [M.setS, Prg.exec]
  split
  · rename_i hc
    simp only [Prg.exec]
    refine ⟨trivial, fun x hx => ?_, ?_⟩
    · split
      · rfl
      · exact fset_ne _ _ hx
    · split
      · rename_i he
        rw [hEq] at he
        cases hv : σ s with
        | js y =>
          rw [hv] at he
          cases y with
          | prim q => exact ⟨q, rfl, Or.inr (by simpa [svEq, xjEq] using he)⟩
          | _ => simp [svEq, xjEq] at he
        | _ => rw [hv] at he; simp [svEq] at he
      · exact ⟨p, by simp [M.resolve], Or.inl rfl⟩
  · rename_i hc
    have : σ s = .unset ∧ M.resolve h s (σ s) = .js (.prim p) :=
      Decidable.byContradiction (fun hn => hc ⟨hs, hn⟩)
    exact ⟨rfl, fun _ _ => rfl, p, this.2, Or.inl rfl⟩

/-- The sources that a run writes (sec-set): a source changed by a run is one that it writes. -/
theorem changes_written {S α : Type} (eq : Nat → S → S → Bool) (x : Nat) :
    ∀ (σ : Nat → S) (p : Prg S α), p.Changes eq x σ → x ∈ Prg.Act.written (p.exec eq σ).2.1
  | _, .ret _, hc => hc.elim
  | σ, .get t k, hc => by
    simp only [Prg.exec, Prg.Act.written]; exact changes_written eq x σ (k (σ t)) hc
  | σ, .peek t k, hc => by
    simp only [Prg.exec, Prg.Act.written]; exact changes_written eq x σ (k (σ t)) hc
  | σ, .set t v k, hc => by
    simp only [Prg.exec, Prg.Act.written, List.mem_cons]
    rcases hc with ⟨rfl, _⟩ | hc
    · exact Or.inl rfl
    · exact Or.inr (changes_written eq x _ k hc)

/-- InternalSet writes at most its source (sec-internalset). -/
theorem setS_written (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) :
    ∀ x ∈ Prg.Act.written ((M.setS s v h).exec eq σ).2.1, x = s := by
  intro x hx
  simp only [M.setS, Prg.exec] at hx
  split at hx
  · simp [Prg.exec, Prg.Act.written] at hx; exact hx
  · simp [Prg.exec, Prg.Act.written] at hx

/-- A key found in [[Sources]] after a source was appended for it (step 2 of
  sec-createpropertysource). -/
theorem srcOf_app_new : ∀ (l : List (PKey × Nat)) (k : PKey) (s : Nat), srcOf l k = none →
    srcOf (l ++ [(k, s)]) k = some s
  | [], k, s, _ => by simp [srcOf]
  | (k', s') :: l, k, s, hs => by
    simp only [srcOf, List.cons_append] at hs ⊢
    split at hs
    · cases hs
    · rename_i he; simp only [he, ite_false]; exact srcOf_app_new l k s hs

/-- The memory after CreatePropertySource(P, key, v) outside any reaction (sec-createpropertysource,
  sec-createsource): a new source numbered `nsrc` with the initial value `v`, appended to
  [[Sources]] of the proxy, not owned. -/
def addedMem (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : SV P) : H P :=
  { h with nsrc := h.nsrc + 1, inits := h.inits ++ [(h.nsrc, v)],
           prx := lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } }

/-- CreatePropertySource outside any reaction (sec-createpropertysource step 1: the source is not
  owned, since no reaction runs). -/
theorem createProp_top (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : SV P)
    (hr : prxAt h i = some r) (hrx : h.rx = none) :
    createProp i k v h = .ret (.ok h.nsrc (addedMem h i r k v)) := by
  have hr' : h.prx[i]? = some r := hr
  have hl : (lset h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] })[i]? =
      some { r with sources := r.sources ++ [(k, h.nsrc)] } := lset_self _ _ _ r hr'
  simp [createProp, ownAs, inReaction, hrx, M.newSrc, addSource, prxAt, hr', M.bind, M.pure, Prg.bind, addedMem]

/-- The record of the proxy in the memory after CreatePropertySource (sec-createpropertysource). -/
theorem addedMem_prx (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : SV P) (hr : prxAt h i = some r) :
    prxAt (addedMem h i r k v) i = some { r with sources := r.sources ++ [(k, h.nsrc)] } :=
  lset_self _ _ _ r hr

/-! ### A present key -/

/-- **Redefining a present key (state.proxy.define-value, step 7 of
  sec-stateproxydefineownproperty).** Outside any reaction, `Object.defineProperty(p, k, { value })`
  with a primitive, for a key (not `length` of an array) that has a source `s` that does not hold
  `~missing~`, when the invariant check of ECMA-262 10.5.6 passes: the memory is unchanged, the run
  writes no source but `s`, and `s` then holds, as the memory resolves it, the value or a primitive
  that StrictEquals finds equal to it. [[Version]] is not incremented (step 8 applies to new keys
  only). -/
theorem pdefine_present_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hlt : s < h.nsrc) (hpres : M.resolve h s (σ s) ≠ .missing)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, eq s v w = svEq E.O v w) :
    ((pdefine E i k (valDesc (.prim p)) h).exec eq σ).1 = .ok () h ∧
      (∀ x ∈ Prg.Act.written ((pdefine E i k (valDesc (.prim p)) h).exec eq σ).2.1, x = s) ∧
      HoldsEq E.O (M.resolve h s (((pdefine E i k (valDesc (.prim p)) h).exec eq σ).2.2 s)) p := by
  have hpres' : decide (M.resolve h s (σ s) ≠ SV.missing) = true := by simp [hpres]
  simp only [pdefine, valDesc, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH,
    hnl, ite_false, hs, M.peekS, M.pure, proxify, proxifyO, isStateProxy, kindOf, M.pureStd_app,
    Bool.false_eq_true, or_self, reduceCtorEq]
  simp only [Prg.exec, hpres', Bool.not_true, Bool.false_eq_true, ite_false, Prg.Act.written]
  rw [Prg.exec_bind]
  obtain ⟨a1, _, a3⟩ := setS_prim_exec E eq σ h s hlt p hEq
  have a4 := setS_written eq σ h s (.js (.prim p))
  generalize (M.setS s (.js (.prim p)) h).exec eq σ = q at a1 a3 a4
  obtain ⟨res, acts, σ1⟩ := q
  simp only at a1 a3 a4
  subst a1
  simp only [M.bind, M.getH, Prg.bind, hinv, ite_true, M.pureStd_app, Prg.exec, List.append_nil]
  exact ⟨trivial, a4, a3⟩

/-- **Defining a key that the target has and that has no source (state.proxy.define-value,
  steps 5 and 7 of sec-stateproxydefineownproperty).** Outside any reaction,
  `Object.defineProperty(p, k, { value })` with a primitive, for a key (not `length` of an array)
  that has no source and that the target has as an own property (an index below the length of an
  array, or an accessor of the target, `has` is true), when the invariant check passes: a property
  source is created (CreatePropertySource, the memory `addedMem`), the run writes no source but the
  new one, and the new source holds, as the memory resolves it, the value or one StrictEquals to
  it. [[Version]] and the `length` are not written (step 8 does not apply), and no user function of
  the target (a getter or a setter) is called. -/
theorem pdefine_target_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = none) (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hd : (tGop E h.objs r.target k).isSome = true)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, eq h.nsrc v w = svEq E.O v w) :
    ((pdefine E i k (valDesc (.prim p)) h).exec eq σ).1 = .ok () (addedMem h i r k (.js .undef)) ∧
      (∀ x ∈ Prg.Act.written ((pdefine E i k (valDesc (.prim p)) h).exec eq σ).2.1, x = h.nsrc) ∧
      HoldsEq E.O (M.resolve (addedMem h i r k (.js .undef)) h.nsrc
        (((pdefine E i k (valDesc (.prim p)) h).exec eq σ).2.2 h.nsrc)) p := by
  simp only [pdefine, valDesc, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH,
    hnl, ite_false, hs, M.pure, M.pureStd_app, Bool.false_eq_true, or_self, reduceCtorEq,
    createProp_top h i r k _ hr hrx, hd, proxify, proxifyO, isStateProxy, kindOf]
  have hn1 : h.nsrc < (addedMem h i r k (.js .undef)).nsrc := by simp [addedMem]
  rw [Prg.exec_bind]
  obtain ⟨a1, _, a3⟩ := setS_prim_exec E eq σ (addedMem h i r k (.js .undef)) h.nsrc hn1 p hEq
  have a4 := setS_written eq σ (addedMem h i r k (.js .undef)) h.nsrc (.js (.prim p))
  generalize (M.setS h.nsrc (.js (.prim p)) (addedMem h i r k (.js .undef))).exec eq σ = q at a1 a3 a4
  obtain ⟨res, acts, σ1⟩ := q
  simp only at a1 a3 a4
  subst a1
  have hobj : (addedMem h i r k (.js .undef)).objs = h.objs := rfl
  simp only [M.bind, M.getH, Prg.bind, Bool.not_true, Bool.false_eq_true, ite_false, Prg.exec, hobj, hinv, ite_true,
    M.pureStd_app, List.append_nil]
  exact ⟨trivial, a4, a3⟩

/-- **The value read after a definition (state.proxy.define-value, state.proxy.get-tracking).**
  Outside any reaction and outside `untrack`, `Object.defineProperty(p, k, { value }); p[k]` with a
  primitive, for a present key as in `pdefine_present_exec` or `pdefine_target_exec`, returns the
  value or a primitive that StrictEquals finds equal to it: the read finds the source of the key
  (step 5 of sec-stateproxyget). When the target has an accessor for the key, the read does not
  call its getter (the source exists, so step 6 is not reached). -/
theorem pget_after_define (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (hr : prxAt h i = some r)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hrx : h.rx = none)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hcase : (∃ s, srcOf r.sources k = some s ∧ s < h.nsrc ∧ M.resolve h s (σ s) ≠ .missing ∧
        ∀ v w, eq s v w = svEq E.O v w) ∨
      (srcOf r.sources k = none ∧ (tGop E h.objs r.target k).isSome = true ∧
        ∀ v w, eq h.nsrc v w = svEq E.O v w)) :
    ∃ q h', ((M.bind (pdefine E i k (valDesc (.prim p))) (fun _ => pget E i k) h).exec eq σ).1 =
      .ok (.prim q) h' ∧ (q = p ∨ E.O.strictEq p q = true) := by
  have read : ∀ (h1 : H P) (r1 : PR P) (s : Nat), prxAt h1 i = some r1 → srcOf r1.sources k = some s →
      ∀ σ1 : Nat → SV P, HoldsEq E.O (M.resolve h1 s (σ1 s)) p →
      ∃ q h', ((pget E i k h1).exec eq σ1).1 = .ok (.prim q) h' ∧ (q = p ∨ E.O.strictEq p q = true) := by
    intro h1 r1 s hr1 hs1 σ1 ⟨q, hq, hqp⟩
    refine ⟨q, h1, ?_, hqp⟩
    by_cases hc : h1.untrack = true ∨ s ∈ h1.owned
    · rw [pget_src_untracked E eq σ1 h1 i r1 k s hr1 hs1 hc, hq]; rfl
    · have hu : h1.untrack = false := by cases hh : h1.untrack; rfl; exact absurd (Or.inl hh) hc
      rw [pget_src E eq σ1 h1 i r1 k s hr1 hs1 hu (fun hm => hc (Or.inr hm)), hq]; rfl
  unfold M.bind
  rw [Prg.exec_bind]
  rcases hcase with ⟨s, hs, hlt, hpres, hEq⟩ | ⟨hs, hd, hEq⟩
  · obtain ⟨a1, _, a3⟩ := pdefine_present_exec E eq σ h i r k p s hr hs hnl hrx hlt hpres hinv hEq
    generalize (pdefine E i k (valDesc (.prim p)) h).exec eq σ = q at a1 a3
    obtain ⟨res, acts, σ1⟩ := q
    simp only at a1 a3
    subst a1
    exact read h r s hr hs σ1 a3
  · obtain ⟨a1, _, a3⟩ := pdefine_target_exec E eq σ h i r k p hr hs hnl hrx hd hinv hEq
    generalize (pdefine E i k (valDesc (.prim p)) h).exec eq σ = q at a1 a3
    obtain ⟨res, acts, σ1⟩ := q
    simp only at a1 a3
    subst a1
    exact read _ _ h.nsrc (addedMem_prx h i r k _ hr) (srcOf_app_new _ _ _ hs) σ1 a3

/-- A run changes a source in a continuation after a part that it runs first (sec-set). -/
theorem changes_bind_right {S α β : Type} (eq : Nat → S → S → Bool) (x : Nat) (f : α → Prg S β) :
    ∀ (σ : Nat → S) (p : Prg S α), (f (p.exec eq σ).1).Changes eq x (p.exec eq σ).2.2 → (p.bind f).Changes eq x σ
  | σ, .ret a, hc => hc
  | σ, .get t k, hc => changes_bind_right eq x f σ (k (σ t)) hc
  | σ, .peek t k, hc => changes_bind_right eq x f σ (k (σ t)) hc
  | σ, .set t v k, hc => Or.inr (changes_bind_right eq x f _ k hc)

/-- The sources of one record of a well-formed memory are distinct (sec-state-proxy-records). -/
theorem nodup_block : ∀ (l : List (PR P)) (i : Nat) (r : PR P), l[i]? = some r → (allSrcs l).Nodup →
    (r.version :: r.sources.map (·.2)).Nodup
  | [], _, _, h, _ => by simp at h
  | a :: l, 0, r, h, hn => by
    simp at h; subst h
    simp only [allSrcs] at hn
    exact (List.nodup_append.mp hn).1
  | a :: l, j + 1, r, h, hn => by
    simp at h
    simp only [allSrcs] at hn
    exact nodup_block l j r h (List.nodup_append.mp hn).2.1

/-- [[Version]] of a proxy is not the source of one of its keys (sec-state-proxy-records). -/
theorem version_ne_src (E : Env P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r)
    (k : PKey) (s : Nat) (hs : srcOf r.sources k = some s) : r.version ≠ s := by
  have hb := nodup_block h.prx i r hr hw.nodup
  have hm : s ∈ r.sources.map (·.2) := List.mem_map.mpr ⟨(k, s), srcOf_mem _ k s hs, rfl⟩
  intro he
  rw [List.nodup_cons] at hb
  exact hb.1 (he ▸ hm)

/-- InternalSet leaves the memory as it is (sec-internalset). -/
theorem setS_res (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (s : Nat) (v : SV P) :
    ((M.setS s v h).exec eq σ).1 = .ok () h := by
  simp only [M.setS, Prg.exec]; split <;> rfl

/-! ### A key whose source holds `~missing~` -/

/-- **Defining a deleted key increments [[Version]] (state.proxy.define-value, steps 6 and 8 of
  sec-stateproxydefineownproperty).** Outside any reaction, `Object.defineProperty(p, k, { value })`
  with a primitive, for a key that is not an index and whose source holds `~missing~` (as after
  `delete p[k]`, sec-stateproxydelete), performs a Set of [[Version]] that changes it: `has` is false
  (step 6), so step 8 increments [[Version]], whatever the invariant check then does. -/
theorem pdefine_missing_version (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hk : ∀ n, k ≠ .idx n) (hnl : ¬ (r.isArray = true ∧ k = PKey.length))
    (hrx : h.rx = none) (hvlt : r.version < h.nsrc) (hmiss : M.resolve h s (σ s) = .missing)
    (hEq : ∀ v w, eq r.version v w = svEq E.O v w) :
    (pdefine E i k (valDesc (.prim p)) h).Changes eq r.version σ := by
  have hr' : h.prx[i]? = some r := hr
  have hext : ∀ r' : PR P, extendLen E r' k = M.pure () := by
    intro r'
    cases k with
    | idx n => exact absurd rfl (hk n)
    | str x => simp [extendLen]; rfl
    | sym x => simp [extendLen]; rfl
  simp only [pdefine, valDesc, hr, M.bind_eq, M.bind, checkMutation_ok h r.version (Or.inl hrx), Prg.bind, M.getH,
    hnl, ite_false, hs, M.peekS, M.pure, proxify, proxifyO, isStateProxy, kindOf, M.pureStd_app,
    Bool.false_eq_true, or_self, reduceCtorEq]
  simp only [Prg.Changes, hmiss, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ite_true]
  refine changes_bind_right eq r.version _ σ _ ?_
  rw [setS_res]
  simp only [M.bind, M.getH, Prg.bind, hr', hext, M.pure, bumpVersion, M.bind_eq]
  rw [hr]
  simp only [M.bind, M.pure, Prg.bind]
  exact bump_changes eq _ h r.version E.O hEq hvlt _

/-! ### On the machine -/

/-- **The value after a definition, and nothing else re-runs, on the machine
  (state.proxy.define-value, state.proxy.get-tracking).** In every state that programs reach with
  teardowns, an event handler `Object.defineProperty(p, k, { value })` with a primitive, for a key of
  a proxy of the memory (not `length` of an array) that has a source `s` not holding `~missing~`,
  when the invariant check passes, leaves in the memory cell a memory in which the proxy has the same
  record and `s` holds, as the memory resolves it, the value or a primitive StrictEquals to it; and
  it schedules no effect that was not scheduled and whose dependencies are sources other than `s`
  and the memory cell (such as the readers of the keys, whose [[Version]] is not written). -/
theorem treach_define_present {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hpres : M.resolve h s (st.src.val s) ≠ .missing)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, g.srcEquals s v w = svEq E.O v w) :
    (∃ m, (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val cell = .mem m ∧
      prxAt m i = some r ∧
      HoldsEq E.O (M.resolve m s ((topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val s)) p) ∧
    ∀ e, SrcDeps st e (fun x => x ≠ cell ∧ x ≠ s) →
      e ∈ (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).sched → e ∈ st.sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have ⟨hs0, hlt⟩ := srcOf_lt E h hw i r hr k s hs
  obtain ⟨a1, a2, a3⟩ := pdefine_present_exec E g.srcEquals st.src.val (endRun h) i r k p s hr hs hnl rfl hlt
    (by simpa [M.resolve, endRun] using hpres) hinv hEq
  obtain ⟨c1, c2⟩ := top_cell g hg.cell (pdefine E i k (valDesc (.prim p))) st h hm
  refine ⟨⟨endRun h, ?_, hr, ?_⟩, fun e hd hsch => top_quiet st h hm _ e (fun d hdm => ?_) hsch⟩
  · rw [c1, a1]; rfl
  · rw [c2 s (by unfold cell; omega)]; simpa [M.resolve, endRun] using a3
  · obtain ⟨x, hx, hxc, hxs⟩ := hd d hdm
    exact ⟨x, hx, hxc, fun hc => hxs (a2 x (changes_written _ x _ _ hc))⟩

/-- **Defining an index below the length re-runs no reader of the length, on the machine
  (state.proxy.define-value, state.array.length).** In every state that programs reach with
  teardowns, an event handler `Object.defineProperty(a, k, { value })` with a primitive, for a key of
  a proxy of the memory that has no source and that its target has (an index below the length of an
  array state proxy, or an accessor of the target), when the invariant check passes, leaves in the
  memory cell a memory in which the key has a new source holding, as the memory resolves it, the
  value or a primitive StrictEquals to it; and it schedules no effect that was not scheduled and whose
  dependencies are sources other than the new one and the memory cell (such as the readers of the
  `length`, or of the keys). -/
theorem treach_define_target {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P} (hm : st.src.val cell = .mem h) (i : Nat)
    (r : PR P) (k : PKey) (p : P) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hd : (tGop E h.objs r.target k).isSome = true)
    (hinv : E.inv.define (tExt E r.target) (tGop E h.objs r.target k) (.prim p) = true)
    (hEq : ∀ v w, g.srcEquals h.nsrc v w = svEq E.O v w) :
    (∃ m r', (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val cell = .mem m ∧
      prxAt m i = some r' ∧ srcOf r'.sources k = some h.nsrc ∧
      HoldsEq E.O (M.resolve m h.nsrc ((topRun g (top (pdefine E i k (valDesc (.prim p)))) st).src.val h.nsrc)) p) ∧
    ∀ e, SrcDeps st e (fun x => x ≠ cell ∧ x ≠ h.nsrc) →
      e ∈ (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).sched → e ∈ st.sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  obtain ⟨a1, a2, a3⟩ := pdefine_target_exec E g.srcEquals st.src.val (endRun h) i r k p hr hs hnl rfl hd hinv hEq
  obtain ⟨c1, c2⟩ := top_cell g hg.cell (pdefine E i k (valDesc (.prim p))) st h hm
  refine ⟨⟨endRun (addedMem (endRun h) i r k (.js .undef)), { r with sources := r.sources ++ [(k, h.nsrc)] },
    ?_, addedMem_prx (endRun h) i r k _ hr, srcOf_app_new _ _ _ hs, ?_⟩,
    fun e hd hsch => top_quiet st h hm _ e (fun d hdm => ?_) hsch⟩
  · rw [c1, a1]; rfl
  · rw [c2 h.nsrc (by have := hw.pos; unfold cell; omega)]; simpa [M.resolve, endRun, addedMem] using a3
  · obtain ⟨x, hx, hxc, hxs⟩ := hd d hdm
    exact ⟨x, hx, hxc, fun hc => hxs (a2 x (changes_written _ x _ _ hc))⟩

/-- **Defining a deleted key re-runs the readers of the keys, on the machine
  (state.proxy.define-value, state.proxy.ownkeys).** In every state that programs reach with
  teardowns, an event handler `Object.defineProperty(p, k, { value })` with a primitive, for a key of a
  proxy of the memory that is not an index and whose source holds `~missing~` (as the memory resolves
  it, after `delete p[k]`), schedules every live effect, not held by a batch, that depends on the
  [[Version]] of the proxy, as every reaction that read the keys of the proxy does
  (`pownKeys_tracked`, Theorem D). -/
theorem treach_define_missing_reruns {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (hk : ∀ n, k ≠ .idx n)
    (hnl : ¬ (r.isArray = true ∧ k = PKey.length)) (hmiss : M.resolve h s (st.src.val s) = .missing)
    (hEq : ∀ v w, g.srcEquals r.version v w = svEq E.O v w)
    (e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held)
    (hd : ∃ d ∈ st.effDeps e, d.sig = .src r.version) :
    e ∈ (topRun g (top (pdefine E i k (valDesc (.prim p)))) st).sched := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hvlt := (hw.srcs _ (allSrcs_mem (show h.prx[i]? = some r from hr)).1).2
  exact top_write_schedules hgr hrm (treach_sreach hreach) hm _ r.version e he hl hh hd
    (pdefine_missing_version E g.srcEquals st.src.val (endRun h) i r k p s hr hs hk hnl rfl hvlt
      (by simpa [M.resolve, endRun] using hmiss) hEq)

end SvelteReactivity.StateExt.Rows46Fin
