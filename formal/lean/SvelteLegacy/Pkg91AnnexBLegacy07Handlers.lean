/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): the requirements on legacy props
  (sec-legacy-prop-values) for whole handlers. `Pkg91AnnexBLegacy07Reqs` states them for one write
  between two flushes; here a handler performs several writes of the parent and of the child, with
  reads between them, and the mutation or the default value can be anywhere in it.
-/
import SvelteLegacy.Pkg91AnnexBLegacy07Defaults

namespace SvelteLegacy.Pkg91AnnexBLegacy07

open SvelteCore SvelteLegacy.LegacyFull

section
variable {P : Prog}

/-! ## Several writes of the parent -/

/-- The writes of a handler of the parent, in order. -/
def writes (P : Prog) (st : St) (ws : List (Nat × List String × Val)) : St :=
  ws.foldl (fun s w => writeSrc P s w.1 w.2.1 w.2.2) st

theorem writes_last : ∀ (ws : List (Nat × List String × Val)) (st : St),
    (writes P st ws).last = st.last ∧ (writes P st ws).cells = st.cells
  | [], _ => ⟨rfl, rfl⟩
  | w :: ws, st => by
    obtain ⟨a, b⟩ := writes_last ws (writeSrc P st w.1 w.2.1 w.2.2)
    obtain ⟨c, d, _⟩ := writeSrc_last P st w.1 w.2.1 w.2.2
    exact ⟨a.trans c, b.trans d⟩

theorem writes_after : ∀ (ws : List (Nat × List String × Val)) (st : St), After st (writes P st ws)
  | [], st => After.refl st
  | w :: ws, st => (writeSrc_after P st w.1 w.2.1 w.2.2).trans (writes_after ws _)

/-- If the parent passes another value after several writes, the passed expression is evaluated again.
    A member assignment `x.k... = w` counts if the parent is not immutable and the expression
    references `x` (`write_reevaluates`). -/
theorem writes_reevaluate (j : Nat) : ∀ (ws : List (Nat × List String × Val)) (st : St),
    (∀ w ∈ ws, w.2.1 = [] ∨ (P.parentImmutable = false ∧ w.1 ∈ (P.prop j).passed.deps)) →
    passedVal P (writes P st ws) j ≠ passedVal P st j → Reevaluated P st (writes P st ws) j
  | [], _, _, h => absurd rfl h
  | w :: ws, st, hd, h => by
    have h1 := writeSrc_after P st w.1 w.2.1 w.2.2
    have h2 := writes_after (P := P) ws (writeSrc P st w.1 w.2.1 w.2.2)
    by_cases hc : passedVal P (writeSrc P st w.1 w.2.1 w.2.2) j = passedVal P st j
    · obtain ⟨x, hx, hv⟩ := writes_reevaluate j ws _ (fun v hv => hd v (List.mem_cons_of_mem _ hv))
        (by rw [hc]; exact h)
      refine ⟨x, hx, ?_⟩
      have a := h1.ver_le (.src x)
      have b := h2.ver_le (.src x)
      simp only [ver] at a b
      show ((writes P (writeSrc P st w.1 w.2.1 w.2.2) ws).srcs x).2 ≠ _
      omega
    · obtain ⟨x, hx, hv⟩ := write_reevaluates st w.1 w.2.1 w.2.2 j hc (hd w List.mem_cons_self)
      refine ⟨x, hx, ?_⟩
      have a := h1.ver_le (.src x)
      have b := h2.ver_le (.src x)
      simp only [ver] at a b
      show ((writes P (writeSrc P st w.1 w.2.1 w.2.2) ws).srcs x).2 ≠ _
      omega

/-- **Updates by several writes** (legacy.props.update). `prop_update` for all the writes of a handler
    of the parent: what counts is the value that the parent passes at the flush. -/
theorem prop_update_writes (st : St) (hq : Quiet P st) (ws : List (Nat × List String × Val)) (j : Nat)
    (hd : ∀ w ∈ ws, w.2.1 = [] ∨ (P.parentImmutable = false ∧ w.1 ∈ (P.prop j).passed.deps))
    (hch : passedVal P (writes P st ws) j ≠ passedVal P st j) :
    propVal P (flush P (writes P st ws)) j =
      (if passedVal P (writes P st ws) j = .undef then fallbackValue st j
        else passedVal P (writes P st ws) j) ∧
    ∀ i e, P.entries[i]? = some e → e.readsProp j →
      propVal P (flush P (writes P st ws)) j ≠ (st.cells false j).val.1 → Runs P (writes P st ws) i e := by
  have hre := writes_reevaluate j ws st hd hch
  obtain ⟨hl, hc⟩ := writes_last (P := P) ws st
  have hv := propVal_reevaluated hq hc j hre
  refine ⟨by rw [hv, received_eq, hc]; rfl, fun i e he hr hne => ?_⟩
  exact reader_runs hq hl hc j hre (not_equal_of_ne (by rw [← hv]; exact hne)) i e he hr

/-- **When an entry of the child runs after several writes** (legacy.props.equality,
    legacy.props.object-change, legacy.immutable.props). `child_runs_iff` for all the writes of a
    handler of the parent: the value at the flush is compared with the one that the prop had after
    the previous flush, so a primitive value that is changed and changed back runs nothing, and an
    object runs the entry whenever the passed expression was invalidated. -/
theorem child_runs_iff_writes (st : St) (hq : Quiet P st) (ws : List (Nat × List String × Val))
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hc : e.child = true)
    (hk : e.kind = .reactive ∨ e.kind = .template) (hd : ∀ r ∈ e.reads, P.direct r.1 = false) :
    Runs P (writes P st ws) i e ↔ ∃ r ∈ e.reads, Reevaluated P st (writes P st ws) r.1 ∧
      legacyEquals O P.strict (received P (writes P st ws) r.1) (propVal P st r.1) = false := by
  obtain ⟨hl, hcs⟩ := writes_last (P := P) ws st
  rw [runs_iff P hq hl i e he]
  have hs : ∀ s, s ∈ sigs P e ↔ ∃ r ∈ e.reads, s = .prop r.1 := by
    intro s
    have hk' : ¬ (e.kind = .pre ∨ e.kind = .user) := by rcases hk with h | h <;> simp [h]
    simp only [sigs, hk', ite_false, List.append_nil, List.mem_flatMap, hc, ite_true]
    constructor
    · rintro ⟨r, hr, h⟩; exact ⟨r, hr, by simpa [propSigs, hd r hr] using h⟩
    · rintro ⟨r, hr, h⟩; exact ⟨r, hr, by simpa [propSigs, hd r hr] using h⟩
  constructor
  · rintro ⟨s, hsig, hv⟩
    obtain ⟨r, hr, rfl⟩ := (hs s).mp hsig
    refine ⟨r, hr, ?_⟩
    simpa [propVal, hd r hr] using (prop_ver_iff hq hcs r.1).mp hv
  · rintro ⟨r, hr, hv⟩
    refine ⟨.prop r.1, (hs _).mpr ⟨r, hr, rfl⟩, (prop_ver_iff hq hcs r.1).mpr ?_⟩
    simpa [propVal, hd r hr] using hv

/-- **Lifecycle callbacks that do not read the prop** (legacy.props.update,
    sec-legacy-lifecycle-client): the `beforeUpdate` and `afterUpdate` callbacks of a legacy child
    depend on every prop. They run after a handler of the parent whenever, in a child that is not
    immutable, an expression passed for some prop was invalidated; in an immutable one, whenever
    some passed value is not StrictEquals to the previous one. -/
theorem callbacks_run (st : St) (hq : Quiet P st) (ws : List (Nat × List String × Val))
    (j : Nat) (hj : j < P.props.length) (hre : Reevaluated P st (writes P st ws) j)
    (hi : P.child = .legacy false ∨ (P.child = .legacy true ∧
      strictEquals O (passedVal P (writes P st ws) j) (st.cells true j).val.1 = false))
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hc : e.child = true)
    (hk : e.kind = .pre ∨ e.kind = .user) : Runs P (writes P st ws) i e := by
  obtain ⟨hl, hcs⟩ := writes_last (P := P) ws st
  rw [runs_iff P hq hl i e he]
  obtain ⟨x, hx, hv⟩ := hre
  rcases hi with hi | ⟨hi, hne⟩
  · refine ⟨.src x, ?_, hv⟩
    simp only [sigs, hk, ite_true, updateSigs, hc, hi]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨j, hj, x, hx, rfl⟩
  · refine ⟨.raw j, ?_, (raw_ver_iff hq hcs j).mpr ⟨⟨x, ?_, hv⟩, hne⟩⟩
    · simp only [sigs, hk, ite_true, updateSigs, hc, hi]
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      simp only [List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
    · have hp : P.prop j = P.props[j] := by simp [Prog.prop, hj]
      exact List.mem_flatMap.mpr ⟨P.props[j], List.getElem_mem hj, by rw [← hp]; exact hx⟩

/-- **An assignment by the child to its own prop runs its lifecycle callbacks**
    (sec-legacy-lifecycle-client, legacy.lifecycle.triggers): in a legacy child, immutable or not, if the
    parent did not bind prop `j` and the child assigns it a value that is not Equal to the one that it has,
    every `beforeUpdate` and `afterUpdate` entry of the child runs in the next flush, also one that reads no
    prop. (svelte 5.59.2 runs none, sec-annex-f-lifecycle-own-prop.) -/
theorem own_write_callbacks (st : St) (hq : Quiet P st) (j : Nat) (hj : j < P.props.length) (w : Val)
    (hb : (P.prop j).passed.isBind = false) (hl : P.child ≠ .runes)
    (hne : legacyEquals O P.strict w (st.cells false j).val.1 = false)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hc : e.child = true)
    (hk : e.kind = .pre ∨ e.kind = .user) : Runs P (assignProp P st j w) i e := by
  have hst1 : assignProp P st j w = override P (refresh P st j) j w := by simp [assignProp, hb]
  have hc0 : (refresh P st j).cells false j = st.cells false j := by
    simp [refresh, freshCell, hq.cells false j]
  have hns : cellStale P (assignProp P st j w) false j = false := by
    rw [hst1, override_stale]; exact fresh_refresh st j
  rw [runs_iff P hq (assignProp_last P st j w).1 i e he]
  refine ⟨.prop j, ?_, ?_⟩
  · have hown : Sig.prop j ∈ ownSigs P := by
      simp only [ownSigs, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
      exact ⟨j, ⟨hj, hb⟩, rfl⟩
    simp only [sigs, hk, ite_true, updateSigs, hc, Bool.not_true, Bool.false_eq_true, ite_false]
    refine List.mem_append_right _ ?_
    cases h : P.child with
    | runes => exact absurd h hl
    | legacy b => cases b <;> exact List.mem_append_right _ hown
  · show (freshCell P (assignProp P st j w) false j).val.2 ≠ (st.cells false j).val.2
    simp only [freshCell, hns, Bool.false_eq_true, ite_false]
    rw [hst1, override_val, hc0, jsSet_ver_iff]
    exact hne

/-! ## A mutation anywhere in a handler -/

theorem refresh_idem (st : St) (j : Nat) : refresh P (refresh P st j) j = refresh P st j := by
  have h : (refresh P (refresh P st j) j).cells = (refresh P st j).cells := by
    funext r i
    show (if r = false ∧ i = j then freshCell P (refresh P st j) false j else _) = _
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [freshCell, fresh_refresh st i]
    · rfl
  calc refresh P (refresh P st j) j
      = { refresh P st j with cells := (refresh P (refresh P st j) j).cells } := rfl
    _ = refresh P st j := by rw [h]

theorem mutate_refresh (st : St) (j : Nat) (path : List String) (w : Val) :
    mutateProp P (refresh P st j) j path w = mutateProp P st j path w := by
  unfold mutateProp
  rw [refresh_idem]

theorem holder_obj {h : Heap} {v : Val} {path : List String} {r : Nat × String}
    (hh : holder h v path = some r) : v.isObj = true := by
  cases v <;> simp [holder, Val.isObj] at hh ⊢

/-- A mutation of a bound prop invalidates the binding of the parent, in every state
    (legacy.props.mutation, legacy.props.bind-runes-child-mutation). -/
theorem bound_mutation_any (s : St) (j x : Nat) (key : Option String) (path : List String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (himm : P.parentImmutable = false)
    (hobj : (passedVal P s j).isObj = true) (a : Nat) (k : String)
    (hh : holder s.heap (propVal P (refresh P s j) j) path = some (a, k)) :
    let s1 := mutateProp P s j path w
    (s.srcs x).2 < (s1.srcs x).2 ∧ s1.cells = (refresh P s j).cells ∧ (w ≠ .undef → s1.heap a k = w) := by
  have := bound_mutation_fresh (P := P) (refresh P s j) j (refresh_idem s j) x key path w hp himm hobj a k hh
  rw [mutate_refresh] at this
  exact this

/-- An entry of the parent that reads `x` runs in the flush at the end of a handler in which `x` was
    invalidated at some point. -/
theorem parent_reader_runs {st s1 : St} (hq : Quiet P st) (hl : s1.last = st.last) {x : Nat}
    (hlt : (st.srcs x).2 < (s1.srcs x).2) (i : Nat) (e : Entry) (he : P.entries[i]? = some e)
    (hr : e.readsSrc x) : Runs P s1 i e := by
  rw [runs_iff P hq hl i e he]
  exact ⟨.src x, sig_of_readsSrc hr, Nat.ne_of_gt hlt⟩

/-- The state of a bound prop between a mutation and the next flush: it has changed since `v`, or it
    will change when it is evaluated, which must happen: it holds an object, and a binding that it
    reads was invalidated. -/
def Pending (P : Prog) (v : Nat) (j : Nat) (s : St) : Prop :=
  v < (s.cells false j).val.2 ∨
    (v ≤ (s.cells false j).val.2 ∧ (s.cells false j).val.1.isObj = true ∧
      ∃ x ∈ (P.prop j).passed.deps, (s.cells false j).seen x < (s.srcs x).2)

theorem pending_fresh {v j : Nat} {s : St} (hs : P.strict = false) (h : Pending P v j s) :
    v < (freshCell P s false j).val.2 := by
  rcases h with h | ⟨hle, hobj, x, hx, hlt⟩
  · exact Nat.lt_of_lt_of_le h ((settle_after P s).ver_le (.prop j))
  · have hst : cellStale P s false j = true := (cellStale_iff s false j).mpr ⟨x, hx, Nat.ne_of_gt hlt⟩
    have hle' : (s.cells false j).val.2 ≤ (freshCell P s false j).val.2 := (settle_after P s).ver_le (.prop j)
    have hne : (freshCell P s false j).val.2 ≠ (s.cells false j).val.2 := by
      simp only [freshCell, hst, ite_true, evalCell, Bool.false_or, hs]
      rw [jsSet_ver_iff]
      by_cases heq : (getter P s false j).1 = (s.cells false j).val.1
      · rw [heq]; exact not_equal_of_obj hobj
      · exact not_equal_of_ne heq
    omega

theorem pending_refresh {v j : Nat} {s : St} (hs : P.strict = false) (h : Pending P v j s) (i : Nat) :
    Pending P v j (refresh P s i) := by
  by_cases hij : j = i
  · subst hij
    refine .inl ?_
    have : (refresh P s j).cells false j = freshCell P s false j := by simp [refresh]
    rw [this]; exact pending_fresh hs h
  · have : (refresh P s i).cells false j = s.cells false j := by simp [refresh, hij]
    unfold Pending
    rw [this]; exact h

theorem pending_of {v j : Nat} {s t : St} (h : Pending P v j s) (hc : t.cells false j = s.cells false j)
    (ha : ∀ x, (s.srcs x).2 ≤ (t.srcs x).2) : Pending P v j t := by
  unfold Pending
  rw [hc]
  rcases h with h | ⟨h1, h2, x, hx, hlt⟩
  · exact .inl h
  · exact .inr ⟨h1, h2, x, hx, Nat.lt_of_lt_of_le hlt (ha x)⟩

/-- No operation loses the pending change of a bound prop. -/
theorem pending_step {v j : Nat} {s : St} (hs : P.strict = false) (hb : (P.prop j).passed.isBind = true)
    (h : Pending P v j s) (op : Op) (hf : op ≠ .flush) : Pending P v j (step P s op) := by
  have hsrc : ∀ (t : St) (i : Nat) (u : Val), ∀ x, (t.srcs x).2 ≤ ((setter P t i u).srcs x).2 :=
    fun t i u x => (setter_after P t i u).ver_le (.src x)
  cases op with
  | flush => exact absurd rfl hf
  | write x path w =>
    exact pending_of h (by rw [step, (writeSrc_last P s x path w).2.1])
      fun y => (writeSrc_after P s x path w).ver_le (.src y)
  | read i => exact pending_of (pending_refresh hs h i) rfl fun _ => Nat.le_refl _
  | assign i w =>
    simp only [step, assignProp]
    split
    · exact pending_of h (by rw [(setter_last P s i w).2.1]) (hsrc s i w)
    · rename_i hi
      have hij : j ≠ i := fun e => hi (e ▸ hb)
      exact pending_of (pending_refresh hs h i) (by simp [override, hij]) fun _ => Nat.le_refl _
  | mutate i path w =>
    simp only [step, mutateProp]
    split
    · exact pending_refresh hs h i
    · split
      · refine pending_of (pending_refresh hs h i) (by rw [(setter_last P _ i _).2.1]) ?_
        intro x
        rename_i a k _ _
        exact hsrc { refresh P s i with heap := putProp (refresh P s i).heap a k w } i _ x
      · rename_i hi
        have hij : j ≠ i := fun e => hi (e ▸ hb)
        exact pending_of (pending_refresh hs h i) (by simp [override, hij]) fun _ => Nat.le_refl _

theorem pending_steps {v j : Nat} (hs : P.strict = false) (hb : (P.prop j).passed.isBind = true) :
    ∀ (ops : List Op) (s : St), Op.flush ∉ ops → Pending P v j s → Pending P v j (steps P s ops)
  | [], _, _, h => h
  | op :: ops, s, hf, h => by
    simp only [List.mem_cons, not_or] at hf
    exact pending_steps hs hb ops _ hf.2 (pending_step hs hb h op (Ne.symm hf.1))

/-- **Bound mutation in any handler** (legacy.props.mutation). `bound_mutation` when the handler does
    anything before (`pre`) and after (`post`) the mutation, without a flush: every entry of the
    parent that reads the bound binding, and every entry of the child that reads the prop, runs in the
    flush at the end of the handler. -/
theorem bound_mutation_in_handler (st : St) (hq : Quiet P st) (hchild : P.child = .legacy false)
    (himm : P.parentImmutable = false) (pre post : List Op) (hpre : Op.flush ∉ pre)
    (hpost : Op.flush ∉ post) (j x : Nat) (key : Option String) (path : List String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (hobj : (passedVal P (steps P st pre) j).isObj = true)
    (hh : (holder (steps P st pre).heap (propVal P (refresh P (steps P st pre) j) j) path).isSome = true)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsSrc x ∨ e.readsProp j) :
    Runs P (steps P st (pre ++ .mutate j path w :: post)) i e := by
  obtain ⟨⟨a, k⟩, hh⟩ := Option.isSome_iff_exists.mp hh
  have hsplit : steps P st (pre ++ .mutate j path w :: post) =
      steps P (mutateProp P (steps P st pre) j path w) post := by rw [steps_append]; rfl
  have hl := steps_last P (pre ++ .mutate j path w :: post) st (by simp [hpre, hpost])
  have hle := steps_after P pre st
  rw [hsplit] at hl ⊢
  generalize steps P st pre = s at *
  obtain ⟨hlt, hc, _⟩ := bound_mutation_any (P := P) s j x key path w hp himm hobj a k hh
  have hpo := steps_after P post (mutateProp P s j path w)
  have hsrc : (st.srcs x).2 < ((steps P (mutateProp P s j path w) post).srcs x).2 := by
    have a := hle.ver_le (.src x)
    have b := hpo.ver_le (.src x)
    simp only [ver] at a b
    omega
  rcases hr with hr | hr
  · exact parent_reader_runs hq hl hsrc i e he hr
  · have hs : P.strict = false := by simp [Prog.strict, hchild]
    have hxd : x ∈ (P.prop j).passed.deps := by simp [hp, Passed.deps]
    rw [runs_iff P hq hl i e he]
    by_cases hd : P.direct j = true
    · exact ⟨.src x, sig_of_readsProp hr _ (by simp [propSigs, hd, hp, Passed.deps]), Nat.ne_of_gt hsrc⟩
    · refine ⟨.prop j, sig_of_readsProp hr _ (by simp [propSigs, hd]), Nat.ne_of_gt ?_⟩
      show _ < (freshCell P _ false j).val.2
      refine pending_fresh hs (pending_steps hs (by simp [hp, Passed.isBind]) post _ hpost (.inr ?_))
      have hcell : (mutateProp P s j path w).cells false j = freshCell P s false j := by
        rw [hc]; simp [refresh]
      rw [hcell]
      refine ⟨Nat.le_trans (hle.ver_le (.prop j)) ((settle_after P s).ver_le (.prop j)), ?_, x, hxd, ?_⟩
      · have := holder_obj hh
        simpa [propVal, hd, refresh] using this
      · rw [← fresh_seen s false j x hxd]; exact hlt

/-- **Mutation in a runes-mode child, in any handler** (legacy.props.bind-runes-child-mutation): with
    `bind:`, every entry of the parent that reads the bound binding runs in the flush at the end of a
    handler that contains the mutation. -/
theorem runes_child_mutation_in_handler (st : St) (hq : Quiet P st) (himm : P.parentImmutable = false)
    (pre post : List Op) (hpre : Op.flush ∉ pre) (hpost : Op.flush ∉ post)
    (j x : Nat) (key : Option String) (path : List String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (hobj : (passedVal P (steps P st pre) j).isObj = true)
    (hh : (holder (steps P st pre).heap (propVal P (refresh P (steps P st pre) j) j) path).isSome = true)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsSrc x) :
    Runs P (steps P st (pre ++ .mutate j path w :: post)) i e := by
  obtain ⟨⟨a, k⟩, hh⟩ := Option.isSome_iff_exists.mp hh
  have hl := steps_last P (pre ++ .mutate j path w :: post) st (by simp [hpre, hpost])
  refine parent_reader_runs hq hl ?_ i e he hr
  have hlt := (bound_mutation_any (P := P) (steps P st pre) j x key path w hp himm hobj a k hh).1
  have a := (steps_after P pre st).ver_le (.src x)
  have b := (steps_after P post (mutateProp P (steps P st pre) j path w)).ver_le (.src x)
  rw [steps_append]
  simp only [ver] at a b
  show _ < ((steps P (mutateProp P (steps P st pre) j path w) post).srcs x).2
  omega

/-- A mutation of a prop that is not bound invalidates no binding of the parent, whatever the state,
    the kind of child and the success of the member assignment (legacy.props.mutation-unbound,
    legacy.props.bind-runes-child-mutation). -/
theorem unbound_mutation_srcs (s : St) (j : Nat) (path : List String) (w : Val)
    (hb : (P.prop j).passed.isBind = false) : (mutateProp P s j path w).srcs = s.srcs := by
  simp only [mutateProp]
  split
  · rfl
  · simp only [hb, Bool.false_eq_true, ite_false]; rfl

/-- **Unbound mutation in any handler** (legacy.props.mutation-unbound). `unbound_mutation` when the
    handler does anything before and after the mutation, without a flush: every entry of the child that
    reads the prop runs in the flush at the end of the handler. The mutation itself invalidates no
    binding of the parent (`unbound_mutation_srcs`). -/
theorem unbound_mutation_in_handler (st : St) (hq : Quiet P st) (hchild : P.child = .legacy false)
    (pre post : List Op) (hpre : Op.flush ∉ pre) (hpost : Op.flush ∉ post)
    (j : Nat) (path : List String) (w : Val) (hb : (P.prop j).passed.isBind = false)
    (hh : (holder (steps P st pre).heap (propVal P (refresh P (steps P st pre) j) j) path).isSome = true)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsProp j) :
    Runs P (steps P st (pre ++ .mutate j path w :: post)) i e := by
  obtain ⟨⟨a, k⟩, hh⟩ := Option.isSome_iff_exists.mp hh
  have hl := steps_last P (pre ++ .mutate j path w :: post) st (by simp [hpre, hpost])
  have hd := direct_false_of_unbound hb
  rw [runs_iff P hq hl i e he]
  refine ⟨.prop j, sig_of_readsProp hr _ (by simp [propSigs, hd]), Nat.ne_of_gt ?_⟩
  rw [steps_append]
  have a1 := (steps_after P pre st).ver_le (.prop j)
  generalize steps P st pre = s at *
  have a2 := (settle_after P s).ver_le (.prop j)
  have a3 := (steps_after P post (mutateProp P s j path w)).ver_le (.prop j)
  have a4 := (settle_after P (steps P (mutateProp P s j path w) post)).ver_le (.prop j)
  have hrc : (refresh P s j).cells false j = freshCell P s false j := by simp [refresh]
  have hold : (freshCell P s false j).val.1.isObj = true := by
    have := holder_obj hh
    simpa [propVal, hd, refresh] using this
  have hbump : (freshCell P s false j).val.2 < ver (mutateProp P s j path w) (.prop j) := by
    have hu := mutate_unfold (P := P) s j path w a k hh
    simp only [hb, Bool.false_eq_true, ite_false] at hu
    have hs : P.strict = false := by simp [Prog.strict, hchild]
    have hv : ((mutateProp P s j path w).cells false j).val =
        jsSet O false (freshCell P s false j).val (freshCell P s false j).val.1 := by
      rw [hu, override_val, hs]; simp only [hrc]
    simp only [ver]
    have h1 := jsSet_le false (freshCell P s false j).val (freshCell P s false j).val.1
    have h2 := (jsSet_ver_iff false (freshCell P s false j).val (freshCell P s false j).val.1).mpr
      (not_equal_of_obj hold)
    rw [hv]; omega
  have a2' : ver s (.prop j) ≤ (freshCell P s false j).val.2 := a2
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_trans a1 a2') hbump) (Nat.le_trans a3 a4)

/-! ## Mutations in immutable components -/

theorem jsSet_same_obj {cur : Val × Nat} (h : cur.1.isObj = true) : jsSet O true cur cur.1 = cur := by
  have : strictEquals O cur.1 cur.1 = true :=
    (strictEquals_iff _ _).mpr ⟨rfl, fun hn => by rw [hn] at h; cases h⟩
  simp [jsSet, legacyEquals, this]

/-- The case that the theorems about mutations leave out, for a prop that is not bound: in an
    immutable child a mutation leaves the prop as it was, so no entry of either component runs
    (legacy.immutable.props; legacy.props.mutation-unbound does not mention the exception). -/
theorem immutable_child_mutation (st : St) (hq : Quiet P st) (hs : P.strict = true) (j : Nat)
    (path : List String) (w : Val) (hb : (P.prop j).passed.isBind = false)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) : ¬ Runs P (mutateProp P st j path w) i e := by
  have hr := quiet_refresh hq j
  have hd := direct_false_of_unbound hb
  have hcs : (mutateProp P st j path w).cells = st.cells := by
    cases hh : holder st.heap (propVal P st j) path with
    | none => simp [mutateProp, hr, hh]
    | some ak =>
      have hu := mutate_unfold (P := P) st j path w ak.1 ak.2 (by rw [hr]; exact hh)
      simp only [hb, hr, Bool.false_eq_true, ite_false] at hu
      have hobj : (st.cells false j).val.1.isObj = true := by
        have := holder_obj hh; simpa [propVal, hd] using this
      rw [hu]
      funext r i
      simp only [override, hs]
      split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [jsSet_same_obj hobj]
      · rfl
  have hsrc := unbound_mutation_srcs (P := P) st j path w hb
  rw [runs_iff P hq (mutateProp_last P st j path w).1 i e he]
  rintro ⟨s, _, hv⟩
  refine hv ?_
  have hset : ∀ r k, freshCell P (mutateProp P st j path w) r k = st.cells r k := by
    intro r k
    have : cellStale P (mutateProp P st j path w) r k = cellStale P st r k := by
      simp only [cellStale, hcs, hsrc]
    simp [freshCell, this, hq.cells r k, hcs]
  cases s with
  | src x => simp only [srcs_ver_flush, hsrc]; rfl
  | prop k => exact congrArg (·.val.2) (hset false k)
  | raw k => exact congrArg (·.val.2) (hset true k)

/-- The same for a bound prop: a mutation in the child invalidates no binding of an immutable parent
    (legacy.immutable.equality; legacy.props.mutation and legacy.props.bind-runes-child-mutation do
    not mention the exception). -/
theorem immutable_parent_mutation (s : St) (himm : P.parentImmutable = true) (j x : Nat)
    (key : Option String) (path : List String) (w : Val) (hp : (P.prop j).passed = .bind x key)
    (hobj : (s.srcs x).1.isObj = true) : (mutateProp P s j path w).srcs = s.srcs := by
  have hsame : (fun y => if y = x then jsSet O true (s.srcs x) (s.srcs x).1 else s.srcs y) = s.srcs := by
    funext y
    split
    · rename_i h; rw [h, jsSet_same_obj hobj]
    · rfl
  obtain ⟨b, hb⟩ := (isObj_iff _).mp hobj
  cases hh : holder s.heap (propVal P (refresh P s j) j) path with
  | none =>
    have : holder (refresh P s j).heap (propVal P (refresh P s j) j) path = none := hh
    simp only [mutateProp, this]; rfl
  | some ak =>
    rw [mutate_unfold (P := P) s j path w ak.1 ak.2 hh]
    simp only [hp, Passed.isBind, ite_true, setter]
    cases key with
    | none =>
      have hg : (getter P { refresh P s j with heap := putProp s.heap ak.1 ak.2 w } false j).1 =
          (s.srcs x).1 := by
        simp [getter, propGet_fst, passedVal, hp, Passed.val, getPath, refresh, hb]
      simp only [Option.toList, writeSrc, himm, hg]
      exact hsame
    | some l =>
      have hx : ((refresh P s j).srcs x).1 = .obj b := hb
      simp only [Option.toList, writeSrc, himm, hx, holder]
      rw [← hb]; exact hsame

/-! ## Values passed at the initialization -/

variable (P)

theorem creates_fallback (j : Nat) : ∀ (L : List Nat) (st : St),
    fallbackValue st j = .undef → fallbackValue (L.foldl (create P) st) j = .undef
  | [], _, hu => hu
  | i :: L, st, hu => by
    refine creates_fallback j L (create P st i) ?_
    unfold create
    split
    · exact hu
    · split
      · exact hu
      · show (freshCell P st false j).fb = _
        rw [fresh_fb, hu]; simp

/-- **A value passed at the initialization** (legacy.props.default-not-restored, "at initialization or
    later; with `bind:`, this includes the default value written back"). If the props object has a
    value other than undefined for prop `j` when the prop has been initialized, the prop never has its
    default value again: whatever the components do, when the passed value is undefined and the
    expression has been invalidated, the prop is undefined at the next read and after the next flush. -/
theorem default_not_restored_init (j : Nat) (hj : j < P.props.length)
    (hg : passedVal P (initState P (j + 1)) j ≠ .undef) (ops : List Op) :
    fallbackValue (exec P ops) j = .undef ∧
    (passedVal P (exec P ops) j = .undef →
      cellStale P (exec P ops) false j = true ∨ P.direct j = true →
      propVal P (refresh P (exec P ops) j) j = .undef ∧ propVal P (flush P (exec P ops)) j = .undef) := by
  have h1 : fallbackValue (initState P (j + 1)) j = .undef := by
    rw [initState_succ] at hg ⊢
    have hd : ∀ (s t : St), s.srcs = t.srcs → s.heap = t.heap → passedVal P s j = passedVal P t j := by
      intro s t h h'; simp only [passedVal, h, h']
    simp only [fallbackValue, initProp, ite_true, propGet_snd]
    rw [ite_eq_right]
    intro h
    exact hg ((hd _ _ rfl rfl).trans h)
  have h2 : ∀ m, fallbackValue (initState P (j + 1 + m)) j = .undef := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih =>
      show fallbackValue (initState P ((j + 1 + m) + 1)) j = _
      rw [initState_succ]
      have hne : j ≠ j + 1 + m := by omega
      simp only [fallbackValue, initProp, hne, ite_false, (setters_last P _ _ _).2.1]
      exact ih
  have h3 : fallbackValue (initState P P.props.length) j = .undef := by
    have := h2 (P.props.length - (j + 1))
    rwa [show j + 1 + (P.props.length - (j + 1)) = P.props.length by omega] at this
  have h4 : fallbackValue (mount P) j = .undef := by
    unfold mount
    have h := step_fallback P (((List.range P.after.length).map (P.before.length + ·)).foldl (create P)
      (initState P P.props.length)) .flush j
    rw [creates_fallback P j _ _ h3] at h
    simpa [step] using h
  have hf : fallbackValue (exec P ops) j = .undef := by
    by_cases he : EverGives P (mount P) ops j
    · exact (steps_fallback P j ops (mount P)).1 he
    · exact ((steps_fallback P j ops (mount P)).2 he).trans h4
  refine ⟨hf, fun hu hs => ?_⟩
  generalize exec P ops = s at hu hs hf
  have hfr : (freshCell P s false j).fb = .undef := by rw [fresh_fb, hf]; simp
  have key : (if P.direct j then (propGet O (freshCell P s false j).fb (passedVal P s j)).1
      else (freshCell P s false j).val.1) = .undef := by
    split
    · rw [propGet_fst, hu, hfr]; rfl
    · rename_i hd
      have hst := hs.resolve_right hd
      simp only [freshCell, hst, ite_true, evalCell, jsSet_val, getter, Bool.false_eq_true, ite_false,
        propGet_fst, hu]
      exact hf
  constructor
  · rw [← key]
    simp only [propVal, refresh, and_self, ite_true, getter, Bool.false_eq_true, ite_false]
    rfl
  · rw [propVal_flush, ← key]; rfl

/-- **The default value written back counts as passed** (legacy.props.default-not-restored): a bound
    prop that got its default value at the initialization becomes undefined, not the default again,
    when the bound expression becomes undefined. -/
theorem bound_default_not_restored (j x : Nat) (hj : j < P.props.length) (key : Option String) (d : Val)
    (hp : (P.prop j).passed = .bind x key)
    (hok : key = none ∨ ((initState P j).srcs x).1.isObj = true)
    (hu : passedVal P (initState P j) j = .undef) (hi : initializer P j = some d) (hd : d ≠ .undef)
    (ops : List Op) (hu' : passedVal P (exec P ops) j = .undef)
    (hs : cellStale P (exec P ops) false j = true ∨ P.direct j = true) :
    propVal P (flush P (exec P ops)) j = .undef := by
  have h := ((initProp_bound P (initState P j) j x key hp hok).1 d hu hi).1
  rw [← initState_succ] at h
  exact ((default_not_restored_init P j hj (by rw [h]; exact hd) ops).2 hu' hs).2

end

/-! ## The hypotheses are satisfiable -/

/-- A parent that reads `x0.n` and a child that reads `p.n`, both in a reactive statement; the child
    has an `afterUpdate` callback that reads nothing. `x0` holds object 0 or is undefined. -/
def handlerProg (bound : Bool) (fallback : Option Val) (x0 : Val) : Prog where
  parentImmutable := false
  child := .legacy false
  boundDerived := true
  nsrc := 1
  env _ := x0
  heap a k := if k = "n" then .num a else .undef
  props := [⟨if bound then .bind 0 none else .expr ⟨[0], fun s _ => s 0, fun _ _ _ h => h 0 (by simp)⟩, fallback⟩]
  before := [⟨false, .reactive, [(0, ["n"])]⟩]
  after := [⟨true, .reactive, [(0, ["n"])]⟩, ⟨true, .user, []⟩]

/-- `bound_mutation_in_handler`: the parent assigns another object, the child mutates it and reads
    the prop, and the parent reads the new value. -/
example : Runs (handlerProg true none (.obj 0)) (steps (handlerProg true none (.obj 0)) (mount (handlerProg true none (.obj 0)))
    ([.write 0 [] (.obj 1)] ++ .mutate 0 ["n"] (.num 9) :: [.read 0])) 0 ⟨false, .reactive, [(0, ["n"])]⟩ :=
  bound_mutation_in_handler (mount _) (exec_quiet _ []).1 rfl rfl _ _ (by decide) (by decide) 0 0 none ["n"]
    (.num 9) rfl (by decide) (by decide) 0 _ rfl (.inl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩)

/-- `unbound_mutation_in_handler`: the same without `bind:`, for the reader in the child. -/
example : Runs (handlerProg false none (.obj 0)) (steps (handlerProg false none (.obj 0)) (mount (handlerProg false none (.obj 0)))
    ([.write 0 [] (.obj 1)] ++ .mutate 0 ["n"] (.num 9) :: [.read 0])) 1 ⟨true, .reactive, [(0, ["n"])]⟩ :=
  unbound_mutation_in_handler (mount _) (exec_quiet _ []).1 rfl _ _ (by decide) (by decide) 0 ["n"]
    (.num 9) rfl (by decide) 1 _ rfl ⟨rfl, _, List.mem_singleton.mpr rfl, rfl⟩

/-- `callbacks_run`: the callback of the child reads nothing, and runs after a mutation by the
    parent. -/
example : Runs (handlerProg false none (.obj 0)) (writes (handlerProg false none (.obj 0)) (mount (handlerProg false none (.obj 0))) [(0, ["n"], .num 5)]) 2 ⟨true, .user, []⟩ :=
  callbacks_run (mount _) (exec_quiet _ []).1 _ 0 (by decide) ⟨0, by decide, by decide⟩ (.inl rfl) 2 _ rfl rfl
    (.inr rfl)

/-- `own_write_callbacks`: the same callback runs after an assignment by the child. -/
example : Runs (handlerProg false none (.obj 0))
    (assignProp (handlerProg false none (.obj 0)) (mount (handlerProg false none (.obj 0))) 0 (.obj 1)) 2 ⟨true, .user, []⟩ :=
  own_write_callbacks (mount _) (exec_quiet _ []).1 0 (by decide) _ rfl (by decide) (by decide) 2 _ rfl rfl
    (.inr rfl)

/-- `bound_default_not_restored`: the parent sets the binding, which has the default value 7, to
    undefined. -/
example : propVal (handlerProg true (some (.num 7)) .undef)
    (flush (handlerProg true (some (.num 7)) .undef)
      (exec (handlerProg true (some (.num 7)) .undef) [.write 0 [] .undef])) 0 = .undef :=
  bound_default_not_restored (handlerProg true (some (.num 7)) .undef) 0 0 (by decide) none (.num 7) rfl
    (.inl rfl) (by decide) rfl (by decide) _ (by decide) (.inl (by decide))

end SvelteLegacy.Pkg91AnnexBLegacy07
