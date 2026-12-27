/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): updates of legacy props by the parent and by
  the child (sec-legacy-prop-updates, sec-legacy-immutable), stated on the machine of
  `Pkg91AnnexBLegacy07`. The theorems start from a state in which nothing is dirty (`Quiet`), which
  every flush leaves (`flush_quiet`), so in particular `mount` and every execution that ends with a
  flush (`exec_quiet`).
-/
import SvelteLegacy.Pkg91AnnexBLegacy07Run

namespace SvelteLegacy.Pkg91AnnexBLegacy07

open SvelteCore SvelteLegacy.LegacyFull

section
variable (P : Prog)

/-- After `mount`, and after each execution whose last operation is a flush, nothing is dirty. -/
theorem exec_quiet (ops : List Op) : Quiet P (mount P) ∧ Quiet P (exec P (ops ++ [.flush])) := by
  refine ⟨flush_quiet P _, ?_⟩
  unfold exec
  rw [steps_append]
  exact flush_quiet P _

/-- The entry reads prop `j`: it is an entry of the child with a member expression rooted at it. -/
def Entry.readsProp (e : Entry) (j : Nat) : Prop := e.child = true ∧ ∃ r ∈ e.reads, r.1 = j

/-- The entry reads the binding `x` of the parent, in the parent. -/
def Entry.readsSrc (e : Entry) (x : Nat) : Prop := e.child = false ∧ ∃ r ∈ e.reads, r.1 = x

/-- The expression that the parent passes for prop `j` must be evaluated again in `st1`: a binding
    that it references has been invalidated since `st`. -/
def Reevaluated (st st1 : St) (j : Nat) : Prop :=
  ∃ x ∈ (P.prop j).passed.deps, (st1.srcs x).2 ≠ (st.srcs x).2

/-- The value of the getter of the prop for what the parent passes now (step 4 of CreateLegacyProp):
    the passed value, or `fallbackValue` if it is undefined. -/
def received (st : St) (j : Nat) : Val := (getter P st false j).1

variable {P}

theorem received_eq (st : St) (j : Nat) :
    received P st j = if passedVal P st j = .undef then (st.cells false j).fb else passedVal P st j := by
  simp [received, getter, propGet_fst]

theorem sig_of_readsProp {e : Entry} {j : Nat} (h : e.readsProp j) : ∀ s ∈ propSigs P j, s ∈ sigs P e := by
  obtain ⟨hc, r, hr, rfl⟩ := h
  intro s hs
  unfold sigs
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, by simpa [hc] using hs⟩)

theorem sig_of_readsSrc {e : Entry} {x : Nat} (h : e.readsSrc x) : .src x ∈ sigs P e := by
  obtain ⟨hc, r, hr, rfl⟩ := h
  unfold sigs
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, by simp [hc]⟩)

/-- The signals of an entry of the parent are bindings of the parent. -/
theorem parent_sigs {e : Entry} (h : e.child = false) : ∀ s ∈ sigs P e, ∃ x, s = .src x := by
  intro s hs
  unfold sigs at hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hs
    rw [h] at hr
    exact ⟨r.1, by simpa using hr⟩
  · split at hs
    · simp only [updateSigs, h, Bool.not_false, ite_true, List.mem_map] at hs
      obtain ⟨x, _, hx⟩ := hs
      exact ⟨x, hx.symm⟩
    · cases hs

/-- The cell of prop `j` at a flush, when the child has not touched it since the last flush. -/
theorem fresh_cell {st st1 : St} (hq : Quiet P st) (hc : st1.cells = st.cells) (r : Bool) (j : Nat) :
    ((∃ x ∈ cellDeps P r j, (st1.srcs x).2 ≠ (st.srcs x).2) ∧
      (freshCell P st1 r j).val =
        jsSet O (r || P.strict) (st.cells r j).val (getter P st1 r j).1) ∨
    (¬ (∃ x ∈ cellDeps P r j, (st1.srcs x).2 ≠ (st.srcs x).2) ∧
      (freshCell P st1 r j).val = (st.cells r j).val) := by
  have hseen := (cellStale_false_iff st r j).mp (hq.cells r j)
  have hiff : cellStale P st1 r j = true ↔ ∃ x ∈ cellDeps P r j, (st1.srcs x).2 ≠ (st.srcs x).2 := by
    rw [cellStale_iff]
    constructor
    · rintro ⟨x, hx, h⟩; refine ⟨x, hx, ?_⟩; rw [hc, ← hseen x hx] at h; exact h
    · rintro ⟨x, hx, h⟩; refine ⟨x, hx, ?_⟩; rw [hc, ← hseen x hx]; exact h
  by_cases h : cellStale P st1 r j = true
  · refine .inl ⟨hiff.mp h, ?_⟩
    simp [freshCell, h, evalCell, hc]
  · refine .inr ⟨fun g => h (hiff.mpr g), ?_⟩
    simp [freshCell, h, hc]

theorem fresh_val {st st1 : St} (hq : Quiet P st) (hc : st1.cells = st.cells) (j : Nat) :
    (Reevaluated P st st1 j ∧
      (freshCell P st1 false j).val =
        jsSet O P.strict (st.cells false j).val (received P st1 j)) ∨
    (¬ Reevaluated P st st1 j ∧ (freshCell P st1 false j).val = (st.cells false j).val) := by
  simpa [received, Reevaluated] using fresh_cell hq hc false j

/-- **When a prop is considered changed** (legacy.props.equality, legacy.props.object-change,
    legacy.immutable.props): the derived of a prop changes exactly when the passed expression was
    evaluated again and gave a value that is not Equal to the current one. -/
theorem prop_ver_iff {st st1 : St} (hq : Quiet P st) (hc : st1.cells = st.cells) (j : Nat) :
    ver (settle P st1) (.prop j) ≠ ver st (.prop j) ↔
      Reevaluated P st st1 j ∧
        legacyEquals O P.strict (received P st1 j) (st.cells false j).val.1 = false := by
  show (freshCell P st1 false j).val.2 ≠ (st.cells false j).val.2 ↔ _
  rcases fresh_val hq hc j with ⟨h, hv⟩ | ⟨h, hv⟩
  · rw [hv, jsSet_ver_iff]; simp [h]
  · rw [hv]; simp [h]

/-- A raw value of an immutable child changes exactly when the parent invalidated a binding of some
    passed expression and the passed value is not StrictEquals to the previous one. -/
theorem raw_ver_iff {st st1 : St} (hq : Quiet P st) (hc : st1.cells = st.cells) (j : Nat) :
    ver (settle P st1) (.raw j) ≠ ver st (.raw j) ↔
      (∃ x ∈ cellDeps P true j, (st1.srcs x).2 ≠ (st.srcs x).2) ∧
        strictEquals O (passedVal P st1 j) (st.cells true j).val.1 = false := by
  show (freshCell P st1 true j).val.2 ≠ (st.cells true j).val.2 ↔ _
  rcases fresh_cell hq hc true j with ⟨h, hv⟩ | ⟨h, hv⟩
  · rw [hv, Bool.true_or, jsSet_ver_iff]
    exact ⟨fun g => ⟨h, g⟩, fun g => g.2⟩
  · rw [hv]; exact ⟨fun g => absurd rfl g, fun g => absurd g.1 h⟩

theorem direct_false_of_unbound {j : Nat} (h : (P.prop j).passed.isBind = false) : P.direct j = false := by
  simp [Prog.direct, h]

/-- In a legacy child, if bound props are read through the derived of step 6 of CreateLegacyProp,
    every prop is. -/
theorem direct_false_of_step6 (hb : P.boundDerived = true) (hr : P.child ≠ .runes) (j : Nat) :
    P.direct j = false := by
  simp [Prog.direct, hb, hr]

theorem srcs_ver_flush (st : St) (x : Nat) : ver (settle P st) (.src x) = (st.srcs x).2 := rfl

/-! ## The parent writes -/

/-- A write of the parent (LegacyAssign, LegacyMutate) that changes what the parent passes for prop
    `j` invalidates a binding of the passed expression: always for `x = w`; for `x.k... = w`, if the
    expression references `x` and the parent is not immutable (legacy.immutable.equality). -/
theorem write_reevaluates (st : St) (x : Nat) (path : List String) (w : Val) (j : Nat)
    (hch : passedVal P (writeSrc P st x path w) j ≠ passedVal P st j)
    (hd : path = [] ∨ (P.parentImmutable = false ∧ x ∈ (P.prop j).passed.deps)) :
    Reevaluated P st (writeSrc P st x path w) j := by
  have hdep : ∀ s : Nat → Val, (∀ y ∈ (P.prop j).passed.deps, s y = (st.srcs y).1) →
      (P.prop j).passed.val s st.heap = passedVal P st j := by
    intro s hs
    unfold passedVal
    cases hp : (P.prop j).passed with
    | absent => rfl
    | expr e => rw [hp] at hs; exact e.ok _ _ _ hs
    | bind y key => rw [hp] at hs; simp [Passed.val, hs y (by simp [Passed.deps])]
  cases path with
  | nil =>
    refine Classical.byContradiction fun hn => hch ?_
    apply hdep
    intro y hy
    have : ((writeSrc P st x [] w).srcs y).2 = (st.srcs y).2 :=
      Decidable.byContradiction fun h => hn ⟨y, hy, h⟩
    rcases (writeSrc_after P st x [] w).srcs y with h | h
    · exact congrArg Prod.fst h
    · omega
  | cons k ks =>
    rcases hd with hd | ⟨himm, hx⟩
    · cases hd
    · refine ⟨x, hx, ?_⟩
      simp only [writeSrc] at hch ⊢
      split at hch
      · exact absurd rfl hch
      · rename_i a l hh
        have hobj : (st.srcs x).1.isObj = true := by
          cases hv : (st.srcs x).1 <;> rw [hv] at hh <;> simp [holder, Val.isObj] at hh ⊢
        simp only [ite_true]
        rw [jsSet_ver_iff, himm]
        exact not_equal_of_obj hobj

/-- After a write of the parent, the prop has the received value, if the passed expression was
    evaluated again. -/
theorem propVal_reevaluated {st st1 : St} (hq : Quiet P st) (hc : st1.cells = st.cells) (j : Nat)
    (h : Reevaluated P st st1 j) : propVal P (flush P st1) j = received P st1 j := by
  rw [propVal_flush]
  unfold propVal
  split
  · rename_i hd
    -- a direct read evaluates the getter
    have hb : (settle P st1).cells false j = freshCell P st1 false j := rfl
    show (propGet O ((settle P st1).cells false j).fb (passedVal P st1 j)).1 =
      (propGet O (st1.cells false j).fb (passedVal P st1 j)).1
    rw [propGet_fst, propGet_fst, hb]
    by_cases hu : passedVal P st1 j = .undef
    · simp only [hu, ite_true]
      unfold freshCell
      split
      · simp [evalCell, getter, propGet_snd, hu]
      · rfl
    · simp [hu]
  · show (freshCell P st1 false j).val.1 = _
    rcases fresh_val hq hc j with ⟨_, hv⟩ | ⟨h', _⟩
    · rw [hv, jsSet_val]
    · exact absurd h h'

/-- An entry of the child that reads prop `j` runs when the prop changes. -/
theorem reader_runs {st st1 : St} (hq : Quiet P st) (hl : st1.last = st.last)
    (hc : st1.cells = st.cells) (j : Nat) (hre : Reevaluated P st st1 j)
    (hne : legacyEquals O P.strict (received P st1 j) (st.cells false j).val.1 = false)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsProp j) : Runs P st1 i e := by
  rw [runs_iff P hq hl i e he]
  have hs := sig_of_readsProp (P := P) hr
  unfold propSigs at hs
  by_cases hd : P.direct j = true
  · obtain ⟨x, hx, hv⟩ := hre
    exact ⟨.src x, hs _ (by simp [hd, hx]), hv⟩
  · exact ⟨.prop j, hs _ (by simp [hd]), (prop_ver_iff hq hc j).mpr ⟨hre, hne⟩⟩

/-- **Updates** (legacy.props.update). Let nothing be dirty, and let the parent assign a binding, or
    a member of the object of a binding that the passed expression references, so that the value
    that it passes for prop `j` changes. After the flush the prop has the new value (the passed
    value; if that is undefined, `fallbackValue`, legacy.props.default-not-restored). If that is not
    the value that the prop had, every reactive statement, lifecycle callback and template
    expression of the child that reads the prop has run in the flush with the current values. -/
theorem prop_update (st : St) (hq : Quiet P st) (x : Nat) (path : List String) (w : Val) (j : Nat)
    (hch : passedVal P (writeSrc P st x path w) j ≠ passedVal P st j)
    (hd : path = [] ∨ (P.parentImmutable = false ∧ x ∈ (P.prop j).passed.deps)) :
    let st1 := writeSrc P st x path w
    (passedVal P st1 j ≠ .undef → propVal P (flush P st1) j = passedVal P st1 j) ∧
    (passedVal P st1 j = .undef → propVal P (flush P st1) j = (st.cells false j).fb) ∧
    ∀ i e, P.entries[i]? = some e → e.readsProp j →
      propVal P (flush P st1) j ≠ (st.cells false j).val.1 → Runs P st1 i e := by
  have hre := write_reevaluates st x path w j hch hd
  obtain ⟨hl, hc, _⟩ := writeSrc_last P st x path w
  have hv := propVal_reevaluated hq hc j hre
  simp only
  refine ⟨fun h => ?_, fun h => ?_, fun i e he hr hne => ?_⟩
  · rw [hv, received_eq]; simp [h]
  · rw [hv, received_eq, hc]; simp [h]
  · exact reader_runs hq hl hc j hre (not_equal_of_ne (by rw [← hv]; exact hne)) i e he hr

/-- **Updates by any handler** (legacy.props.update). Whatever a handler of the parent or of the
    child does (any operations without a flush), if the value of a prop after the next flush is not
    the one after the last flush, every entry of the child that reads the prop runs in that flush with
    the new value. (For a prop read through its derived, `direct_false_of_step6`.) -/
theorem prop_update_ops (st : St) (hq : Quiet P st) (ops : List Op) (hf : Op.flush ∉ ops) (j : Nat)
    (hd : P.direct j = false)
    (hne : propVal P (flush P (steps P st ops)) j ≠ propVal P st j)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsProp j) :
    Runs P (steps P st ops) i e := by
  rw [runs_iff P hq (steps_last P ops st hf) i e he]
  refine ⟨.prop j, sig_of_readsProp hr _ (by simp [propSigs, hd]), ?_⟩
  rw [propVal_flush] at hne
  simp only [propVal, hd, Bool.false_eq_true, ite_false] at hne
  rcases ((steps_after P ops st).trans (settle_after P _)).cells false j with h | h
  · exact absurd (congrArg Prod.fst h) hne
  · exact Nat.ne_of_gt h

/-- **When an entry of the child runs** (legacy.props.equality, legacy.props.object-change,
    legacy.immutable.props). After a write of the parent, a template expression or reactive statement
    of the child runs exactly when, for one of the props that it reads, the passed expression was
    evaluated again and its value is not Equal (SafeEquals, or StrictEquals in an immutable child) to
    the value of the prop. -/
theorem child_runs_iff (st : St) (hq : Quiet P st) (x : Nat) (path : List String) (w : Val)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hc : e.child = true)
    (hk : e.kind = .reactive ∨ e.kind = .template) (hd : ∀ r ∈ e.reads, P.direct r.1 = false) :
    let st1 := writeSrc P st x path w
    Runs P st1 i e ↔ ∃ r ∈ e.reads, Reevaluated P st st1 r.1 ∧
      legacyEquals O P.strict (received P st1 r.1) (propVal P st r.1) = false := by
  obtain ⟨hl, hcs, _⟩ := writeSrc_last P st x path w
  simp only
  rw [runs_iff P hq hl i e he]
  have hs : sigs P e = e.reads.map fun r => .prop r.1 := by
    unfold sigs
    have h1 : (e.reads.flatMap fun r => if e.child then propSigs P r.1 else [Sig.src r.1]) =
        e.reads.map fun r => .prop r.1 := by
      clear he
      generalize e.reads = L at hd ⊢
      induction L with
      | nil => rfl
      | cons a t ih =>
        rw [List.flatMap_cons, ih (fun r hr => hd r (by simp [hr]))]
        simp [hc, propSigs, hd a (by simp)]
    rw [h1]
    rcases hk with h | h <;> simp [h]
  rw [hs]
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    refine ⟨r, hr, ?_⟩
    have := (prop_ver_iff hq hcs r.1).mp hv
    simpa [propVal, hd r hr] using this
  · rintro ⟨r, hr, hv⟩
    refine ⟨.prop r.1, List.mem_map.mpr ⟨r, hr, rfl⟩, (prop_ver_iff hq hcs r.1).mpr ?_⟩
    simpa [propVal, hd r hr] using hv

/-- **Equality** (legacy.props.equality). If, after a write of the parent, every prop that a template
    expression or reactive statement of the child reads receives the same primitive value as it has
    (for NaN, in a component that is not immutable: StrictEquals does not consider NaN equal to
    itself, sec-strictequals), the entry does not run. The write may have invalidated the passed
    expression. -/
theorem equal_not_evaluated (st : St) (hq : Quiet P st) (x : Nat) (path : List String) (w : Val)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hc : e.child = true)
    (hk : e.kind = .reactive ∨ e.kind = .template) (hd : ∀ r ∈ e.reads, P.direct r.1 = false)
    (hsame : ∀ r ∈ e.reads,
      received P (writeSrc P st x path w) r.1 = propVal P st r.1 ∧
      (propVal P st r.1).isObj = false ∧ (propVal P st r.1 = .nan → P.strict = false)) :
    ¬ Runs P (writeSrc P st x path w) i e := by
  refine fun hrun => absurd ((child_runs_iff st hq x path w i e he hc hk hd).mp hrun) ?_
  rintro ⟨r, hr, _, hne⟩
  obtain ⟨h1, h2, h3⟩ := hsame r hr
  rw [h1] at hne
  cases hst : P.strict
  · rw [hst] at hne
    have := (safeEquals_iff (propVal P st r.1) (propVal P st r.1)).mpr ⟨rfl, h2⟩
    simp only [legacyEquals, Bool.false_eq_true, ite_false] at hne
    rw [this] at hne; cases hne
  · rw [hst] at hne
    have := (strictEquals_iff (propVal P st r.1) (propVal P st r.1)).mpr
      ⟨rfl, fun hn => by have := h3 hn; rw [hst] at this; cases this⟩
    simp only [legacyEquals, ite_true] at hne
    rw [this] at hne; cases hne

/-- **Objects** (legacy.props.object-change). In a child that is not immutable, if a write of the
    parent makes the passed expression be evaluated again and it yields an object, even the same
    one, every entry of the child that reads the prop runs. -/
theorem object_change (st : St) (hq : Quiet P st) (x : Nat) (path : List String) (w : Val) (j : Nat)
    (hs : P.strict = false) (hre : Reevaluated P st (writeSrc P st x path w) j)
    (hobj : (passedVal P (writeSrc P st x path w) j).isObj = true)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsProp j) :
    Runs P (writeSrc P st x path w) i e := by
  obtain ⟨hl, hc, _⟩ := writeSrc_last P st x path w
  refine reader_runs hq hl hc j hre ?_ i e he hr
  rw [hs]
  apply not_equal_of_obj
  rw [received_eq]
  split
  · rename_i h; rw [h] at hobj; cases hobj
  · exact hobj

/-- A mutation `x.k... = w` that succeeds invalidates the binding `x` of a parent that is not
    immutable (legacy.state.mutation). -/
theorem mutation_invalidates (st : St) (x : Nat) (k : String) (ks : List String) (w : Val)
    (himm : P.parentImmutable = false) (hm : (holder st.heap (st.srcs x).1 (k :: ks)).isSome = true) :
    ((writeSrc P st x (k :: ks) w).srcs x).2 ≠ (st.srcs x).2 := by
  obtain ⟨⟨a, l⟩, hh⟩ := Option.isSome_iff_exists.mp hm
  have hobj : (st.srcs x).1.isObj = true := by
    cases hv : (st.srcs x).1 <;> rw [hv] at hh <;> simp [holder, Val.isObj] at hh ⊢
  simp only [writeSrc, hh, ite_true]
  rw [jsSet_ver_iff, himm]
  exact not_equal_of_obj hobj

/-- **Mutation by the parent** (legacy.props.object-change, "for example after the parent mutated
    it"). In components that are not immutable, a mutation through a binding that the passed
    expression references runs every entry of the child that reads the prop, if the expression yields
    an object. -/
theorem parent_mutation (st : St) (hq : Quiet P st) (x : Nat) (k : String) (ks : List String)
    (w : Val) (j : Nat) (hs : P.strict = false) (himm : P.parentImmutable = false)
    (hx : x ∈ (P.prop j).passed.deps) (hm : (holder st.heap (st.srcs x).1 (k :: ks)).isSome = true)
    (hobj : (passedVal P (writeSrc P st x (k :: ks) w) j).isObj = true)
    (i : Nat) (e : Entry) (he : P.entries[i]? = some e) (hr : e.readsProp j) :
    Runs P (writeSrc P st x (k :: ks) w) i e :=
  object_change st hq x (k :: ks) w j hs ⟨x, hx, mutation_invalidates st x k ks w himm hm⟩ hobj i e he hr

/-! ## Immutable children -/

/-- **Props of an immutable component** (legacy.immutable.props). In an immutable child, after a write
    of the parent, a template expression or reactive statement runs exactly when, for one of the props
    that it reads, the passed expression was evaluated again and gave a value that is not
    StrictEquals to the one that the prop has. -/
theorem immutable_runs_iff (st : St) (hq : Quiet P st) (hi : P.child = .legacy true)
    (x : Nat) (path : List String) (w : Val) (i : Nat) (e : Entry) (he : P.entries[i]? = some e)
    (hc : e.child = true) (hk : e.kind = .reactive ∨ e.kind = .template)
    (hd : ∀ r ∈ e.reads, P.direct r.1 = false) :
    let st1 := writeSrc P st x path w
    Runs P st1 i e ↔ ∃ r ∈ e.reads, Reevaluated P st st1 r.1 ∧
      strictEquals O (received P st1 r.1) (propVal P st r.1) = false := by
  have hs : P.strict = true := by simp [Prog.strict, hi]
  have := child_runs_iff st hq x path w i e he hc hk hd
  simpa [hs, legacyEquals] using this

/-- **Mutations do not change the props of an immutable component** (legacy.immutable.props). When the
    parent writes, and every prop of an immutable child still receives a value StrictEquals to the
    previous one, as after a mutation of a passed object, no entry of the child runs, whatever the
    write invalidated, lifecycle callbacks included. -/
theorem immutable_mutation (st : St) (hq : Quiet P st) (hi : P.child = .legacy true)
    (x : Nat) (path : List String) (w : Val) (i : Nat) (e : Entry) (he : P.entries[i]? = some e)
    (hc : e.child = true) (hd : ∀ r ∈ e.reads, P.direct r.1 = false)
    (hprop : ∀ r ∈ e.reads,
      strictEquals O (received P (writeSrc P st x path w) r.1) (propVal P st r.1) = true)
    (hraw : ∀ j, j < P.props.length →
      strictEquals O (passedVal P (writeSrc P st x path w) j) (st.cells true j).val.1 = true)
    (hown : ∀ j, j < P.props.length → (P.prop j).passed.isBind = false →
      strictEquals O (received P (writeSrc P st x path w) j) (st.cells false j).val.1 = true) :
    ¬ Runs P (writeSrc P st x path w) i e := by
  obtain ⟨hl, hcs, _⟩ := writeSrc_last P st x path w
  have hstrict : P.strict = true := by simp [Prog.strict, hi]
  rw [runs_iff P hq hl i e he]
  rintro ⟨s, hs, hv⟩
  unfold sigs at hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨r, hr, hsr⟩ := List.mem_flatMap.mp hs
    simp only [hc, ite_true, propSigs, hd r hr, Bool.false_eq_true, ite_false, List.mem_singleton] at hsr
    subst hsr
    have hne := ((prop_ver_iff hq hcs r.1).mp hv).2
    have hsame := hprop r hr
    simp only [propVal, hd r hr, Bool.false_eq_true, ite_false] at hsame
    simp only [hstrict, legacyEquals, ite_true] at hne
    rw [hsame] at hne; cases hne
  · split at hs
    · simp only [updateSigs, ownSigs, hc, hi, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_append,
        List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hs
      rcases hs with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hb⟩, rfl⟩
      · have hne := ((raw_ver_iff hq hcs j).mp hv).2
        rw [hraw j hj] at hne; cases hne
      · have hne := ((prop_ver_iff hq hcs j).mp hv).2
        have hsame := hown j hj hb
        simp only [hstrict, legacyEquals, ite_true] at hne
        rw [hsame] at hne; cases hne
    · cases hs

/-- **Not immutable** (legacy.immutable.props, last sentence). In a legacy child that is not
    immutable, an entry that reads only props whose passed values are objects runs exactly when the
    parent invalidated one of the passed expressions. -/
theorem mutable_runs_iff (st : St) (hq : Quiet P st) (hi : P.child = .legacy false)
    (x : Nat) (path : List String) (w : Val) (i : Nat) (e : Entry) (he : P.entries[i]? = some e)
    (hc : e.child = true) (hk : e.kind = .reactive ∨ e.kind = .template)
    (hd : ∀ r ∈ e.reads, P.direct r.1 = false)
    (hobj : ∀ r ∈ e.reads, (passedVal P (writeSrc P st x path w) r.1).isObj = true) :
    Runs P (writeSrc P st x path w) i e ↔
      ∃ r ∈ e.reads, Reevaluated P st (writeSrc P st x path w) r.1 := by
  have hs : P.strict = false := by simp [Prog.strict, hi]
  refine (child_runs_iff st hq x path w i e he hc hk hd).trans ?_
  constructor
  · rintro ⟨r, hr, h, _⟩; exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, h, ?_⟩
    rw [hs]
    apply not_equal_of_obj
    rw [received_eq]
    split
    · rename_i hu; have := hobj r hr; rw [hu] at this; cases this
    · exact hobj r hr

/-! ## The child assigns a prop that is not bound -/

theorem fresh_refresh (st : St) (j : Nat) : cellStale P (refresh P st j) false j = false := by
  rw [cellStale_false_iff]
  intro x hx
  have : (refresh P st j).cells false j = freshCell P st false j := by simp [refresh]
  rw [this]
  exact fresh_seen st false j x hx

theorem override_stale (st : St) (j : Nat) (w : Val) (r : Bool) (i : Nat) :
    cellStale P (override P st j w) r i = cellStale P st r i := by
  unfold cellStale override
  by_cases h : r = false ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, ite_false]

theorem override_val (st : St) (j : Nat) (w : Val) :
    ((override P st j w).cells false j).val = jsSet O P.strict (st.cells false j).val w := by
  simp [override]

/-- A parent entry does not run in a flush before which no binding of the parent was invalidated. -/
theorem parent_not_run {st st1 : St} (hq : Quiet P st) (hl : st1.last = st.last)
    (hs : st1.srcs = st.srcs) (i : Nat) (e : Entry) (he : P.entries[i]? = some e)
    (hc : e.child = false) : ¬ Runs P st1 i e := by
  rw [runs_iff P hq hl i e he]
  rintro ⟨s, hsig, hv⟩
  obtain ⟨x, rfl⟩ := parent_sigs hc s hsig
  rw [srcs_ver_flush, hs] at hv
  exact hv rfl

/-- **Local assignment** (legacy.props.local-assignment). An assignment `p = w` in the child, when
    the parent did not bind the prop, gives the prop the value `w`, at once and after the flush; the
    objects and the bindings of the parent, and the other props, are unchanged; no entry of the
    parent runs; and if `w` is not the value that the prop had, every entry of the child that reads
    the prop runs. -/
theorem local_assignment (st : St) (j : Nat) (w : Val) (hb : (P.prop j).passed.isBind = false) :
    let st1 := assignProp P st j w
    propVal P st1 j = w ∧ propVal P (flush P st1) j = w ∧
    st1.heap = st.heap ∧ st1.srcs = st.srcs ∧ (∀ r i, ¬ (r = false ∧ i = j) → st1.cells r i = st.cells r i) ∧
    (Quiet P st → ∀ i e, P.entries[i]? = some e →
      (e.child = false → ¬ Runs P st1 i e) ∧
      (e.readsProp j → w ≠ propVal P st j → Runs P st1 i e)) := by
  have hd := direct_false_of_unbound hb
  have hst1 : assignProp P st j w = override P (refresh P st j) j w := by simp [assignProp, hb]
  simp only
  have hval : ((assignProp P st j w).cells false j).val.1 = w := by
    rw [hst1, override_val, jsSet_val]
  have hns : cellStale P (assignProp P st j w) false j = false := by
    rw [hst1, override_stale]; exact fresh_refresh st j
  have hfl : propVal P (flush P (assignProp P st j w)) j = w := by
    rw [propVal_flush]
    simp only [propVal, hd, Bool.false_eq_true, ite_false]
    show (freshCell P (assignProp P st j w) false j).val.1 = w
    simp [freshCell, hns, hval]
  refine ⟨by simp [propVal, hd, hval], hfl, by rw [hst1]; rfl, by rw [hst1]; rfl, ?_, ?_⟩
  · intro r i h
    rw [hst1]
    simp only [override, refresh, h, ite_false]
  · intro hq i e he
    refine ⟨fun hc => parent_not_run hq (assignProp_last P st j w).1 (by rw [hst1]; rfl) i e he hc, ?_⟩
    intro hr hne
    refine prop_update_ops st hq [.assign j w] (by simp) j hd ?_ i e he hr
    show propVal P (flush P (assignProp P st j w)) j ≠ _
    rw [hfl]; exact hne

/-- **The local value lasts** (legacy.props.local-assignment). After the child has assigned `w` to a
    prop that is not bound, the prop has the value `w` as long as the child does not assign it again
    and the parent does not invalidate a binding of the passed expression, whatever else the
    components do, over any number of flushes. -/
theorem local_value_lasts (st : St) (j : Nat) (w : Val) (hb : (P.prop j).passed.isBind = false)
    (ops : List Op) (hna : ∀ v, Op.assign j v ∉ ops)
    (hsrc : ∀ x ∈ (P.prop j).passed.deps,
      ((steps P (assignProp P st j w) ops).srcs x).2 = (st.srcs x).2) :
    propVal P (steps P (assignProp P st j w) ops) j = w := by
  have hd := direct_false_of_unbound hb
  -- the invariant: the cell has the value and is up to date
  have key : ∀ (ops : List Op) (s : St), (∀ v, Op.assign j v ∉ ops) →
      cellStale P s false j = false → (s.cells false j).val.1 = w →
      (∀ x ∈ (P.prop j).passed.deps, ((steps P s ops).srcs x).2 = (s.srcs x).2) →
      ((steps P s ops).cells false j).val.1 = w := by
    intro ops
    induction ops with
    | nil => intro s _ _ hv _; exact hv
    | cons op ops ih =>
      intro s hna hns hv hs
      have h1 := step_after P s op
      have h2 := steps_after P ops (step P s op)
      have hmid : ∀ x ∈ (P.prop j).passed.deps, ((step P s op).srcs x).2 = (s.srcs x).2 := by
        intro x hx
        have a := h1.ver_le (.src x)
        have b := h2.ver_le (.src x)
        have c := hs x hx
        simp only [ver] at a b
        simp only [steps, List.foldl_cons] at c b
        omega
      have hcell : (((step P s op).cells false j).seen = (s.cells false j).seen) ∧
          ((step P s op).cells false j).val.1 = w := by
        have hfr : ∀ i, (refresh P s i).cells false j = s.cells false j := by
          intro i
          simp only [refresh]
          split
          · rename_i h; rw [← h.2]; simp [freshCell, hns]
          · rfl
        cases op with
        | write x path v =>
          have := (writeSrc_last P s x path v).2.1
          rw [step, this]; exact ⟨rfl, hv⟩
        | assign i v =>
          have hij : j ≠ i := fun e => hna v (by simp [e])
          simp only [step, assignProp]
          split
          · rw [(setter_last P s i v).2.1]; exact ⟨rfl, hv⟩
          · simp only [override, hij, and_false, ite_false, hfr]; exact ⟨trivial, hv⟩
        | mutate i path v =>
          simp only [step, mutateProp]
          split
          · rw [hfr]; exact ⟨rfl, hv⟩
          · split
            · rw [(setter_last P _ i _).2.1]; simp only [hfr]; exact ⟨trivial, hv⟩
            · by_cases hij : j = i
              · subst hij
                simp only [override, and_self, ite_true, hfr, jsSet_val]; exact ⟨trivial, hv⟩
              · simp only [override, hij, and_false, ite_false, hfr]; exact ⟨trivial, hv⟩
        | read i => simp only [step, hfr]; exact ⟨trivial, hv⟩
        | flush =>
          have hf : freshCell P s false j = s.cells false j := by simp [freshCell, hns]
          simp only [step]
          rw [(flush_val P s false j).2, (flush_val P s false j).1, hf]; exact ⟨rfl, hv⟩
      apply ih (step P s op) (fun v h => hna v (by simp [h])) _ hcell.2
      · intro x hx
        have c := hs x hx
        rw [hmid x hx]; exact c
      · rw [cellStale_false_iff] at hns ⊢
        intro x hx
        rw [hmid x hx, hcell.1]; exact hns x hx
  have hst1 : assignProp P st j w = override P (refresh P st j) j w := by simp [assignProp, hb]
  simp only [propVal, hd, Bool.false_eq_true, ite_false]
  refine key ops _ hna ?_ ?_ ?_
  · rw [hst1, override_stale]; exact fresh_refresh st j
  · rw [hst1, override_val, jsSet_val]
  · intro x hx; rw [hsrc x hx, hst1]; rfl

/-- **The parent's value replaces the local one** (legacy.props.local-assignment). After the child
    has assigned a prop that is not bound, with or without a flush in between, and the parent then
    assigns a binding, or a member through a binding of the passed expression, so that the passed value
    changes, the prop has the value that the parent passes. -/
theorem parent_replaces (st : St) (j : Nat) (w : Val) (hb : (P.prop j).passed.isBind = false)
    (flushed : Bool) (x : Nat) (path : List String) (v : Val) :
    let s := if flushed then flush P (assignProp P st j w) else assignProp P st j w
    passedVal P (writeSrc P s x path v) j ≠ passedVal P s j →
    (path = [] ∨ (P.parentImmutable = false ∧ x ∈ (P.prop j).passed.deps)) →
    passedVal P (writeSrc P s x path v) j ≠ .undef →
    propVal P (flush P (writeSrc P s x path v)) j = passedVal P (writeSrc P s x path v) j := by
  intro s hch hdp hu
  have hd := direct_false_of_unbound hb
  have hst1 : assignProp P st j w = override P (refresh P st j) j w := by simp [assignProp, hb]
  have h0 : cellStale P (assignProp P st j w) false j = false := by
    rw [hst1, override_stale]; exact fresh_refresh st j
  have hns : cellStale P s false j = false := by
    cases flushed with
    | false => exact h0
    | true => exact (flush_quiet P _).cells false j
  obtain ⟨y, hy, hv⟩ := write_reevaluates s x path v j hch hdp
  have hcs := (writeSrc_last P s x path v).2.1
  have hstale : cellStale P (writeSrc P s x path v) false j = true := by
    rw [cellStale_iff]
    refine ⟨y, hy, ?_⟩
    rw [hcs, ← (cellStale_false_iff s false j).mp hns y hy]; exact hv
  rw [propVal_flush]
  simp only [propVal, hd, Bool.false_eq_true, ite_false]
  show (freshCell P (writeSrc P s x path v) false j).val.1 = _
  simp only [freshCell, hstale, ite_true, evalCell, jsSet_val]
  show received P _ j = _
  rw [received_eq]; simp [hu]

/-! ## The child writes a bound prop -/

/-- The setter of a bound prop assigns the bound expression: the binding `x`, or a member of the
    object that it holds. -/
theorem setter_writes (st : St) (j x : Nat) (key : Option String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (hok : key = none ∨ (st.srcs x).1.isObj = true) :
    passedVal P (setter P st j w) j = w := by
  unfold setter passedVal
  rw [hp]
  cases key with
  | none => simp [Passed.val, writeSrc, jsSet_val, getPath]
  | some k =>
    rcases hok with h | h
    · cases h
    · obtain ⟨a, ha⟩ := (isObj_iff _).mp h
      simp [Passed.val, writeSrc, ha, holder, jsSet_val, getPath, putProp]

/-- **Bound assignment** (legacy.props.bind). An assignment `p = w` in the child, when the parent
    passes the prop with `bind:p={x}` or `bind:p={x.k}`, writes the bound expression: afterwards it
    has the value `w` (for `x.k`, when `x` holds an object; otherwise the assignment throws), and
    so has the prop, if `w` is not undefined. If the binding `x` is thereby invalidated, every entry
    of the parent that reads `x` runs in the flush. It is invalidated when `w` is a new value, or an
    object in a parent that is not immutable, for `x`, and always for `x.k` in a parent that is not
    immutable. -/
theorem bound_assignment (st : St) (hq : Quiet P st) (j x : Nat) (key : Option String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (hok : key = none ∨ (st.srcs x).1.isObj = true) :
    let st1 := assignProp P st j w
    passedVal P st1 j = w ∧
    (w ≠ .undef → w ≠ passedVal P st j → (key = none ∨ P.parentImmutable = false) →
      propVal P (flush P st1) j = w) ∧
    ((key = none ∧ (w ≠ (st.srcs x).1 ∨ (P.parentImmutable = false ∧ w.isObj = true))) ∨
        (key ≠ none ∧ P.parentImmutable = false) →
      ∀ i e, P.entries[i]? = some e → e.readsSrc x → Runs P st1 i e) := by
  have hst1 : assignProp P st j w = setter P st j w := by simp [assignProp, hp, Passed.isBind]
  have hval := setter_writes st j x key w hp hok
  simp only
  rw [hst1]
  obtain ⟨hl, hc, _⟩ := setter_last P st j w
  have hinv : (key = none ∧ (w ≠ (st.srcs x).1 ∨ (P.parentImmutable = false ∧ w.isObj = true))) ∨
        (key ≠ none ∧ P.parentImmutable = false) →
      ((setter P st j w).srcs x).2 ≠ (st.srcs x).2 := by
    unfold setter
    rw [hp]
    rintro (⟨rfl, h⟩ | ⟨hk, himm⟩)
    · simp only [Option.toList, writeSrc, ite_true]
      rw [jsSet_ver_iff]
      rcases h with h | ⟨himm, h⟩
      · exact not_equal_of_ne h
      · rw [himm]; exact not_equal_of_obj h
    · cases key with
      | none => exact absurd rfl hk
      | some k =>
        rcases hok with h | h
        · cases h
        · obtain ⟨a, ha⟩ := (isObj_iff _).mp h
          simp only [Option.toList]
          exact mutation_invalidates st x k [] w himm (by simp [ha, holder])
  refine ⟨hval, fun hu hne hk => ?_, fun h i e he hr => ?_⟩
  · have hre : Reevaluated P st (setter P st j w) j := by
      refine ⟨x, by simp [hp, Passed.deps], hinv ?_⟩
      cases key with
      | none =>
        refine .inl ⟨rfl, .inl ?_⟩
        intro e; apply hne; rw [e]; simp [passedVal, hp, Passed.val, getPath]
      | some k =>
        rcases hk with h | h
        · cases h
        · exact .inr ⟨by simp, h⟩
    rw [propVal_reevaluated hq hc j hre, received_eq, hval]; simp [hu]
  · rw [runs_iff P hq hl i e he]
    exact ⟨.src x, sig_of_readsSrc hr, hinv h⟩

/-- What a mutation in the child does before the prop is written: the member assignment. -/
theorem mutate_unfold (st : St) (j : Nat) (path : List String) (w : Val) (a : Nat) (k : String)
    (hh : holder st.heap (propVal P (refresh P st j) j) path = some (a, k)) :
    mutateProp P st j path w =
      let s := { refresh P st j with heap := putProp st.heap a k w }
      if (P.prop j).passed.isBind then setter P s j (getter P s false j).1
      else override P s j ((refresh P st j).cells false j).val.1 := by
  unfold mutateProp
  have : holder (refresh P st j).heap (propVal P (refresh P st j) j) path = some (a, k) := hh
  simp only [this]
  rfl

/-- In a quiet state, reading a prop changes nothing. -/
theorem quiet_refresh {st : St} (hq : Quiet P st) (j : Nat) : refresh P st j = st := by
  have : (refresh P st j).cells = st.cells := by
    funext r i
    simp only [refresh]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [freshCell, hq.cells false i]
    · rfl
  cases st
  simp only [refresh] at this ⊢
  rw [this]

/-- `bound_mutation_source` in any state in which the prop is up to date. -/
theorem bound_mutation_fresh (st : St) (j : Nat) (hr0 : refresh P st j = st) (x : Nat) (key : Option String)
    (path : List String) (w : Val) (hp : (P.prop j).passed = .bind x key)
    (himm : P.parentImmutable = false) (hobj : (passedVal P st j).isObj = true) (a : Nat) (k : String)
    (hh : holder st.heap (propVal P st j) path = some (a, k)) :
    let st1 := mutateProp P st j path w
    (st.srcs x).2 < (st1.srcs x).2 ∧ st1.cells = st.cells ∧ (w ≠ .undef → st1.heap a k = w) := by
  have hr := hr0
  have hu := mutate_unfold (P := P) st j path w a k (by rw [hr]; exact hh)
  simp only at hu ⊢
  rw [hr] at hu
  have hbind : (P.prop j).passed.isBind = true := by simp [hp, Passed.isBind]
  rw [hbind] at hu
  simp only [ite_true] at hu
  rw [hu]
  generalize hs : ({ st with heap := putProp st.heap a k w } : St) = s
  have hsrc : s.srcs = st.srcs := by rw [← hs]
  have hcel : s.cells = st.cells := by rw [← hs]
  have hheap : s.heap = putProp st.heap a k w := by rw [← hs]
  have hxobj : (st.srcs x).1.isObj = true := by
    unfold passedVal at hobj
    rw [hp] at hobj
    simp only [Passed.val] at hobj
    cases key with
    | none => simpa [getPath] using hobj
    | some l => cases hv : (st.srcs x).1 <;> rw [hv] at hobj <;> simp [getPath, Val.isObj] at hobj ⊢
  obtain ⟨b, hb⟩ := (isObj_iff _).mp hxobj
  have hget : key = none → (getter P s false j).1 = .obj b := by
    rintro rfl
    simp [getter, propGet_fst, passedVal, hp, Passed.val, getPath, hsrc, hb]
  have hlt : (st.srcs x).2 < ((setter P s j (getter P s false j).1).srcs x).2 := by
    have hne : ((setter P s j (getter P s false j).1).srcs x).2 ≠ (s.srcs x).2 := by
      unfold setter
      rw [hp]
      cases key with
      | none =>
        simp only [Option.toList, writeSrc, ite_true]
        rw [jsSet_ver_iff, himm, hget rfl]
        exact not_equal_of_obj rfl
      | some l =>
        simp only [Option.toList]
        exact mutation_invalidates s x l [] _ himm (by simp [hsrc, hb, holder])
    have := (setter_after P s j (getter P s false j).1).ver_le (.src x)
    simp only [ver] at this
    rw [hsrc] at this hne
    omega
  refine ⟨hlt, by rw [(setter_last P s j _).2.1, hcel], fun hw => ?_⟩
  unfold setter
  rw [hp]
  cases key with
  | none => simp [writeSrc, hheap, putProp]
  | some l =>
    simp only [Option.toList, writeSrc, hsrc, hb, holder, putProp]
    split
    · rename_i hal
      obtain ⟨rfl, rfl⟩ := hal
      simp [getter, propGet_fst, passedVal, hp, Passed.val, hsrc, hb, getPath, hheap, putProp, hw]
    · rw [hheap]; simp [putProp]

/-- **A mutation of a bound prop invalidates the binding of the parent**: common to
    legacy.props.mutation and legacy.props.bind-runes-child-mutation. The bound expression holds an
    object, the parent is not immutable, and the mutation in the child succeeds. The mutated property
    has the assigned value. -/
theorem bound_mutation_source (st : St) (hq : Quiet P st) (j x : Nat) (key : Option String)
    (path : List String) (w : Val) (hp : (P.prop j).passed = .bind x key)
    (himm : P.parentImmutable = false) (hobj : (passedVal P st j).isObj = true) (a : Nat) (k : String)
    (hh : holder st.heap (propVal P st j) path = some (a, k)) :
    let st1 := mutateProp P st j path w
    (st.srcs x).2 < (st1.srcs x).2 ∧ st1.cells = st.cells ∧ (w ≠ .undef → st1.heap a k = w) :=
  bound_mutation_fresh st j (quiet_refresh hq j) x key path w hp himm hobj a k hh

/-- **Bound mutation** (legacy.props.mutation). In components that are not immutable, let the bound
    expression of prop `j` (`bind:p={x}` or `bind:p={x.k}`) hold an object, and let the child assign a
    member `p.k1... = w`. Then the binding `x` of the parent is invalidated, every entry of the parent
    that reads `x` runs in the flush, and so does every entry of the child that reads the prop, with
    the current values; the property has the value `w`. -/
theorem bound_mutation (st : St) (hq : Quiet P st) (hchild : P.child = .legacy false)
    (himm : P.parentImmutable = false) (j x : Nat) (key : Option String) (path : List String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (hobj : (passedVal P st j).isObj = true) (a : Nat) (k : String)
    (hh : holder st.heap (propVal P st j) path = some (a, k)) :
    let st1 := mutateProp P st j path w
    (st.srcs x).2 < (st1.srcs x).2 ∧ (w ≠ .undef → st1.heap a k = w) ∧
    ∀ i e, P.entries[i]? = some e → (e.readsSrc x ∨ e.readsProp j) → Runs P st1 i e := by
  obtain ⟨hlt, hc, hw⟩ := bound_mutation_source st hq j x key path w hp himm hobj a k hh
  have hl := (mutateProp_last P st j path w).1
  refine ⟨hlt, hw, fun i e he hr => ?_⟩
  rcases hr with hr | hr
  · rw [runs_iff P hq hl i e he]
    exact ⟨.src x, sig_of_readsSrc hr, Nat.ne_of_gt hlt⟩
  · have hre : Reevaluated P st (mutateProp P st j path w) j :=
      ⟨x, by simp [hp, Passed.deps], Nat.ne_of_gt hlt⟩
    by_cases hd : P.direct j = true
    · rw [runs_iff P hq hl i e he]
      exact ⟨.src x, sig_of_readsProp hr _ (by simp [propSigs, hd, hp, Passed.deps]), Nat.ne_of_gt hlt⟩
    · refine reader_runs hq hl hc j hre ?_ i e he hr
      have hs : P.strict = false := by simp [Prog.strict, hchild]
      rw [hs]
      have hold : (st.cells false j).val.1.isObj = true := by
        have : propVal P st j = (st.cells false j).val.1 := by simp [propVal, hd]
        rw [← this]
        cases hv : propVal P st j <;> rw [hv] at hh <;> simp [holder, Val.isObj] at hh ⊢
      by_cases heq : received P (mutateProp P st j path w) j = (st.cells false j).val.1
      · rw [heq]; exact not_equal_of_obj hold
      · exact not_equal_of_ne heq

/-- **Bound mutation in an immutable child** (legacy.props.mutation). `bound_mutation` for every child, also
    an immutable one, when a read of the bound prop evaluates the binding expression (`direct`:
    `boundDerived` is false, or the child is in runes mode). With the derived of an immutable child, which
    compares with StrictEquals, the prop would not be invalidated; the requirement excludes that
    choice. -/
theorem bound_mutation_direct (st : St) (hq : Quiet P st) (himm : P.parentImmutable = false) (j x : Nat)
    (hd : P.direct j = true) (key : Option String) (path : List String) (w : Val)
    (hp : (P.prop j).passed = .bind x key) (hobj : (passedVal P st j).isObj = true) (a : Nat) (k : String)
    (hh : holder st.heap (propVal P st j) path = some (a, k)) :
    let st1 := mutateProp P st j path w
    (st.srcs x).2 < (st1.srcs x).2 ∧ (w ≠ .undef → st1.heap a k = w) ∧
    ∀ i e, P.entries[i]? = some e → (e.readsSrc x ∨ e.readsProp j) → Runs P st1 i e := by
  obtain ⟨hlt, _, hw⟩ := bound_mutation_source st hq j x key path w hp himm hobj a k hh
  refine ⟨hlt, hw, fun i e he hr => ?_⟩
  rw [runs_iff P hq (mutateProp_last P st j path w).1 i e he]
  rcases hr with hr | hr
  · exact ⟨.src x, sig_of_readsSrc hr, Nat.ne_of_gt hlt⟩
  · exact ⟨.src x, sig_of_readsProp hr _ (by simp [propSigs, hd, hp, Passed.deps]), Nat.ne_of_gt hlt⟩

/-- **Unbound mutation** (legacy.props.mutation-unbound). In a legacy child that is not immutable, let
    the child assign a member `p.k1... = w` of an object that the parent passes without `bind:`. The
    property has the value `w` and the prop still holds the object; every entry of the child that
    reads the prop runs in the flush, with the current values; no binding of the parent is
    invalidated, and no entry of the parent runs, whatever it reads. -/
theorem unbound_mutation (st : St) (hq : Quiet P st) (hchild : P.child = .legacy false)
    (j : Nat) (path : List String) (w : Val) (hb : (P.prop j).passed.isBind = false)
    (a : Nat) (k : String) (hh : holder st.heap (propVal P st j) path = some (a, k)) :
    let st1 := mutateProp P st j path w
    st1.heap = putProp st.heap a k w ∧ propVal P (flush P st1) j = propVal P st j ∧
    st1.srcs = st.srcs ∧
    ∀ i e, P.entries[i]? = some e →
      (e.readsProp j → Runs P st1 i e) ∧ (e.child = false → ¬ Runs P st1 i e) := by
  have hr := quiet_refresh hq j
  have hu := mutate_unfold (P := P) st j path w a k (by rw [hr]; exact hh)
  simp only [hb, hr, Bool.false_eq_true, ite_false] at hu
  have hl := (mutateProp_last P st j path w).1
  have hd := direct_false_of_unbound hb
  have hs : P.strict = false := by simp [Prog.strict, hchild]
  have hsrc : (mutateProp P st j path w).srcs = st.srcs := by rw [hu]; rfl
  have hold : (st.cells false j).val.1.isObj = true := by
    have : propVal P st j = (st.cells false j).val.1 := by simp [propVal, hd]
    rw [← this]
    cases hv : propVal P st j <;> rw [hv] at hh <;> simp [holder, Val.isObj] at hh ⊢
  have hcell : ((mutateProp P st j path w).cells false j).val =
      jsSet O false (st.cells false j).val (st.cells false j).val.1 := by
    rw [hu, override_val, hs]
  have hns : cellStale P (mutateProp P st j path w) false j = false := by
    rw [hu, override_stale]; exact hq.cells false j
  refine ⟨by rw [hu]; rfl, ?_, hsrc, fun i e he => ⟨fun hrd => ?_, fun hc => ?_⟩⟩
  · rw [propVal_flush]
    simp only [propVal, hd, Bool.false_eq_true, ite_false]
    show (freshCell P _ false j).val.1 = _
    simp [freshCell, hns, hcell, jsSet_val]
  · rw [runs_iff P hq hl i e he]
    refine ⟨.prop j, sig_of_readsProp hrd _ (by simp [propSigs, hd]), ?_⟩
    show (freshCell P (mutateProp P st j path w) false j).val.2 ≠ (st.cells false j).val.2
    simp only [freshCell, hns, Bool.false_eq_true, ite_false, hcell]
    rw [jsSet_ver_iff]
    exact not_equal_of_obj hold
  · exact parent_not_run hq hl hsrc i e he hc

/-- **Mutation in a runes-mode child** (legacy.props.bind-runes-child-mutation). Let a legacy parent
    that is not immutable pass an object to a `$bindable` prop of a child in runes mode, and let the
    child assign a member `p.k1... = w`. With `bind:`, the bound binding is invalidated and every entry
    of the parent that reads it runs in the flush. Without `bind:`, no binding of the parent is
    invalidated and no entry of the parent runs. In both cases the property has the value `w`. -/
theorem runes_child_mutation (st : St) (hq : Quiet P st) (_hchild : P.child = .runes)
    (himm : P.parentImmutable = false) (j : Nat) (path : List String) (w : Val)
    (hobj : (passedVal P st j).isObj = true) (a : Nat) (k : String)
    (hh : holder st.heap (propVal P st j) path = some (a, k)) :
    let st1 := mutateProp P st j path w
    (∀ x key, (P.prop j).passed = .bind x key →
      (st.srcs x).2 < (st1.srcs x).2 ∧
      ∀ i e, P.entries[i]? = some e → e.readsSrc x → Runs P st1 i e) ∧
    ((P.prop j).passed.isBind = false →
      st1.srcs = st.srcs ∧ ∀ i e, P.entries[i]? = some e → e.child = false → ¬ Runs P st1 i e) ∧
    (w ≠ .undef → st1.heap a k = w) := by
  have hl := (mutateProp_last P st j path w).1
  have hr := quiet_refresh hq j
  have hu := mutate_unfold (P := P) st j path w a k (by rw [hr]; exact hh)
  refine ⟨fun x key hp => ?_, fun hb => ?_, fun hw => ?_⟩
  · obtain ⟨hlt, _, _⟩ := bound_mutation_source st hq j x key path w hp himm hobj a k hh
    refine ⟨hlt, fun i e he hrd => ?_⟩
    rw [runs_iff P hq hl i e he]
    exact ⟨.src x, sig_of_readsSrc hrd, Nat.ne_of_gt hlt⟩
  · simp only [hb, hr, Bool.false_eq_true, ite_false] at hu
    have hsrc : (mutateProp P st j path w).srcs = st.srcs := by rw [hu]; rfl
    exact ⟨hsrc, fun i e he hc => parent_not_run hq hl hsrc i e he hc⟩
  · cases hp : (P.prop j).passed with
    | bind x key => exact (bound_mutation_source st hq j x key path w hp himm hobj a k hh).2.2 hw
    | absent => rw [hu]; simp [hp, Passed.isBind, override, putProp]
    | expr e => rw [hu]; simp [hp, Passed.isBind, override, putProp]

end

end SvelteLegacy.Pkg91AnnexBLegacy07
