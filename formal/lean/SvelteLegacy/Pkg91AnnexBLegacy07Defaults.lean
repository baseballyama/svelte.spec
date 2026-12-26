/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-07): the default values of legacy props
  (sec-legacy-prop-defaults) over whole executions of the machine of `Pkg91AnnexBLegacy07`: how often
  an initializer is evaluated, when a prop keeps or loses its default value, and the default value
  written to the bound expression of the parent.
-/
import SvelteLegacy.Pkg91AnnexBLegacy07Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy07

open SvelteCore SvelteLegacy.LegacyFull

section
variable (P : Prog)

/-! ## The initializer is evaluated at most once -/

/-- How many times the initializer of prop `j` has been evaluated. -/
def evaluations (st : St) (j : Nat) : Nat := st.log.count (.fallback j)

theorem flushRuns_no_fallback (st : St) (j : Nat) : (flushRuns P st).count (.fallback j) = 0 := by
  rw [List.count_eq_zero]
  intro h
  unfold flushRuns at h
  rcases List.mem_append.mp h with h | h <;>
  · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp h
    unfold runOf at hk
    split at hk
    · cases hk
    · split at hk
      · cases hk
      · cases hk

theorem flush_evaluations (st : St) (j : Nat) : evaluations (flush P st) j = evaluations st j := by
  unfold evaluations
  rw [flush_log, List.count_append, flushRuns_no_fallback, Nat.add_zero]

theorem step_evaluations (st : St) (op : Op) (j : Nat) :
    evaluations (step P st op) j = evaluations st j := by
  cases op with
  | write x path w => simp only [evaluations, step, (writeSrc_last P st x path w).2.2]
  | assign i w => simp only [evaluations, step, (assignProp_last P st i w).2]
  | mutate i path w => simp only [evaluations, step, (mutateProp_last P st i path w).2]
  | read i => simp [evaluations, step, refresh]
  | flush => exact flush_evaluations P st j

theorem steps_evaluations (j : Nat) : ∀ (ops : List Op) (st : St),
    evaluations (steps P st ops) j = evaluations st j
  | [], _ => rfl
  | op :: ops, st => (steps_evaluations j ops (step P st op)).trans (step_evaluations P st op j)

theorem create_evaluations (st : St) (i j : Nat) : evaluations (create P st i) j = evaluations st j := by
  unfold create
  split
  · rfl
  · split
    · rfl
    · simp [evaluations, runEntry, settle]

theorem creates_evaluations (j : Nat) : ∀ (L : List Nat) (st : St),
    evaluations (L.foldl (create P) st) j = evaluations st j
  | [], _ => rfl
  | i :: L, st => (creates_evaluations j L (create P st i)).trans (create_evaluations P st i j)

/-- The initializer that the child evaluates for prop `j` (none in runes mode, see `initProp`). -/
def initializer (j : Nat) : Option Val := if P.child = .runes then none else (P.prop j).fallback

theorem setters_last (j : Nat) : ∀ (L : List Val) (st : St),
    (L.foldl (fun s w => setter P s j w) st).last = st.last ∧
      (L.foldl (fun s w => setter P s j w) st).cells = st.cells ∧
      (L.foldl (fun s w => setter P s j w) st).log = st.log
  | [], _ => ⟨rfl, rfl, rfl⟩
  | w :: L, st => by
    obtain ⟨a, b, c⟩ := setters_last j L (setter P st j w)
    obtain ⟨a', b', c'⟩ := setter_last P st j w
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

theorem initProp_log (st : St) (j : Nat) :
    (initProp P st j).log = st.log ++ List.replicate
      (createLegacyProp O (passedVal P st j) (initializer P j) (P.prop j).passed.isBind).evaluations
      (.fallback j) := by
  simp only [initProp, (setters_last P j _ st).2.2]; rfl

theorem initProp_evaluations (st : St) (i j : Nat) :
    evaluations (initProp P st i) j = evaluations st j +
      if i = j ∧ passedVal P st j = .undef ∧ (initializer P j).isSome = true then 1 else 0 := by
  unfold evaluations
  rw [initProp_log, List.count_append, List.count_replicate]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [beq_self_eq_true, ite_true, true_and]
    obtain ⟨hle, hiff⟩ :=
      prop_default_lazy O (passedVal P st i) (initializer P i) (P.prop i).passed.isBind
    rw [isUndefined_iff] at hiff
    split
    · rename_i h; exact hiff.mpr h
    · rename_i h
      have : (createLegacyProp O (passedVal P st i) (initializer P i)
        (P.prop i).passed.isBind).evaluations ≠ 1 := fun h' => h (hiff.mp h')
      omega
  · simp [hij]

theorem initState_succ (n : Nat) : initState P (n + 1) = initProp P (initState P n) n := by
  simp [initState, List.range_succ]

theorem initState_evaluations (j : Nat) : ∀ n, evaluations (initState P n) j =
    if j < n ∧ passedVal P (initState P j) j = .undef ∧ (initializer P j).isSome = true then 1 else 0
  | 0 => by
    have : evaluations (start P) j = 0 := rfl
    simp [initState, creates_evaluations, this]
  | n + 1 => by
    rw [initState_succ, initProp_evaluations, initState_evaluations j n]
    by_cases h : n = j
    · subst h; simp
    · by_cases h' : j < n
      · have : j < n + 1 := by omega
        simp [h, h', this]
      · have : ¬ j < n + 1 := by omega
        simp [h, h', this]

/-- **Lazy defaults** (legacy.props.default-lazy). Over every execution (`mount` and any operations of
    the parent and the child, with any number of flushes), the initializer of a prop is evaluated
    once if the prop is undefined when it is initialized, and never otherwise; and all of the
    evaluations have happened when `mount` ends. -/
theorem default_lazy (ops : List Op) (j : Nat) :
    evaluations (exec P ops) j =
      (if j < P.props.length ∧ passedVal P (initState P j) j = .undef ∧
        (initializer P j).isSome = true then 1 else 0) ∧
    evaluations (exec P ops) j = evaluations (initState P P.props.length) j ∧
    evaluations (exec P ops) j ≤ 1 := by
  have h : evaluations (exec P ops) j = evaluations (initState P P.props.length) j := by
    unfold exec
    rw [steps_evaluations]
    unfold mount
    rw [flush_evaluations, creates_evaluations]
  refine ⟨h.trans (initState_evaluations P j _), h, ?_⟩
  rw [h, initState_evaluations]
  split <;> simp

/-! ## When a prop loses its default value -/

/-- `fallbackValue` of prop `j` (sec-createlegacyprop step 2). -/
def fallbackValue (st : St) (j : Nat) : Val := (st.cells false j).fb

/-- Whether the parent passes a value other than undefined for prop `j` when `op` is performed in
    `st`, in the sense of legacy.props.default-not-restored: the props object has it at the end of a
    flush (step 5), or the component reads the prop, which evaluates the getter (step 4.b). -/
def Gives (st : St) (op : Op) (j : Nat) : Bool :=
  decide (passedVal P st j ≠ .undef) &&
    match op with
    | .flush => true
    | .read i | .mutate i _ _ => decide (i = j) && cellStale P st false j
    | .assign i _ => decide (i = j) && cellStale P st false j && !(P.prop j).passed.isBind
    | .write _ _ _ => false

theorem fresh_fb (st : St) (j : Nat) :
    (freshCell P st false j).fb =
      if cellStale P st false j = true ∧ passedVal P st j ≠ .undef then .undef else fallbackValue st j := by
  unfold freshCell fallbackValue
  by_cases h : cellStale P st false j = true
  · by_cases hu : passedVal P st j = .undef <;> simp [h, hu, evalCell, getter, propGet_snd]
  · simp [h]

theorem refresh_fb (st : St) (i j : Nat) :
    fallbackValue (refresh P st i) j =
      if i = j ∧ cellStale P st false j = true ∧ passedVal P st j ≠ .undef then .undef
      else fallbackValue st j := by
  by_cases h : i = j
  · subst h
    have : fallbackValue (refresh P st i) i = (freshCell P st false i).fb := by
      simp [fallbackValue, refresh]
    rw [this, fresh_fb]; simp
  · have : fallbackValue (refresh P st i) j = fallbackValue st j := by
      simp [fallbackValue, refresh, Ne.symm h]
    rw [this]; simp [h]

theorem override_fb (st : St) (i j : Nat) (w : Val) :
    fallbackValue (override P st i w) j = fallbackValue st j := by
  unfold fallbackValue override
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **One operation and the default value**: `fallbackValue` becomes undefined exactly when the parent
    passes another value than undefined, and is never set again. -/
theorem step_fallback (st : St) (op : Op) (j : Nat) :
    fallbackValue (step P st op) j =
      if Gives P st op j = true then .undef else fallbackValue st j := by
  cases op with
  | write x path w =>
    simp [Gives, step, fallbackValue, (writeSrc_last P st x path w).2.1]
  | assign i w =>
    simp only [step, assignProp]
    by_cases hb : (P.prop i).passed.isBind = true
    · simp only [hb, ite_true]
      have : Gives P st (.assign i w) j = false := by
        by_cases h : i = j
        · subst h; simp [Gives, hb]
        · simp [Gives, h]
      simp [this, fallbackValue, (setter_last P st i w).2.1]
    · simp only [hb, Bool.false_eq_true, ite_false, override_fb, refresh_fb]
      by_cases h : i = j
      · subst h; simp [Gives, hb, and_comm]
      · simp [Gives, h]
  | mutate i path w =>
    have hm : fallbackValue (step P st (.mutate i path w)) j = fallbackValue (refresh P st i) j := by
      simp only [step, mutateProp]
      split
      · rfl
      · split
        · unfold fallbackValue; rw [(setter_last P _ i _).2.1]
        · rw [override_fb]; rfl
    rw [hm, refresh_fb]
    by_cases h : i = j
    · subst h; simp [Gives, and_comm]
    · simp [Gives, h]
  | read i =>
    have hm : fallbackValue (step P st (.read i)) j = fallbackValue (refresh P st i) j := rfl
    rw [hm, refresh_fb]
    by_cases h : i = j
    · subst h; simp [Gives, and_comm]
    · simp [Gives, h]
  | flush =>
    have hm : fallbackValue (step P st .flush) j = ((flush P st).cells false j).fb := rfl
    rw [hm, flush_cells]
    by_cases hu : passedVal P st j = .undef
    · simp [hu, Gives, fresh_fb]
    · simp [hu, Gives]

/-- An execution in which the parent passes a value for prop `j` at some operation. -/
def EverGives (st : St) (ops : List Op) (j : Nat) : Prop :=
  ∃ pre op post, ops = pre ++ op :: post ∧ Gives P (steps P st pre) op j = true

/-- **The default value is lost for ever, and only by a passed value**
    (legacy.props.default-not-restored). -/
theorem steps_fallback (j : Nat) : ∀ (ops : List Op) (st : St),
    (EverGives P st ops j → fallbackValue (steps P st ops) j = .undef) ∧
    (¬ EverGives P st ops j → fallbackValue (steps P st ops) j = fallbackValue st j)
  | [], st => by
    refine ⟨?_, fun _ => rfl⟩
    rintro ⟨pre, op, post, h, _⟩
    cases pre <;> cases h
  | op :: ops, st => by
    obtain ⟨h1, h2⟩ := steps_fallback j ops (step P st op)
    have hsplit : EverGives P st (op :: ops) j ↔
        Gives P st op j = true ∨ EverGives P (step P st op) ops j := by
      constructor
      · rintro ⟨pre, o, post, h, hg⟩
        cases pre with
        | nil => cases h; exact .inl hg
        | cons a t => cases h; exact .inr ⟨t, o, post, rfl, hg⟩
      · rintro (h | ⟨pre, o, post, rfl, hg⟩)
        · exact ⟨[], op, ops, rfl, h⟩
        · exact ⟨op :: pre, o, post, rfl, hg⟩
    have hstep := step_fallback P st op j
    show (_ → fallbackValue (steps P (step P st op) ops) j = _) ∧
      (_ → fallbackValue (steps P (step P st op) ops) j = _)
    rw [hsplit]
    constructor
    · intro h
      by_cases he : EverGives P (step P st op) ops j
      · exact h1 he
      · rcases h with h | h
        · rw [h2 he, hstep, h]; simp
        · exact absurd h he
    · intro h
      have hg : Gives P st op j = false := by
        cases hg : Gives P st op j
        · rfl
        · exact absurd (.inl hg) h
      rw [h2 (fun he => h (.inr he)), hstep, hg]; simp

/-- **Defaults are not restored** (legacy.props.default-not-restored). Take any execution in which the
    parent has at some point passed a value other than undefined for prop `j`: at the end of a flush,
    whether or not the child read the prop, or when the child read the prop. If the parent passes
    undefined afterwards, that is, the passed value is now undefined and a binding of the passed
    expression was invalidated since the prop was last evaluated, the prop is undefined after the
    next flush, whatever its default value. (A direct read evaluates the expression each time.) -/
theorem default_not_restored (ops : List Op) (j : Nat) (hg : EverGives P (mount P) ops j)
    (hu : passedVal P (exec P ops) j = .undef)
    (hs : cellStale P (exec P ops) false j = true ∨ P.direct j = true) :
    propVal P (flush P (exec P ops)) j = .undef := by
  have hf := (steps_fallback P j ops (mount P)).1 hg
  change fallbackValue (exec P ops) j = .undef at hf
  generalize exec P ops = s at hu hs hf
  have hfr : (freshCell P s false j).fb = .undef := by rw [fresh_fb, hf]; simp
  rw [propVal_flush]
  unfold propVal
  split
  · show (propGet O (freshCell P s false j).fb (passedVal P s j)).1 = _
    rw [propGet_fst, hu, hfr]; rfl
  · rename_i hd
    have hst := hs.resolve_right hd
    show (freshCell P s false j).val.1 = _
    simp only [freshCell, hst, ite_true, evalCell, jsSet_val, getter, Bool.false_eq_true, ite_false,
      propGet_fst, hu]
    exact hf

/-- The usual case: a flush ends while the parent passes a value, read by the child or not (step 5 of
    CreateLegacyProp), and then the parent makes the passed value undefined. -/
theorem default_not_restored_flush (st0 : St) (j : Nat) (x : Nat) (path : List String) (w : Val)
    (hd : path = [] ∨ (P.parentImmutable = false ∧ x ∈ (P.prop j).passed.deps))
    (hb : passedVal P st0 j ≠ .undef)
    (ha : passedVal P (writeSrc P (flush P st0) x path w) j = .undef) :
    propVal P (flush P (writeSrc P (flush P st0) x path w)) j = .undef := by
  have hu := (prop_update (flush P st0) (flush_quiet P st0) x path w j
    (by rw [ha, flush_passedVal]; exact Ne.symm hb) hd).2.1 ha
  rw [hu]
  have := step_fallback P st0 .flush j
  simp only [Gives, hb, ne_eq, not_false_eq_true, decide_true, Bool.and_true, ite_true] at this
  exact this

theorem initProp_unbound (st : St) (j : Nat) (d : Val) (hb : (P.prop j).passed.isBind = false)
    (hi : initializer P j = some d) (hu : passedVal P st j = .undef) :
    propVal P (initProp P st j) j = d ∧ fallbackValue (initProp P st j) j = d ∧
      (initProp P st j).srcs = st.srcs ∧ (initProp P st j).heap = st.heap := by
  have hu' : isUndefined O (Val.undef) = true := (isUndefined_iff _).mpr rfl
  have hd := direct_false_of_unbound hb
  unfold initializer at hi
  simp [propVal, hd, fallbackValue, initProp, hi, hu, createLegacyProp, hu', hb, propGet]

/-- **The default value is kept while the parent passes only undefined**
    (legacy.props.default-not-restored, second sentence). A prop that is not bound and is undefined at
    its initialization has the value `d` of its initializer, and still has it after any operations of
    the parent and the child, as long as the parent has not passed a value and the child has not
    assigned the prop. A value that is replaced by undefined before a flush and before a read has not
    been passed (`Gives`). -/
theorem default_kept (st : St) (j : Nat) (d : Val) (hb : (P.prop j).passed.isBind = false)
    (hi : initializer P j = some d) (hu : passedVal P st j = .undef) (ops : List Op)
    (hng : ¬ EverGives P (initProp P st j) ops j) (hna : ∀ v, Op.assign j v ∉ ops) :
    propVal P (steps P (initProp P st j) ops) j = d := by
  obtain ⟨hv, hf, _, _⟩ := initProp_unbound P st j d hb hi hu
  have hd := direct_false_of_unbound hb
  generalize initProp P st j = s at hv hf hng
  have hfresh : ∀ s : St, propVal P s j = d → fallbackValue s j = d →
      (cellStale P s false j = true → passedVal P s j = .undef) →
      (freshCell P s false j).val.1 = d := by
    intro s hv hf hs
    simp only [propVal, hd, Bool.false_eq_true, ite_false] at hv
    unfold freshCell
    split
    · rename_i h
      simp only [evalCell, jsSet_val, getter, Bool.false_eq_true, ite_false, propGet_fst, hs h, ite_true]
      exact hf
    · exact hv
  have key : ∀ (ops : List Op) (s : St), propVal P s j = d → fallbackValue s j = d →
      ¬ EverGives P s ops j → (∀ v, Op.assign j v ∉ ops) → propVal P (steps P s ops) j = d := by
    intro ops
    induction ops with
    | nil => intro s hv _ _ _; exact hv
    | cons op ops ih =>
      intro s hv hf hng hna
      have hg : Gives P s op j = false := by
        cases h : Gives P s op j
        · rfl
        · exact absurd ⟨[], op, ops, rfl, h⟩ hng
      refine ih (step P s op) ?_ ?_ ?_ (fun v h => hna v (by simp [h]))
      · have hpv : ∀ t : St, propVal P t j = (t.cells false j).val.1 := by
          intro t; simp [propVal, hd]
        have hrf : ∀ i, (i = j → cellStale P s false j = true → passedVal P s j = .undef) →
            propVal P (refresh P s i) j = d := by
          intro i h
          by_cases hij : i = j
          · subst hij
            rw [hpv]; simp only [refresh, and_self, ite_true]
            exact hfresh s hv hf (h rfl)
          · rw [hpv]; simp only [refresh, Ne.symm hij, and_false, ite_false]; rw [← hpv]; exact hv
        cases op with
        | write x path w => rw [hpv, step, (writeSrc_last P s x path w).2.1, ← hpv]; exact hv
        | assign i w =>
          have hij : j ≠ i := fun e => hna w (by simp [e])
          simp only [step, assignProp]
          split
          · rw [hpv, (setter_last P s i w).2.1, ← hpv]; exact hv
          · have := hrf i (fun e => absurd e.symm hij)
            rw [hpv] at this ⊢
            simp only [override, hij, and_false, ite_false]; exact this
        | mutate i path w =>
          have hr := hrf i (fun e hs => by
            subst e
            refine Decidable.byContradiction fun hne => ?_
            simp [Gives, hs, hne] at hg)
          simp only [step, mutateProp]
          split
          · exact hr
          · split
            · rw [hpv, (setter_last P _ i _).2.1]; rw [hpv] at hr; exact hr
            · by_cases hij : j = i
              · subst hij
                rw [hpv, override_val, jsSet_val]; rw [hpv] at hr; exact hr
              · rw [hpv] at hr ⊢
                simp only [override, hij, and_false, ite_false]; exact hr
        | read i =>
          have hr := hrf i (fun e hs => by
            subst e
            refine Decidable.byContradiction fun hne => ?_
            simp [Gives, hs, hne] at hg)
          rw [hpv] at hr ⊢; exact hr
        | flush =>
          have hun : passedVal P s j = .undef := by
            refine Decidable.byContradiction fun hne => ?_
            simp [Gives, hne] at hg
          rw [hpv, step, (flush_val P s false j).1]
          exact hfresh s hv hf (fun _ => hun)
      · rw [step_fallback, hg]; simpa using hf
      · rintro ⟨pre, o, post, rfl, h⟩
        exact hng ⟨op :: pre, o, post, rfl, h⟩
  exact key ops s hv hf hng hna

/-! ## The default value of a bound prop -/

/-- **Bound defaults, at the initialization of the prop** (legacy.props.bind-default). When a bound
    prop of a legacy child is undefined at its initialization and has an initializer with value `d`,
    the bound expression of the parent (`x`, or `x.k` where `x` holds an object) has the value `d`
    afterwards, and so has the prop; if the prop is not undefined or has no initializer, the parent is
    not changed. -/
theorem initProp_bound (st : St) (j x : Nat) (key : Option String)
    (hp : (P.prop j).passed = .bind x key) (hok : key = none ∨ (st.srcs x).1.isObj = true) :
    (∀ d, passedVal P st j = .undef → initializer P j = some d →
      passedVal P (initProp P st j) j = d ∧ propVal P (initProp P st j) j = d ∧
      (d ≠ .undef → (key = none ∨ P.parentImmutable = false) →
        (st.srcs x).2 < ((initProp P st j).srcs x).2)) ∧
    (passedVal P st j ≠ .undef ∨ initializer P j = none →
      (initProp P st j).srcs = st.srcs ∧ (initProp P st j).heap = st.heap) := by
  have hbind : (P.prop j).passed.isBind = true := by simp [hp, Passed.isBind]
  constructor
  · intro d hu hi
    have hu' : isUndefined O (Val.undef) = true := (isUndefined_iff _).mpr rfl
    have hs : (createLegacyProp O (passedVal P st j) (initializer P j) (P.prop j).passed.isBind) =
        { value := d, fallbackValue := d, evaluations := 1, setterCalls := [d] } := by
      simp [createLegacyProp, hu, hi, hu', hbind]
    have hsrcs : (initProp P st j).srcs = (setter P st j d).srcs ∧
        (initProp P st j).heap = (setter P st j d).heap := by
      unfold initializer at hs
      simp [initProp, hs]
    have hpass : passedVal P (initProp P st j) j = d := by
      have := setter_writes st j x key d hp hok
      unfold passedVal at this ⊢
      rw [hsrcs.1, hsrcs.2]; exact this
    have hget : ∀ c, (propGet O d c).1 = (if c = .undef then d else c) := propGet_fst d
    refine ⟨hpass, ?_, fun hd hk => ?_⟩
    · have hps : passedVal P (setter P st j d) j = d := setter_writes st j x key d hp hok
      have hcell : ((initProp P st j).cells false j).val.1 = d ∧
          ((initProp P st j).cells false j).fb = (propGet O d d).2 := by
        unfold initializer at hs
        constructor
        · simp only [initProp, hs, List.foldl_cons, List.foldl_nil, ite_true, Bool.false_eq_true,
            ite_false, hps, propGet_fst]
          split <;> simp_all
        · simp only [initProp, hs, List.foldl_cons, List.foldl_nil, ite_true, hps]
      unfold propVal
      split
      · simp only [getter, Bool.false_eq_true, ite_false, propGet_fst, hpass, hcell.2, propGet_snd]
        split <;> simp_all
      · exact hcell.1
    · rw [hsrcs.1]
      have hle := (setter_after P st j d).ver_le (.src x)
      simp only [ver] at hle
      have hne : ((setter P st j d).srcs x).2 ≠ (st.srcs x).2 := by
        unfold setter
        rw [hp]
        cases key with
        | none =>
          simp only [Option.toList, writeSrc, ite_true]
          rw [jsSet_ver_iff]
          apply not_equal_of_ne
          have : passedVal P st j = (st.srcs x).1 := by simp [passedVal, hp, Passed.val, getPath]
          rw [← this, hu]; exact hd
        | some k =>
          rcases hok with h | h
          · cases h
          · rcases hk with h' | h'
            · cases h'
            · obtain ⟨a, ha⟩ := (isObj_iff _).mp h
              simp only [Option.toList]
              exact mutation_invalidates st x k [] d h' (by simp [ha, holder])
      omega
  · intro h
    have hs : (createLegacyProp O (passedVal P st j) (initializer P j)
        (P.prop j).passed.isBind).setterCalls = [] := by
      unfold createLegacyProp
      rcases h with h | h
      · simp [(isUndefined_false_iff _).mpr h]
      · rw [h]; cases isUndefined O (passedVal P st j) <;> rfl
    unfold initializer at hs
    simp [initProp, hs]

theorem initProp_after_srcs (st : St) (j y : Nat) : (st.srcs y).2 ≤ ((initProp P st j).srcs y).2 := by
  have key : ∀ (L : List Val) (s : St), (s.srcs y).2 ≤ ((L.foldl (fun s w => setter P s j w) s).srcs y).2 := by
    intro L
    induction L with
    | nil => intro s; exact Nat.le_refl _
    | cons w L ih =>
      intro s
      exact Nat.le_trans ((setter_after P s j w).ver_le (.src y)) (ih (setter P s j w))
  exact key _ st

theorem initState_mono (y : Nat) (n : Nat) : ∀ m, ((initState P n).srcs y).2 ≤ ((initState P (n + m)).srcs y).2
  | 0 => Nat.le_refl _
  | m + 1 => by
    show _ ≤ ((initState P ((n + m) + 1)).srcs y).2
    rw [initState_succ]
    exact Nat.le_trans (initState_mono y n m) (initProp_after_srcs P _ _ y)

theorem creates_data : ∀ (L : List Nat) (st : St), (L.foldl (create P) st).srcs = st.srcs ∧
    ∀ i, i ∉ L → (L.foldl (create P) st).last i = st.last i
  | [], st => ⟨rfl, fun _ _ => rfl⟩
  | i :: L, st => by
    obtain ⟨h1, h2⟩ := creates_data L (create P st i)
    have h3 : (create P st i).srcs = st.srcs ∧ ∀ k, k ≠ i → (create P st i).last k = st.last k := by
      unfold create
      split
      · exact ⟨rfl, fun _ _ => rfl⟩
      · split
        · exact ⟨rfl, fun _ _ => rfl⟩
        · exact ⟨rfl, fun k hk => by simp [runEntry, settle, hk]⟩
    refine ⟨h1.trans h3.1, fun k hk => ?_⟩
    simp only [List.mem_cons, not_or] at hk
    exact (h2 k hk.2).trans (h3.2 k hk.1)

/-- When the props of the child are initialized, each entry has not run yet or has last run with the versions that the
    bindings had before any prop of the child was initialized. -/
theorem before_last (i : Nat) (n : Nat) :
    (initState P n).last i = none ∨
      ∃ f, (initState P n).last i = some f ∧ ∀ y, f (.src y) = ((initState P 0).srcs y).2 := by
  have h0 : ∀ (L : List Nat) (st : St), (st.last i = none ∨ ∃ f, st.last i = some f ∧
      ∀ y, f (.src y) = (st.srcs y).2) → ((L.foldl (create P) st).last i = none ∨
        ∃ f, (L.foldl (create P) st).last i = some f ∧
          ∀ y, f (.src y) = ((L.foldl (create P) st).srcs y).2) := by
    intro L
    induction L with
    | nil => intro st h; exact h
    | cons a L ih =>
      intro st h
      apply ih
      unfold create
      split
      · exact h
      · split
        · exact h
        · by_cases hia : i = a
          · subst hia
            exact .inr ⟨ver (settle P st), by simp [runEntry], fun y => rfl⟩
          · simpa [runEntry, settle, hia] using h
  have h1 : ∀ n, (initState P n).last i = (initState P 0).last i := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [initState_succ, ← ih]
      simp only [initProp, (setters_last P n _ _).1]
  rw [h1 n]
  exact h0 _ (start P) (.inl rfl)

/-- **Bound defaults, over the whole of `mount`** (legacy.props.bind-default). Let prop `j` of a legacy
    child be bound with `bind:p={x}` or `bind:p={x.k}` (in a parent that is not immutable, `x`
    holding an object), be undefined when it is initialized, and have an initializer whose value `d` is
    not undefined. Then `d` is written to the bound expression, and every entry of the parent that
    was created before the child and reads `x` (which has run with the old value) runs again in the
    flush of `mount`, with the values that the parent has then. -/
theorem mount_bind_default (j x : Nat) (hj : j < P.props.length) (key : Option String) (d : Val)
    (hp : (P.prop j).passed = .bind x key)
    (hok : key = none ∨ (P.parentImmutable = false ∧ ((initState P j).srcs x).1.isObj = true))
    (hu : passedVal P (initState P j) j = .undef) (hi : initializer P j = some d) (hd : d ≠ .undef) :
    passedVal P (initState P (j + 1)) j = d ∧
    ∀ i e, i < P.before.length → P.entries[i]? = some e → e.readsSrc x →
      Ev.run i (vals P (mount P) e) ∈ (mount P).log := by
  have hok' : key = none ∨ ((initState P j).srcs x).1.isObj = true := hok.imp id (·.2)
  obtain ⟨h1, _, h3⟩ := (initProp_bound P (initState P j) j x key hp hok').1 d hu hi
  rw [← initState_succ] at h1 h3
  refine ⟨h1, fun i e hib he hr => ?_⟩
  have hlt := h3 hd (hok.imp id (·.1))
  generalize hs : ((List.range P.after.length).map (P.before.length + ·)).foldl (create P)
    (initState P P.props.length) = s
  have hm : mount P = flush P s := by rw [← hs]; rfl
  obtain ⟨hsame, hlast⟩ := creates_data P ((List.range P.after.length).map (P.before.length + ·))
    (initState P P.props.length)
  rw [hs] at hsame hlast
  have hl : s.last i = (initState P P.props.length).last i := hlast i (by
    simp only [List.mem_map, not_exists, not_and]
    intro a _ h; omega)
  rw [hm, flush_log]
  apply List.mem_append_right
  show Runs P s i e
  rw [runs_iff_stale P s i e he]
  have hver : ((initState P 0).srcs x).2 < (s.srcs x).2 := by
    rw [hsame]
    have a := initState_mono P x 0 j
    have b := initState_mono P x (j + 1) (P.props.length - (j + 1))
    have c : j + 1 + (P.props.length - (j + 1)) = P.props.length := by omega
    rw [c] at b
    rw [Nat.zero_add] at a
    omega
  unfold stale
  have hl' : (settle P s).last i = s.last i := rfl
  rw [hl', hl]
  rcases before_last P i P.props.length with h | ⟨f, h, hf⟩
  · rw [h]
  · rw [h]
    simp only [List.any_eq_true, bne_iff_ne, ne_eq]
    refine ⟨.src x, sig_of_readsSrc hr, ?_⟩
    rw [srcs_ver_flush, hf]; omega

end

end SvelteLegacy.Pkg91AnnexBLegacy07
