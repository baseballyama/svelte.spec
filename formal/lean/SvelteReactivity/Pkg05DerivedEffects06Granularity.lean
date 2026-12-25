/-
  Annex D.1, package 05-derived-effects-06: an effect depends on each individual source that it
  reads (req effect.deps.granularity), on the machine with state proxies (`StateExt`,
  sec-annex-d-lean-state-ext).

  * `variable_deps`, `property_deps`, `first_read_deps`: the dependencies of a run that reads a state
    variable, and of a run that reads a property of the proxy that the variable holds.
  * `writes_elsewhere`: a program outside reactions that writes none of the sources that the run
    read does not schedule the effect; `variable_not_scheduled` and `property_scheduled` apply
    it to assignments of primitives to properties of the proxy (for every other assignment and for
    `delete`, see `variable_any_write` in `Pkg05DerivedEffects06Elsewhere.lean`).
  * `value_change_runs`, `new_object_runs`: a derived whose value is another object is a change.

  Clause references: sec-get, sec-stateproxyget, sec-stateproxyset, sec-markreactions,
  sec-setderivedvalue, sec-state-variables.
-/
import SvelteReactivity.StateExtReach
import SvelteReactivity.StateExtWF
import SvelteReactivity.StateExtWrite
import SvelteReactivity.Pkg05DerivedEffects06Rounds

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P]

/-! ### What a run depends on -/

/-- The value that Get of a source gives in the memory `h`: the value of the machine, or the
  initial value of a source that has not been written (sec-createsource, sec-get). -/
def readSrc (h : H P) (σ : Nat → SV P) (s : Nat) : XJ P := decode (M.resolve h s (σ s))

/-- The function of an effect that reads the state variable whose source is `x` and nothing else,
  for example `$effect(() => { obj; })` (sec-state-variables). -/
def readsVar (x : Nat) : M P Unit := M.bind (getVar x) (fun _ => M.pure ())

/-- The function of an effect that reads the property `key` of the value of the state variable
  whose source is `x`: `$effect(() => { obj.key; })` (sec-stateproxyget). -/
def readsProp (E : Env P) (x : Nat) (key : PKey) : M P Unit :=
  M.bind (getVar x) (fun v => M.bind (vGet E v key) (fun _ => M.pure ()))

theorem getVar_exec (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (x : Nat)
    (hu : h.untrack = false) (ho : x ∉ h.owned) :
    (getVar x h).exec eq σ = (.ok (readSrc h σ x) h, [.get x], σ) := by
  simp [getVar, bind, pure, M.bind, M.getS, hu, ho, Prg.bind, Prg.exec, M.pure, readSrc]

variable {g : Graph (SV P)}

/-- **Reading a variable that holds a state proxy depends only on the variable**
  (req effect.deps.granularity, second sentence). Whatever the value of the variable, a proxy or
  not, the run records one dependency, the source of the variable. -/
theorem variable_deps (hv : g.variant = .spec) (e : Nat) (k : RK) (x : Nat) (hge : g.eff e = react k (readsVar x))
    (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) :
    sigs ((runEff g e st).effDeps e) = [.src x] := by
  rw [react_run_deps g hv e k _ hge st h hm]
  have h1 := getVar_exec g.srcEquals st.src.val (startRun k h) x rfl (by simp [startRun])
  have : ((readsVar x (startRun k h)).exec g.srcEquals st.src.val).2.1 = [.get x] := by
    unfold readsVar M.bind
    rw [Prg.exec_bind, h1]
    rfl
  rw [this]; rfl

theorem readsProp_exec (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (x : Nat) (key : PKey)
    (hu : h.untrack = false) (ho : x ∉ h.owned) {i : Nat} (hx : proxyOf E (readSrc h σ x) = some i) :
    Prg.Act.tracked ((readsProp E x key h).exec eq σ).2.1 =
      x :: Prg.Act.tracked ((pget E i key h).exec eq σ).2.1 := by
  have h1 := getVar_exec eq σ h x hu ho
  have hg : vGet E (readSrc h σ x) key = pget E i key := by unfold vGet; rw [hx]
  unfold readsProp M.bind
  rw [Prg.exec_bind, h1]
  dsimp only
  rw [hg]
  simp only [List.singleton_append, Prg.Act.tracked]
  refine congrArg (x :: ·) ?_
  rw [Prg.exec_bind]
  generalize (pget E i key h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res <;> simp [M.pure, Prg.exec]

/-- **Reading a property depends on that property** (req effect.deps.granularity, second sentence).
  When the variable holds a state proxy (or a user Proxy over one) and the property has the source
  `s`, a run that reads `variable.key` records two dependencies, the source of the variable and
  that of the property, and no other property. -/
theorem property_deps (E : Env P) (hv : g.variant = .spec) (e : Nat) (k : RK) (x : Nat) (key : PKey)
    (hge : g.eff e = react k (readsProp E x key)) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h)
    {i : Nat} (hx : proxyOf E (readSrc h st.src.val x) = some i) {r : PR P} (hr : prxAt h i = some r) {s : Nat}
    (hs : srcOf r.sources key = some s) (hsx : s ≠ x) :
    sigs ((runEff g e st).effDeps e) = [.src x, .src s] := by
  rw [react_run_deps g hv e k _ hge st h hm,
    readsProp_exec E g.srcEquals st.src.val (startRun k h) x key rfl (by simp [startRun]) (i := i) hx,
    pget_src E g.srcEquals st.src.val (startRun k h) i r key s hr hs rfl (by simp [startRun])]
  have : ¬ (Sig.src s = Sig.src x) := fun h => hsx (by cases h; rfl)
  simp [Prg.Act.tracked, addSigs, this]

/-- The same for the first read of an own data property whose value is a primitive: the read
  creates the source of the property (step 3 of sec-stateproxyget, state.proxy.lazy-sources), and
  the run depends on it. -/
theorem first_read_deps (E : Env P) (hT : TLaws E.T) (hv : g.variant = .spec) (e : Nat) (k : RK) (x : Nat) (key : PKey)
    (hge : g.eff e = react k (readsProp E x key)) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h)
    (hf : Fresh h st.src.val) (hxn : x < h.nsrc)
    {i : Nat} (hx : proxyOf E (readSrc h st.src.val x) = some i) {r : PR P} (hr : prxAt h i = some r)
    (hs : srcOf r.sources key = none) {p : P} {en co : Bool}
    (hd : tGop E h.objs r.target key = some (.data (.prim p) true en co)) (hown : r.born ≠ h.run + 1) :
    sigs ((runEff g e st).effDeps e) = [.src x, .src h.nsrc] := by
  have hf' := hf.startRun k
  have hown' : ownAs (startRun k h) r.born = false := by simp [ownAs, startRun, hown]
  have hx' := tHas_of_gop E hT h r.target key _ hd
  have htr : tracked E h.objs r.target key = true := by simp [tracked, hd]
  have hrs : (startRun k h).prx[i]? = some r := hr
  have hno : (startRun k h).nsrc ∉ (startRun k h).owned := hf'.next.2.2
  have hu : (startRun k h).untrack = false := rfl
  have hd' : tGop E (startRun k h).objs r.target key = some (.data (.prim p) true en co) := hd
  have hx'' : tHas E (startRun k h).objs r.target key = true := hx'
  have htr' : tracked E (startRun k h).objs r.target key = true := htr
  have hget : Prg.Act.tracked ((pget E i key (startRun k h)).exec g.srcEquals st.src.val).2.1 = [(startRun k h).nsrc] := by
    simp [pget, hs, hx'', htr', initial, tGet, hd', proxifyO, isStateProxy, kindOf, createProp, pure, bind, M.bind,
      M.newSrc, addSource, M.getS, hu, hno, Prg.bind, Prg.exec, M.pure, Prg.Act.tracked, prxAt, hrs, hown']
  rw [react_run_deps g hv e k _ hge st h hm,
    readsProp_exec E g.srcEquals st.src.val (startRun k h) x key rfl (by simp [startRun]) (i := i) hx, hget]
  have : ¬ (Sig.src (startRun k h).nsrc = Sig.src x) := fun h' => by
    have : (startRun k h).nsrc = x := by cases h'; rfl
    have h2 : (startRun k h).nsrc = h.nsrc := rfl
    omega
  simp [addSigs, this]
  rfl

/-! ### What a write reaches -/

theorem topRun_keeps {α : Type} (fin : α → Eff (SV P)) (e : Nat) (S : List Nat) :
    ∀ (p : Prg (SV P) α) (st : St (SV P)), sigs (st.effDeps e) = S.map Sig.src →
      (∀ i ∈ Prg.Act.written (p.exec g.srcEquals st.src.val).2.1, i ∉ S) →
      ∃ st', topRun g (p.toEff fin) st = topRun g (fin (p.exec g.srcEquals st.src.val).1) st' ∧
        sigs (st'.effDeps e) = S.map Sig.src ∧ st'.effStatus e = st.effStatus e ∧
        (e ∈ st'.sched → e ∈ st.sched)
  | .ret a, st, hd, _ => ⟨st, rfl, hd, rfl, id⟩
  | .get t k, st, hd, hw => by
    obtain ⟨st', h1, h2, h3, h4⟩ := topRun_keeps fin e S (k (st.src.val t)) { st with ds := (get g st.src (.src t) st.ds).1 } hd
      (fun i hi => hw i (by simpa [Prg.exec, Prg.Act.written] using hi))
    exact ⟨st', by simp only [Prg.toEff, topRun]; exact h1, h2, h3, h4⟩
  | .peek t k, st, hd, hw => by
    obtain ⟨st', h1, h2, h3, h4⟩ := topRun_keeps fin e S (k (st.src.val t)) { st with ds := (get g st.src (.src t) st.ds).1 } hd
      (fun i hi => hw i (by simpa [Prg.exec, Prg.Act.written] using hi))
    exact ⟨st', by simp only [Prg.toEff, topRun]; exact h1, h2, h3, h4⟩
  | .set t v k, st, hd, hw => by
    have ht : t ∉ S := hw t (by simp [Prg.exec, Prg.Act.written])
    have hnd : ¬ EffDependsOn st (.src t) e := by
      rintro ⟨d, hdm, h | ⟨j, h, _⟩⟩
      · have : Sig.src t ∈ S.map Sig.src := by rw [← hd, ← h]; exact List.mem_map_of_mem hdm
        obtain ⟨u, hu, he⟩ := List.mem_map.mp this
        cases he; exact ht hu
      · have : Sig.der j ∈ S.map Sig.src := by rw [← hd, ← h]; exact List.mem_map_of_mem hdm
        obtain ⟨u, _, he⟩ := List.mem_map.mp this
        cases he
    obtain ⟨_, hk⟩ := propagation_exact (g := g) st t v
    obtain ⟨k1, k2⟩ := hk e hnd
    have hdeps : (set g st t v).effDeps = st.effDeps := (set_life g st t v).2.2.2.2.2.2.2.2
    have hval := set_src_val_eq g st t v
    obtain ⟨st', h1, h2, h3, h4⟩ := topRun_keeps fin e S k (set g st t v) (by rw [hdeps]; exact hd)
      (fun i hi => hw i (by
        rw [hval] at hi
        simp only [Prg.exec, Prg.Act.written, List.mem_cons]
        exact .inr hi))
    refine ⟨st', ?_, h2, h3.trans k1, fun h => k2 (h4 h)⟩
    simp only [Prg.toEff, topRun]
    rw [h1, hval]
    rfl

/-- **An effect depends on each individual source that it reads** (req effect.deps.granularity,
  first sentence; sec-markreactions). Let the dependencies that the last run of `e` recorded be the
  sources `S`. A program outside reactions (an event handler) that writes none of them, and does not
  write the memory cell as a source, leaves the effect as it was: neither its status nor its
  place in the schedule changes. `proxy_write_reruns` and `top_write_schedules` give the converse: a
  program that changes one of them schedules the effect. -/
theorem writes_elsewhere (e : Nat) (S : List Nat) (hcell : cell ∉ S) (body : M P Unit) (st : St (SV P)) (h : H P)
    (hm : st.src.val cell = .mem h) (hd : sigs (st.effDeps e) = S.map Sig.src)
    (hw : ∀ i ∈ Prg.Act.written ((body (endRun h)).exec g.srcEquals st.src.val).2.1, i ∉ S) :
    (topRun g (top body) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top body) st).sched → e ∈ st.sched) := by
  simp only [top, topRun]
  have : (get g st.src (.src cell) st.ds).2 = .mem h := hm
  rw [this]
  obtain ⟨st', h1, h2, h3, h4⟩ := topRun_keeps (g := g) finish e S (body (endRun h))
    { st with ds := (get g st.src (.src cell) st.ds).1 } hd hw
  have hfin : ∀ w : SV P, (set g st' cell w).effStatus e = st'.effStatus e ∧
      (e ∈ (set g st' cell w).sched → e ∈ st'.sched) := by
    intro w
    refine (propagation_exact (g := g) st' cell w).2 e ?_
    rintro ⟨d, hdm, h | ⟨j, h, _⟩⟩
    · have : Sig.src cell ∈ S.map Sig.src := by rw [← h2, ← h]; exact List.mem_map_of_mem hdm
      obtain ⟨u, hu, he⟩ := List.mem_map.mp this
      cases he; exact hcell hu
    · have : Sig.der j ∈ S.map Sig.src := by rw [← h2, ← h]; exact List.mem_map_of_mem hdm
      obtain ⟨u, _, he⟩ := List.mem_map.mp this
      cases he
  show (topRun g ((body (endRun h)).toEff finish) { st with ds := (get g st.src (.src cell) st.ds).1 }).effStatus e = _ ∧ _
  rw [h1]
  cases ((body (endRun h)).exec g.srcEquals st.src.val).1 with
  | ok _ h' => exact ⟨(hfin _).1.trans h3, fun hh => h4 ((hfin _).2 hh)⟩
  | err _ h' => exact ⟨(hfin _).1.trans h3, fun hh => h4 ((hfin _).2 hh)⟩

/-- Assigning a primitive to a property that has a source `s` and exists (its value is not
  `~missing~`), whose target property is not an accessor, writes `s` and no other source (steps 6.b
  and 7 of sec-stateproxyset). -/
theorem pset_written (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P) (i : Nat) (r : PR P)
    (key : PKey) (p : P) (s : Nat) (hr : prxAt h i = some r) (hs : srcOf r.sources key = some s)
    (hk : ¬ (r.isArray = true ∧ key = PKey.length)) (hrx : h.rx = none ∨ h.rx = some .effect)
    (hex : M.resolve h s (σ s) ≠ .missing) (hacc : ∀ a b c d, tGop E h.objs r.target key ≠ some (.acc a b c d)) :
    ∀ t ∈ Prg.Act.written ((pset E i key (.prim p) h).exec eq σ).2.1, t = s := by
  have key1 : ∀ (tg : Option (Desc P)), tGop E h.objs r.target key = tg → (∀ a b c d, tg ≠ some (.acc a b c d)) →
      ∀ t ∈ Prg.Act.written ((pset E i key (.prim p) h).exec eq σ).2.1, t = s := by
    intro tg ht hacc t hmem
    have hc := checkMutation_ok h r.version hrx
    simp only [pset, hr, hk, bind, pure, M.bind, hc, Prg.bind, M.getH, psetTail, hs, M.peekS, proxify, proxifyO,
      isStateProxy, kindOf, M.pure, M.setS, Prg.exec, Prg.Act.written, ↓reduceIte, Bool.false_eq_true] at hmem
    split at hmem
    · cases tg with
      | none => simp_all [Prg.bind, M.pure, Prg.exec, Prg.Act.written]
      | some d =>
        cases d with
        | acc a b c d => exact absurd rfl (hacc a b c d)
        | data v w en co => simp_all [Prg.bind, M.pure, Prg.exec, Prg.Act.written]
    · cases tg with
      | none => simp_all [Prg.bind, M.pure, Prg.exec, Prg.Act.written]
      | some d =>
        cases d with
        | acc a b c d => exact absurd rfl (hacc a b c d)
        | data v w en co => simp_all [Prg.bind, M.pure, Prg.exec, Prg.Act.written]
  exact key1 _ rfl hacc

/-! ### The sources of the properties -/

theorem srcOf_mem : ∀ (l : List (PKey × Nat)) (k : PKey) (s : Nat), srcOf l k = some s → (k, s) ∈ l
  | [], _, _, h => by cases h
  | (k', t) :: l, k, s, h => by
    unfold srcOf at h
    split at h
    · rename_i hk; cases h; subst hk; simp
    · exact List.mem_cons_of_mem _ (srcOf_mem l k s h)

/-- Two properties of a proxy have different sources (sec-state-proxy-records). -/
theorem srcOf_ne : ∀ (l : List (PKey × Nat)), (l.map (·.2)).Nodup → ∀ (k k' : PKey) (s t : Nat), k ≠ k' →
    srcOf l k = some s → srcOf l k' = some t → s ≠ t
  | [], _, _, _, _, _, _, h, _ => by cases h
  | (k0, u) :: l, hn, k, k', s, t, hne, h, h' => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    unfold srcOf at h h'
    split at h
    · rename_i hk
      cases h
      split at h'
      · rename_i hk'; exact absurd (hk.symm.trans hk') hne
      · intro he; subst he; exact hn.1 _ (srcOf_mem l k' _ h') rfl
    · split at h'
      · cases h'
        intro he; subst he; exact hn.1 _ (srcOf_mem l k _ h) rfl
      · exact srcOf_ne l hn.2 k k' s t hne h h'

theorem nodup_srcs : ∀ (l : List (PR P)) (i : Nat) (r : PR P), (allSrcs l).Nodup → l[i]? = some r →
    (r.sources.map (·.2)).Nodup
  | [], _, _, _, h => by simp at h
  | a :: l, 0, r, hn, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold allSrcs at hn
    exact (List.nodup_cons.mp (List.nodup_append.mp hn).1).2
  | a :: l, i + 1, r, hn, h => by
    unfold allSrcs at hn
    exact nodup_srcs l i r (List.nodup_append.mp hn).2.1 (by simpa using h)

/-- The sources of the proxies are distinct from the source of a state variable `x`, which is not
  the source of a property or a [[Version]] (sec-state-variables). -/
def IsVar (h : H P) (x : Nat) : Prop := x ≠ cell ∧ x < h.nsrc ∧ x ∉ allSrcs h.prx

/-- **A write to a property does not reach an effect that read only the variable**
  (req effect.deps.granularity, second sentence). The effect `e` depends on the state variable `x`
  only (`variable_deps`). Assigning a primitive to any property of any proxy, in particular the
  proxy that the variable holds, a property that has a source or a new one, changes neither the
  status of `e` nor its place in the schedule, so the next flush does not run it for this write. -/
theorem variable_not_scheduled (E : Env P) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    (hf : Fresh h st.src.val) (hw : WF E h) {e x : Nat} (hx : IsVar h x) (hd : sigs (st.effDeps e) = [.src x])
    {i : Nat} {r : PR P} (hr : prxAt h i = some r) (key : PKey) (p : P) (hk : ¬ (r.isArray = true ∧ key = PKey.length))
    (hcase : (∃ s, srcOf r.sources key = some s ∧ M.resolve h s (st.src.val s) ≠ .missing ∧
        ∀ a b c d, tGop E h.objs r.target key ≠ some (.acc a b c d)) ∨
      (srcOf r.sources key = none ∧ tGop E h.objs r.target key = none ∧
        inhIgnored E h.objs r.target key = false ∧ ∀ n, key ≠ .idx n)) :
    (topRun g (top (pset E i key (.prim p))) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (pset E i key (.prim p))) st).sched → e ∈ st.sched) := by
  have hmem := allSrcs_mem (show h.prx[i]? = some r from hr)
  refine writes_elsewhere e [x] (by simpa using Ne.symm hx.1) _ st h hm hd (fun t ht => ?_)
  rcases hcase with ⟨s, hs, hex, hacc⟩ | ⟨hs, hno, hig, hidx⟩
  · have := pset_written E g.srcEquals st.src.val (endRun h) i r key p s hr hs hk (.inl rfl) hex hacc t ht
    subst this
    intro he
    have : t = x := by simpa using he
    subst this
    exact hx.2.2 (hmem.2 _ (srcOf_mem _ _ _ hs))
  · have h1 := pset_inherited_creates_fresh E g.srcEquals st.src.val (endRun h) i r key p hf.endRun
      ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩ hr hs hk hno hig (.inl rfl) hidx
    rw [h1] at ht
    intro he
    have : t = x := by simpa using he
    subst this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht
    · have : t = h.nsrc := ht
      have := hx.2.1
      omega
    · exact hx.2.2 (ht ▸ hmem.1)

/-- **A write to a property reaches the effects that read it, and not those that read another
  property** (req effect.deps.granularity, second sentence). The effect `e` read the variable `x` and
  the property `key` of the proxy, whose source is `s` (`property_deps`, `first_read_deps`). In every
  state of the extended system:

  * assigning a primitive to another property `key'` leaves `e` as it was;
  * assigning a different primitive to `key` schedules `e`. -/
theorem property_scheduled (E : Env P) (hgr : g.Acyclic) (hrm : g.Std) {st : St (SV P)} (hsr : SReach g st)
    {h : H P} (hm : st.src.val cell = .mem h) (hw : WF E h) {e x : Nat} (he : e < g.nEff) (hl : st.live e = true)
    (hh : e ∉ st.held) (hx : IsVar h x) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {key : PKey} {s : Nat}
    (hs : srcOf r.sources key = some s) (hd : sigs (st.effDeps e) = [.src x, .src s]) :
    (∀ (key' : PKey) (t : Nat) (p : P), key' ≠ key → srcOf r.sources key' = some t →
      M.resolve h t (st.src.val t) ≠ .missing → (∀ a b c d, tGop E h.objs r.target key' ≠ some (.acc a b c d)) →
      ¬ (r.isArray = true ∧ key' = PKey.length) →
      (topRun g (top (pset E i key' (.prim p))) st).effStatus e = st.effStatus e ∧
      (e ∈ (topRun g (top (pset E i key' (.prim p))) st).sched → e ∈ st.sched)) ∧
    (∀ p : P, ¬ (r.isArray = true ∧ key = PKey.length) → g.srcEquals s (.js (.prim p)) (st.src.val s) = false →
      (st.src.val s = .unset → M.initOf h.inits s ≠ .js (.prim p)) →
      e ∈ (topRun g (top (pset E i key (.prim p))) st).sched) := by
  have hmem := allSrcs_mem (show h.prx[i]? = some r from hr)
  have hsm := hmem.2 _ (srcOf_mem _ _ _ hs)
  have hsr' := hw.srcs s hsm
  constructor
  · intro key' t p hne ht hex hacc hk
    have hst := srcOf_ne _ (nodup_srcs _ i r hw.nodup hr) key' key t s hne ht hs
    refine writes_elsewhere e [x, s] ?_ _ st h hm hd (fun u hu => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hx.1, fun h => by have h0 : (cell : Nat) = 0 := rfl; omega⟩
    · have := pset_written E g.srcEquals st.src.val (endRun h) i r key' p t hr ht hk (.inl rfl) hex hacc u hu
      subst this
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hx.2.2 (h ▸ hmem.2 _ (srcOf_mem _ _ _ ht)), hst⟩
  · intro p hk hne hun
    refine proxy_write_reruns E hgr hrm hsr hm i r key p s e hr hs hk hsr'.2 hne hun he hl hh ?_
    have : Sig.src s ∈ sigs (st.effDeps e) := by rw [hd]; simp
    obtain ⟨d, hdm, hds⟩ := List.mem_map.mp this
    exact ⟨d, hdm, hds⟩

/-! ### Deriveds -/

section derived
variable {V : Type} [Inhabited V] [DecidableEq V] (g : Graph V)

/-- A dependency on a derived changes when the derived evaluates to a value that is not the one that
  the run read (sec-setderivedvalue): in every flush that settles, an effect whose last run read
  the value `d.val` of a signal runs again, or is destroyed, if the value of the signal at the end
  of the flush is another one. (`held`: no earlier flush ended with an exception and left effects
  that wait for the next visit, step 3.b of sec-flushbatch.) -/
theorem value_change_runs (hgr : g.Acyclic) (hrm : g.Std) (n k : Nat) {st s : St V} (hr : Reach g st) (hh : st.held = [])
    {Q : St _ → List Nat} (h : flush g Q n k st = .ok s) {e : Nat} (hl : st.live e = true) (hf : e ∉ st.failed) {d : Dep V}
    (hd : d ∈ st.effDeps e) (hv : trueVal g s.src d.sig ≠ d.val) :
    ∃ L, s.ev = st.ev ++ L ∧ Touched e L := by
  have hi := reach_inv g hgr hrm hr
  unfold flush at h
  cases hs : flushLoop g Q k n (flushStart st) with
  | ok s' =>
    rw [hs] at h
    cases h
    obtain ⟨L, h1, h2⟩ := scheduled_runs_later g Q hgr hrm k n (st := flushStart st) (InvF.start g hi) rfl
      (fun _ _ => hh) hs
    obtain ⟨_, _, h3⟩ := h2 e hl
    refine ⟨L, h1, Classical.byContradiction fun ht => hv ?_⟩
    exact ((h3 hf ht).2 d hd).2.symm
  | depthExceeded s' => rw [hs] at h; cases h
  | error s' => rw [hs] at h; cases h

end derived

/-- **A derived that evaluates to a new object is a change** (req effect.deps.granularity, third
  sentence; derived.equality). An object is its identity (`XJ.ho i`, an entry of the memory;
  `XJ.ext a`, an object from outside; `XJ.prx i`, a state proxy): if the derived `j` that the
  last run of `e` read had an object as its value and evaluates to another object at the end of the
  flush, `e` runs in that flush (unless it is destroyed), whatever the two objects contain. -/
theorem new_object_runs (hgr : g.Acyclic) (hrm : g.Std) (n k : Nat) {st s : St (SV P)} (hr : Reach g st) (hh : st.held = [])
    {Q : St _ → List Nat} (h : flush g Q n k st = .ok s) {e : Nat} (hl : st.live e = true) (hf : e ∉ st.failed) {d : Dep (SV P)}
    (hd : d ∈ st.effDeps e) {j a b : Nat} (hs : d.sig = .der j) (hold : d.val = .js (.ho a))
    (hnew : trueVal g s.src (.der j) = .js (.ho b)) (hab : a ≠ b) :
    ∃ L, s.ev = st.ev ++ L ∧ Touched e L :=
  value_change_runs g hgr hrm n k hr hh h hl hf hd (by
    rw [hs, hnew, hold]; intro h; cases h; exact hab rfl)

end SvelteReactivity.Pkg05DerivedEffects06
