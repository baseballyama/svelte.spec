/-
  Annex D.1, package 04-state-08: the cases beside the main one of the requirements.

  * `untracked_get`, `untracked_none`: a property that is not tracked (sec-istrackedownproperty) is read without a source, and a reaction that only reads it depends on nothing.
  * `get_depends_at`, `has_depends_at`, `keys_depends_at` (req state.proxy.get-tracking, get-missing, has, ownkeys): the read is anywhere in the reaction, after any other steps.
  * `set_reruns_setter` (req state.proxy.set-notify, get-missing): the assignment of a property that the target has as an accessor with a setter, and that has a source.
  * `set_non_writable_defined` (req state.proxy.set-non-writable): a non-writable property that has a source is assigned like any other.
  * `descriptor_readded`, `descriptor_closed` (req state.proxy.descriptor): a property of the target that was deleted and added again; a target that is not extensible.
  * `delete_not_extensible` (req state.proxy.delete, delete-non-configurable): every own property of a target that is not extensible.

  Clause references: sec-istrackedownproperty, sec-stateproxyget, sec-stateproxyset, sec-stateproxyhas, sec-stateproxygetownproperty, sec-stateproxydelete, sec-get, sec-markreactions.
-/
import SvelteReactivity.Pkg04State08Length

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Ev EnvStays Stays StaysAt Done prm_stays)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool} {g : Graph (SV P)}

/-! ### Reads that are not tracked -/

/-- A data property that is not tracked (sec-istrackedownproperty): the target has it as non-writable, or only inherits it. -/
def Fixed (E : Env P) (h : H P) (r : PR P) (k : PKey) (v : XJ P) : Prop :=
  (∃ e c, tGop E h.objs r.target k = some (.data v false e c)) ∨ (tGop E h.objs r.target k = none ∧ ∃ w e c, tInh E h.objs r.target k = some (.data v w e c))

/-- **Such a property without a source is read from the target, and no source is read** (step 6 of sec-stateproxyget): the value `v`. -/
theorem untracked_get {h : H P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hs : srcOf r.sources k = none)
    (hh : tHas E h.objs r.target k = true) {v : XJ P} (hv : Fixed E h r k v) (σ : Nat → SV P) : Reads eq (vGet E o k) h σ v h [] := by
  rw [vGet_eq ho]
  refine .ret ?_ σ
  rcases hv with ⟨e, c, hg⟩ | ⟨hg, w, e, c, hi⟩
  · simp [pget, hr, hs, hh, tracked, hg, tGet, M.pure]
  · simp [pget, hr, hs, hh, tracked, hg, hi, tGet, M.pure]

/-! ### A read anywhere in a reaction -/

/-- A run whose function performs `m0`, whatever it does, and then `m`, which reads the source `s` with a Get, makes the effect a reader of `s`. -/
theorem run_reader_at (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {e : Nat} {kd : RK} {α β : Type} {m0 : M P β} {m : β → M P α}
    {f : β → α → M P Unit} (hge : g.eff e = react kd (M.bind m0 (fun b => M.bind (m b) (f b)))) (hf : ∀ b a, Ev StaysAt (f b a)) {st : St (SV P)} {h : H P} (hm : st.src.val cell = .mem h)
    {b : β} {h1 : H P} {A0 : List (Prg.Act (SV P))} {σ1 : Nat → SV P} (h0 : (m0 (startRun kd h)).exec g.srcEquals st.src.val = (.ok b h1, A0, σ1))
    {i : Nat} {q : Option PKey} {s : Nat} {res : Res P α} {A : List (Prg.Act (SV P))} (hr : (m b h1).exec g.srcEquals σ1 = (res, A, σ1))
    (hs : s ∈ Prg.Act.tracked A) {r : PR P} (hr1 : prxAt res.mem i = some r) (hq : srcAt r q = some s) : Reader (runEff g e st) e i q s := by
  have hd := react_run_deps g hv e kd _ hge st h hm
  have hmem := runEff_mem hc hge hm
  rw [bind_ok h0] at hd hmem
  cases res with
  | ok a h2 =>
    rw [bind_ok hr] at hd hmem
    simp only [tracked_append] at hd
    have hst : Stays h2 (((f b a h2).exec g.srcEquals σ1).1.mem) := Prg.All.exec g.srcEquals σ1 _ (hf b a h2)
    obtain ⟨r', c1, c2⟩ := srcAt_stays hst hr1 hq
    exact ⟨by rw [hd]; exact Pkg04State06.mem_map_sigs (List.mem_append_right _ (List.mem_append_left _ hs)), _, r', hmem, c1, c2⟩
  | err x h2 =>
    rw [bind_err_run hr] at hd hmem
    simp only [tracked_append] at hd
    exact ⟨by rw [hd]; exact Pkg04State06.mem_map_sigs (List.mem_append_right _ hs), _, r, hmem, hr1, hq⟩

section at_
variable {e i : Nat} {kd : RK} {o : XJ P} {st : St (SV P)} {h h1 : H P} {r : PR P} {k : PKey} {β : Type} {m0 : M P β} {b : β} {A0 : List (Prg.Act (SV P))} {σ1 : Nat → SV P}

/-- **A read of a property anywhere in a reaction makes it depend on that property** (req state.proxy.get-tracking, req state.proxy.get-missing): after any steps `m0` that leave the memory `h1`, in which
  the proxy is not one that this run created and no `untrack` is open (`Watch`). -/
theorem get_depends_at (hT : TLaws E.T) (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {f : β → XJ P → M P Unit} (hf : ∀ b a, Ev StaysAt (f b a))
    (hge : g.eff e = react kd (M.bind m0 (fun b => M.bind (vGet E o k) (f b)))) (hm : st.src.val cell = .mem h) (h0 : (m0 (startRun kd h)).exec g.srcEquals st.src.val = (.ok b h1, A0, σ1))
    (hk : Ok E h1 σ1) (ho : proxyOf E o = some i) (hr : prxAt h1 i = some r) (hw : Watch h1 r)
    (hq : (srcOf r.sources k).isSome = true ∨ tHas E h1.objs r.target k = false ∨ tracked E h1.objs r.target k = true) : ∃ s, Reader (runEff g e st) e i (some k) s := by
  obtain ⟨s, h2, l, a, ⟨A, b1, b2, _⟩, c⟩ := get_reads (eq := g.srcEquals) hT hk.fresh hr hq
  rw [← vGet_eq ho] at b1
  exact ⟨s, run_reader_at hv hc hge hf hm h0 b1 (by rw [b2, c hw]; exact List.mem_cons_self) a.rec_ a.srcOf⟩

/-- **So does `k in o`** (req state.proxy.has). -/
theorem has_depends_at (hT : TLaws E.T) (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {f : β → Bool → M P Unit} (hf : ∀ b a, Ev StaysAt (f b a))
    (hge : g.eff e = react kd (M.bind m0 (fun b => M.bind (vHas E o k) (f b)))) (hm : st.src.val cell = .mem h) (h0 : (m0 (startRun kd h)).exec g.srcEquals st.src.val = (.ok b h1, A0, σ1))
    (hk : Ok E h1 σ1) (hx : h1.rx.isSome = true) (ho : proxyOf E o = some i) (hr : prxAt h1 i = some r) (hw : Watch h1 r)
    (hq : (srcOf r.sources k).isSome = true ∨ tHas E h1.objs r.target k = false ∨ tracked E h1.objs r.target k = true) : ∃ s, Reader (runEff g e st) e i (some k) s := by
  obtain ⟨s, h2, l, a, ⟨A, b1, b2, _⟩, c⟩ := has_reads (eq := g.srcEquals) hT hk.fresh hr (hq.imp id (fun h => ⟨hx, h⟩))
  rw [← vHas_eq ho] at b1
  exact ⟨s, run_reader_at hv hc hge hf hm h0 b1 (by rw [b2, c hw]; exact List.mem_cons_self) a.rec_ a.srcOf⟩

/-- **So does an enumeration of the keys** (req state.proxy.ownkeys). -/
theorem keys_depends_at (hv : g.variant = .spec) (hc : ∀ v w, g.srcEquals cell (.mem v) w = true → w = .mem v) {f : β → List PKey → M P Unit} (hf : ∀ b a, Ev StaysAt (f b a))
    (hge : g.eff e = react kd (M.bind m0 (fun b => M.bind (vOwnKeys E o) (f b)))) (hm : st.src.val cell = .mem h) (h0 : (m0 (startRun kd h)).exec g.srcEquals st.src.val = (.ok b h1, A0, σ1))
    (ho : proxyOf E o = some i) (hr : prxAt h1 i = some r) (hw : Watch h1 r) : Reader (runEff g e st) e i none r.version := by
  obtain ⟨A, a, b, _⟩ := keys_run (E := E) (eq := g.srcEquals) false hr σ1
  rw [← pownKeys_eq, ← vOwnKeys_eq ho] at a
  refine run_reader_at hv hc hge hf hm h0 a (by rw [b hw]; exact List.mem_cons_self) (r := r) ?_ rfl
  split <;> exact hr

/-- A reaction that only reads a property that is not tracked depends on nothing: no later write runs it again (`Rows46Fin.top_quiet_nodeps`). So the assignment, the definition or the deletion of an
  inherited property does not run the reactions again that read it before it had a source, which the sentences of req state.proxy.set-notify and req state.proxy.has do not say. -/
theorem untracked_none (hv : g.variant = .spec) {f : XJ P → M P Unit} (hn : ∀ a h' σ, Prg.Act.tracked ((f a h').exec g.srcEquals σ).2.1 = [])
    (hge : g.eff e = react kd (M.bind (vGet E o k) f)) (hm : st.src.val cell = .mem h) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hh : tHas E h.objs r.target k = true) {v : XJ P} (hv' : Fixed E h r k v) : sigs ((runEff g e st).effDeps e) = [] := by
  obtain ⟨A, a, b, _⟩ := untracked_get (E := E) (eq := g.srcEquals) (h := startRun kd h) ho (r := r) hr hs hh hv' st.src.val
  rw [react_run_deps g hv e kd _ hge st h hm, bind_ok a]
  simp only [tracked_append, b, hn, List.append_nil, List.map_nil]
  rfl

end at_

/-! ### Assignments -/

/-- The assignment of a property that has a source and a setter changes the source, before the setter is called. -/
theorem setter_changes (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) {s : Nat} (hs : srcOf r.sources k = some s) {v : XJ P} (hd : Differs E h σ s v) :
    (setY E i k v h).Changes eq s σ := by
  obtain ⟨pv, h1, σ1, d, st⟩ := storeOld_does (eq := eq) hEq (conv_nested (E := E) r v) hk hr hs
  have hne : σ1 s ≠ σ s := by
    intro he
    have hh := st.holds
    rw [st.slot.cur (hk.src hr hs) he] at hh
    by_cases hp : Proxyable E h v
    · obtain ⟨n, h1, h2, _⟩ := st.made hp
      subst h1
      exact hd.old n (hh.obj (fun p hp => (by cases hp))) h2
    · rw [st.kept hp] at hh
      exact hd.ne hp hh
  have hc := d.changes hne
  have hw' : checkMutation r.version h = .ret (.ok () h) := hw
  have e : setY E i k v h = setTail E i r k v (hasOwn E h r k) h := by
    simp only [setY, hr]
    unfold M.bind
    rw [hw']
    simp only [Prg.bind, M.getH, hl, ite_false]
  rw [e]
  unfold setTail
  simp only [hs]
  exact Prg.Changes.bind eq s _ σ _ hc

/-- **Assigning a property that the target has as an accessor with a setter, and that was defined or deleted through the proxy** (it has a source), runs the readers of the property again, whatever the
  setter does, and those of the keys, when the property was absent and the assignment completes (req state.proxy.set-notify, req state.proxy.get-missing). With `set_reruns` this is every
  assignment that stores a value. -/
theorem set_reruns_setter (hG : EnvGood E) (hF : EnvFresh E) (hS : EnvStays E) {st : St (SV P)} {h : H P} {e i s : Nat} {q : Option PKey} {o : XJ P} {r : PR P} {k : PKey}
    (W : World E g st h) (A : Awake g st e) (hd : Reader st e i q s) (ho : proxyOf E o = some i) (hr : prxAt h i = some r) (hl : ¬ (r.isArray = true ∧ k = .length))
    {t : Nat} (ht : srcOf r.sources k = some t) {a : Option Nat} {fn : Nat} {en c : Bool} (hg : tGop E h.objs r.target k = some (.acc a (some fn) en c)) {v : XJ P}
    (hh : Hit E h st.src.val r k v q s) (hq : q = none → Done g.srcEquals st.src.val (setValY E o k v (endRun h))) : e ∈ (topRun g (top (setValY E o k v)) st).sched := by
  have hk := W.ok.finish
  have hr' : prxAt (endRun h) i = some r := hr
  have hw : MayWrite r.version (endRun h) := mayWrite_of _ _ (.inl rfl)
  have hs := hd.at_ W.mem hr
  have hdep : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    have := hd.1
    simpa [sigs] using this
  refine top_write_schedules W.acyclic W.std W.reach W.mem _ s e A.lt A.live A.held hdep ?_
  have hset : (setY E i k v (endRun h)).Changes g.srcEquals s st.src.val := by
    rcases hh.finish with ⟨rfl, hdf⟩ | ⟨rfl, hm⟩
    · have : srcOf r.sources k = some s := hs
      exact setter_changes W.eqs hk hr' hw hl this hdf
    · simp only [srcAt, Option.some.injEq] at hs
      subst hs
      have hdn := hq rfl
      unfold setValY proxySetY at hdn
      simp only [ho] at hdn
      obtain ⟨u, h9, A9, σ9, e9, _⟩ := hdn.split
      have hown : hasOwn E (endRun h) r k = true := by
        have : tGop E (endRun h).objs r.target k = some (.acc a (some fn) en c) := hg
        simp [hasOwn, this]
      have hw' : checkMutation r.version (endRun h) = .ret (.ok () (endRun h)) := hw
      have e0 : setY E i k v (endRun h) = setTail E i r k v (hasOwn E (endRun h) r k) (endRun h) := by
        simp only [setY, hr']
        unfold M.bind
        rw [hw']
        simp only [Prg.bind, M.getH, hl, ite_false]
      obtain ⟨pv, h1, σ1, ⟨A1, e1, _⟩, sto⟩ := storeOld_does (eq := g.srcEquals) W.eqs (conv_nested (E := E) r v) hk hr' ht
      have hmv : cur (endRun h) st.src.val t = .missing := by simpa [had, ht] using hm
      have hk1 : Ok E h1 σ1 := by
        have L1 := prm_good hG; have L2 := prm_fresh hF
        have := hk.op (eq := g.srcEquals) (p := storeOld E t (nested E r v) (endRun h))
          (L1.bind (fun _ => L1.bind (fun _ => L1.pure _) (L1.bind (fun _ => L1.setSrc _ _) (L1.nested _ _))) (L1.peekS _) _)
          (L2.bind (fun _ => L2.bind (fun _ => L2.pure _) (L2.bind (fun _ => L2.setSrc _ _) (L2.nested _ _))) (L2.peekS _) _)
        rw [e1] at this; exact this
      -- what follows the Set of the source: the setter, and step 10
      rw [e0] at e9 ⊢
      unfold setTail at e9 ⊢
      simp only [ht] at e9 ⊢
      rw [bind_ok e1] at e9
      refine Rows46Fin.changes_bind_right _ _ _ _ _ ?_
      rw [e1]
      dsimp only
      have hcs : callSetter E i r k v h1.objs = M.bind (E.fns fn (.prx i) [v]) (fun _ => M.pure ()) := by
        unfold callSetter; rw [sto.objs]
        have : tGop E (endRun h).objs r.target k = some (.acc a (some fn) en c) := hg
        rw [this]
      show (M.bind (callSetter E i r k v h1.objs) _ h1).Changes _ _ _
      have e9' : ((M.bind (callSetter E i r k v h1.objs) (fun _ => if decide (cur (endRun h) st.src.val t ≠ .missing) then M.pure () else grow E i k) h1).exec g.srcEquals σ1).1 = .ok u h9 :=
        congrArg (fun x : Res P Unit × _ × _ => x.1) e9 |> fun h => h
      obtain ⟨u2, h2, A2, σ2, e2, _⟩ := Done.split (eq := g.srcEquals) ⟨u, h9, e9'⟩
      have L1 := prm_good hG; have L2 := prm_fresh hF; have L3 := prm_stays hS
      have hk2 : Ok E h2 σ2 := by
        have := hk1.op (eq := g.srcEquals) (L1.callSetter i r k v h1.objs h1) (L2.callSetter i r k v h1.objs h1)
        rw [e2] at this; exact this
      have hst2 : Stays h1 h2 := by
        have := Prg.All.exec g.srcEquals σ1 _ (L3.callSetter i r k v h1.objs h1)
        rw [e2] at this; exact this
      obtain ⟨r2, hr2, hv2, _, _⟩ := hst2.prx i _ sto.rec_
      refine Rows46Fin.changes_bind_right _ _ _ _ _ ?_
      rw [e2]
      simp only [hmv, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨σ3, d3, g3⟩ := grow_does (eq := g.srcEquals) W.eqs hr2 (hk2.ver hr2) (fun h => hk2.ver_ne hr2 h rfl) k σ2
      have hv2 : r2.version = r.version := hv2
      rw [← hv2]
      refine d3.changes (fun he => ?_)
      have := g3.ver
      unfold Pkg04State05.cur at this
      rw [he] at this
      exact Rows46.bumpV_ne _ this.symm
  unfold setValY proxySetY
  simp only [ho]
  exact Prg.Changes.bind _ s _ _ _ hset

/-- **A non-writable property of the target that has a source** (it was defined or deleted through the proxy) is assigned like any other: the value is stored. The first sentence of req
  state.proxy.set-non-writable is about a property without a source (`set_non_writable`). -/
theorem set_non_writable_defined (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) {s : Nat} (hs : srcOf r.sources k = some s)
    {x : XJ P} {e : Bool} (hg : tGop E h.objs r.target k = some (.data x false e true)) (v : XJ P) :
    ∃ pv h' σ' u l, Ends eq (setValY E o k v) h σ true h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' ∧ Same E.O u pv ∧ Reads eq (vGet E o k) h' σ' u h' l := by
  obtain ⟨t, pv, h', σ', a, w⟩ := set_run (eq := eq) hEq hk ho hr hw hl (.inl (by rw [hs]; rfl)) (by intro a b c d h2; rw [hg] at h2; cases h2) v
  have hb : E.inv.set (tGop E h.objs r.target k) v = true := by rw [hI, hg]; rfl
  rw [hb] at a
  have : t = s := by
    rcases w.slot.src with h1 | ⟨h1, _⟩
    · rw [hs] at h1; exact (Option.some.inj h1).symm
    · rw [hs] at h1; cases h1
  subst this
  obtain ⟨u, l, h1, h2⟩ := w.get (eq := eq) ho
  exact ⟨pv, h', σ', u, l, a, w, h1, h2⟩

/-! ### Descriptors -/

/-- StateProxyGetOwnProperty of a property that has a source which does not hold `~missing~` (steps 4.c and 4.d of sec-stateproxygetownproperty), and its invariant. -/
theorem desc_source {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s) {σ : Nat → SV P} (hv : cur h σ s ≠ .missing)
    {d : Desc P} (hd : d = match tGop E h.objs r.target k with | some (.data _ w e c) => .data (decode (cur h σ s)) w e c | _ => .data (decode (cur h σ s)) true true true) :
    ∃ A, (pgop E i k h).exec eq σ = (if E.inv.gop (tExt E r.target) (tGop E h.objs r.target k) (some d) = true then .ok (some d) h else .err .typeError h, A, σ) := by
  obtain ⟨l1, A1, e1, _⟩ := has_source (E := E) (eq := eq) hr hs (o := .prx i) rfl σ
  rw [vHas_eq (o := .prx i) rfl] at e1
  obtain ⟨l2, A2, e2, _⟩ := Reads.getAny (eq := eq) s h σ
  have e3 : (descOf r k (tGop E h.objs r.target k) h).exec eq σ = (.ok (some d) h, A2 ++ [], σ) := by
    simp only [descOf, hs]
    rw [bind_ok e2, ite_eq_right hv, hd]
    cases tGop E h.objs r.target k with
    | none => rfl
    | some d => cases d <;> rfl
  refine ⟨A1 ++ ((A2 ++ []) ++ []), ?_⟩
  rw [pgop_eq]
  unfold gopX
  rw [bind_ok e1]
  simp only [show ∀ (f : H P → M P (Option (Desc P))), M.bind M.getH f h = f h h from fun _ => rfl, hr, Bool.not_false, Bool.true_and]
  rw [bind_ok e3]
  split <;> rfl

/-- The descriptor of a property that the target has and that was deleted and then added again (req state.proxy.descriptor): writable, enumerable and configurable, as the target has it, or when the target has an
  accessor. The rest of `descriptor` is as before. -/
theorem descriptor_readded (hI : E.inv = ecma E.O) {h : H P} {σ : Nat → SV P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat}
    (hs : srcOf r.sources k = some s) (hd : (∃ x, tGop E h.objs r.target k = some (.data x true true true)) ∨ ∃ a b e, tGop E h.objs r.target k = some (.acc a b e true)) (hv : cur h σ s ≠ .missing) :
    ∃ u l A, Reads eq (vGet E o k) h σ u h l ∧ (vGop E o k h).exec eq σ = (.ok (some (.data u true true true)) h, A, σ) := by
  obtain ⟨l, hl⟩ := get_source (eq := eq) hr hs ho σ
  obtain ⟨A, e⟩ := desc_source (E := E) (eq := eq) (d := .data (decode (cur h σ s)) true true true) hr hs hv (by rcases hd with ⟨x, hd⟩ | ⟨a, b, e, hd⟩ <;> rw [hd])
  have hb : E.inv.gop (tExt E r.target) (tGop E h.objs r.target k) (some (.data (decode (cur h σ s)) true true true)) = true := by
    rw [hI]; rcases hd with ⟨x, hd⟩ | ⟨a, b, e, hd⟩ <;> rw [hd] <;> simp [ecma, compatible, conf]
  rw [hb] at e
  exact ⟨_, l, A, hl, by rw [vGop_eq ho]; exact e⟩

/-- On a target that is not extensible, `Object.getOwnPropertyDescriptor` of an added property throws a `TypeError` (the note of sec-stateproxyset): the hypothesis `hx` of `descriptor` is needed. -/
theorem descriptor_closed (hI : E.inv = ecma E.O) {h : H P} {σ : Nat → SV P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat}
    (hs : srcOf r.sources k = some s) (hd : tGop E h.objs r.target k = none) (hx : tExt E r.target = false) (hv : cur h σ s ≠ .missing) :
    ∃ A, (vGop E o k h).exec eq σ = (.err .typeError h, A, σ) := by
  obtain ⟨A, e⟩ := desc_source (E := E) (eq := eq) (d := .data (decode (cur h σ s)) true true true) hr hs hv (by rw [hd])
  have hb : E.inv.gop (tExt E r.target) (tGop E h.objs r.target k) (some (.data (decode (cur h σ s)) true true true)) = false := by rw [hI, hd, hx]; rfl
  rw [hb] at e
  exact ⟨A, by rw [vGop_eq ho]; simpa using e⟩

/-! ### Deletion -/

/-- **Deleting an own property of a target that is not extensible throws a `TypeError`**, also a configurable one (ECMA-262 10.5.10 step 13), after steps 3 and 4 of sec-stateproxydelete. The sentences of req
  state.proxy.delete and req state.proxy.delete-non-configurable do not say this; `delete_absent_after` has the exception as a hypothesis. -/
theorem delete_not_extensible (hT : TLaws E.T) (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat}
    (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} {d : Desc P} (hd : tGop E h.objs r.target k = some d) (hx : tExt E r.target = false) :
    ∃ s h' σ' A, (delVal E o k h).exec eq σ = (.err .typeError h', A, σ') ∧ Gone E h σ i r k s h' σ' := by
  obtain ⟨s, h', σ', ⟨A, a, _⟩, g⟩ := delete_run (eq := eq) hEq hk ho hr hw (.inr (tHas_of_gop E hT h _ _ _ hd))
  have hb : E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = false := by rw [hI, hd]; simp [ecma, hx]
  rw [hb] at a
  exact ⟨s, h', σ', A, by simpa using a, g⟩

end SvelteReactivity.Pkg04State08
