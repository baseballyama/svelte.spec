/-
  Annex D.1, package 04-state-08: what the requirements say about one operation of a program (sec-state-proxy-internal-methods).

  * req state.proxy.get-missing (value), set-deep, set-accessor, set-non-writable, set-assignment-value, set-inherited-key, descriptor,
    define-fixed, define-value, delete, delete-non-configurable, ownkeys-order, delete-inherited-key.

  The dependencies of reactions and what runs them again are in `Pkg04State08Deps.lean`.

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-inheritedwriteignored, sec-stateproxyhas, sec-stateproxygetownproperty,
  sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyownkeys.
-/
import SvelteReactivity.Pkg04State08Good

namespace SvelteReactivity.Pkg04State08

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05
open SvelteReactivity.StateExt.Rows46Gap (srcOf_mem srcOf_lt)
open SvelteReactivity.Pkg04State06 (bind_ok bind_err Mono mono_changes changes_or_same srcOf_append srcOf_append_some addSrc_at)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P] {E : Env P} {eq : Nat → SV P → SV P → Bool}

/-! ### Properties that the proxy does not have -/

/-- **Reading a property that the proxy does not have gives `undefined`** (req state.proxy.get-missing), whether it has never existed or was
  deleted, and in a run of a reaction that did not create the proxy the one source that is read is that of the property. -/
theorem get_missing (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) {k : PKey}
    (hm : (∃ s, srcOf r.sources k = some s ∧ cur h σ s = .missing) ∨ (srcOf r.sources k = none ∧ tHas E h.objs r.target k = false)) :
    ∃ s h' l, Seen E h σ i r k s h' ∧ cur h' σ s = .missing ∧ Reads eq (vGet E o k) h σ .undef h' l ∧ (Watch h r → l = [s]) := by
  have hc : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true := by
    rcases hm with ⟨s, h1, _⟩ | ⟨_, h1⟩
    · exact .inl (by rw [h1]; rfl)
    · exact .inr (.inl h1)
  obtain ⟨s, h', l, a, b, c⟩ := get_reads (eq := eq) hT hk.fresh hr hc
  have hv : cur h' σ s = .missing := by
    rcases hm with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
    · rcases a.src with ⟨h3, h4⟩ | ⟨h3, _⟩
      · rw [h1] at h3; cases h3; rw [h4]; exact h2
      · rw [h1] at h3; cases h3
    · exact (a.val h1).2 h2
  rw [hv] at b
  exact ⟨s, h', l, a, hv, by rw [vGet_eq ho]; exact b, c⟩

/-! ### Assignments -/

/-- **A plain object or an array that is assigned to a property is stored as a state proxy** (req state.proxy.set-deep): after `o[k] = v`, `o[k]` is a
  state proxy that did not exist before and whose target is `v`; a value that CreateStateProxy keeps is stored itself. -/
theorem set_deep (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : Settable E h r k)
    (hn : NoSetter E h r k) (v : XJ P) :
    ∃ h' σ' W u l, Ends eq (setValY E o k v) h σ (E.inv.set (tGop E h.objs r.target k) v) h' σ' W ∧ Reads eq (vGet E o k) h' σ' u h' l ∧
      (Proxyable E h v → ∃ n r', u = .prx n ∧ prxAt h n = none ∧ prxAt h' n = some r' ∧ r'.target = v ∧ (r'.isArray = true ↔ kindOf E h.objs v = some .array)) ∧
      (¬ Proxyable E h v → Same E.O u v) := by
  obtain ⟨s, pv, h', σ', a, w⟩ := set_run (eq := eq) hEq hk ho hr hw hl hs hn v
  obtain ⟨u, l, h1, h2⟩ := w.get (eq := eq) ho
  refine ⟨h', σ', _, u, l, a, h2, fun hp => ?_, fun hp => by rw [← w.kept hp]; exact h1⟩
  obtain ⟨n, h3, h4, r', h5, h6⟩ := w.made hp
  subst h3
  exact ⟨n, r', h1.obj (fun p hp => (by cases hp)), h4, h5, h6⟩

/-- The setter of an accessor property of the target, and what follows it in the assignment: steps 9 and 10 of sec-stateproxyset. -/
def setterTail (E : Env P) (i : Nat) (k : PKey) (f : Nat) (has : Bool) (v : XJ P) : M P Unit :=
  M.bind (E.fns f (.prx i) [v]) (fun _ => if has then M.pure () else grow E i k)

/-- **Assigning an accessor property of the target calls its setter with the proxy as `this`** (req state.proxy.set-accessor) and with the value that is assigned.
  Without a source (the property was not defined through the proxy, nor deleted) the call is all that the assignment does; with one, the value is also
  stored first. What the setter does and throws is what the assignment does and throws. -/
theorem set_accessor (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r)
    (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) {g : Option Nat} {f : Nat} {e c : Bool}
    (hg : tGop E h.objs r.target k = some (.acc g (some f) e c)) (v : XJ P) :
    (srcOf r.sources k = none → setY E i k v h = setterTail E i k f true v h) ∧
    (∀ s, srcOf r.sources k = some s → ∃ pv h1 σ1 A, Stored E h σ i r k v s pv h1 σ1 ∧ (storeOld E s (nested E r v) h).exec eq σ = (.ok (had E h σ r k) h1, A, σ1) ∧
      (setY E i k v h).exec eq σ = (((setterTail E i k f (had E h σ r k) v h1).exec eq σ1).1, A ++ ((setterTail E i k f (had E h σ r k) v h1).exec eq σ1).2.1,
        ((setterTail E i k f (had E h σ r k) v h1).exec eq σ1).2.2)) ∧
    ∀ w, E.inv.set (tGop E h.objs r.target k) w = true := by
  have hown : hasOwn E h r k = true := by simp [hasOwn, hg]
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hg]
  have hcs : callSetter E i r k v h.objs = M.bind (E.fns f (.prx i) [v]) (fun _ => M.pure ()) := by unfold callSetter; rw [hg]
  have hw' : checkMutation r.version h = .ret (.ok () h) := hw
  have h0 : setY E i k v h = setTail E i r k v (hasOwn E h r k) h := by
    simp only [setY, hr]
    unfold M.bind
    rw [hw']
    simp only [Prg.bind, M.getH, hl, ite_false]
  refine ⟨fun hs => ?_, fun s hs => ?_, fun w => by rw [hI, hg]; cases c <;> rfl⟩
  · rw [h0]
    unfold setTail setterTail
    simp only [hs, hown, htr, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, M.bind, M.getH, M.pure, Prg.bind, ite_true, hcs]
    rw [prg_assoc]
    congr 1
    funext x
    cases x <;> rfl
  · obtain ⟨pv, h1, σ1, ⟨A, e1, _⟩, st⟩ := storeOld_does (eq := eq) hEq (conv_nested (E := E) r v) hk hr hs
    have eh : had E h σ r k = decide (cur h σ s ≠ .missing) := by simp only [had, hs]
    rw [← eh] at e1
    refine ⟨pv, h1, σ1, A, st, e1, ?_⟩
    rw [h0]
    unfold setTail
    simp only [hs]
    rw [bind_ok e1]
    have : (M.bind M.getH (fun h0 => M.bind (callSetter E i r k v h0.objs) (fun _ => if had E h σ r k then M.pure () else grow E i k)) h1 : Prg (SV P) (Res P Unit)) =
        setterTail E i k f (had E h σ r k) v h1 := by
      unfold setterTail
      simp only [M.bind, M.getH, Prg.bind, st.objs, hcs, M.pure]
      rw [prg_assoc]
      congr 1
      funext x
      cases x <;> rfl
    rw [this]

/-- An assignment that the target does not accept (step 6.b of sec-stateproxyset): the property has no source, and the target has it as a
  property that is neither writable data nor has a setter, or InheritedWriteIgnored says so. The assignment reads, creates and changes nothing. -/
theorem set_ignored {h : H P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey}
    (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : srcOf r.sources k = none) (hx : hasOwn E h r k = true) (ht : tracked E h.objs r.target k = false) (hn : NoSetter E h r k) (v : XJ P) :
    setValY E o k v h = if E.inv.set (tGop E h.objs r.target k) v = true then .ret (.ok () h) else .ret (.err .typeError h) := by
  have hw' : checkMutation r.version h = .ret (.ok () h) := hw
  have h0 : setY E i k v h = .ret (.ok () h) := by
    simp only [setY, hr]
    unfold M.bind
    rw [hw']
    simp only [Prg.bind, M.getH, hl, ite_false]
    unfold setTail
    simp only [hs, hx, ht, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, M.bind, M.getH, M.pure, Prg.bind, ite_true, callSetter_none hn]
  simp only [setValY, ho, proxySetY]
  unfold M.bind
  rw [h0]
  simp only [Prg.bind, M.getH, hr, verify]
  split <;> rfl

/-- **Assigning a non-writable data property of the target has no effect** (req state.proxy.set-non-writable): no source is read, created or changed, and the
  assignment throws a `TypeError` exactly when the property is also non-configurable and the value is not SameValue to its value. -/
theorem set_non_writable (hI : E.inv = ecma E.O) {h : H P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h)
    {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : srcOf r.sources k = none) {x : XJ P} {e c : Bool} (hg : tGop E h.objs r.target k = some (.data x false e c)) (v : XJ P) :
    setValY E o k v h = if c = false ∧ sameV E.O v x = false then .ret (.err .typeError h) else .ret (.ok () h) := by
  rw [set_ignored ho hr hw hl hs (by simp [hasOwn, hg]) (by simp [tracked, hg]) (by intro a b c d h2; rw [hg] at h2; cases h2), hI, hg]
  cases c <;> cases hv : sameV E.O v x <;> simp [ecma, hv]

/-- **An assignment expression evaluates to its right operand** (req state.proxy.set-assignment-value): whatever `o` and `e` do, when `o[k] = e`
  completes, its value is the value `v` of `e`, although `o[k]` holds a state proxy when `v` is a plain object or an array (`set_deep`). -/
theorem set_assignment_value (J : Js P) {ρ : Env' P} {a b : Ex P} {k : PKey} {h h' : H P} {σ : Nat → SV P} {w : XJ P} {A : List (Prg.Act (SV P))} {σ' : Nat → SV P}
    (hd : (evalE E J ρ (.asg a k b) h).exec eq σ = (.ok w h', A, σ')) :
    ∃ o h1 A1 σ1 h2 A2 σ2 A3, (evalE E J ρ a h).exec eq σ = (.ok o h1, A1, σ1) ∧ (evalE E J ρ b h1).exec eq σ1 = (.ok w h2, A2, σ2) ∧
      (setValY E o k w h2).exec eq σ2 = (.ok () h', A3, σ') := by
  obtain ⟨o, h1, A1, σ1, e1, d1⟩ := Pkg04State06.Done.split (eq := eq) (m := evalE E J ρ a) (f := fun w => M.bind (evalE E J ρ b) (fun v => M.bind (setValY E w k v) (fun _ => M.pure v)))
    ⟨w, h', by show ((evalE E J ρ (.asg a k b) h).exec eq σ).1 = _; rw [hd]⟩
  obtain ⟨v, h2, A2, σ2, e2, d2⟩ := d1.split
  obtain ⟨u, h3, A3, σ3, e3, _⟩ := d2.split
  have : (evalE E J ρ (.asg a k b) h).exec eq σ = (.ok v h3, A1 ++ (A2 ++ (A3 ++ [])), σ3) := by
    show (M.bind (evalE E J ρ a) (fun w => M.bind (evalE E J ρ b) (fun v => M.bind (setValY E w k v) (fun _ => M.pure v))) h).exec eq σ = _
    rw [bind_ok e1, bind_ok e2, bind_ok e3]; rfl
  rw [this] at hd
  cases hd
  exact ⟨o, h1, A1, σ1, h2, A2, σ2, A3, e1, e2, e3⟩

/-! ### Own properties that the proxy adds -/

/-- The state of a property that was added through the proxy: `o[k]` is the value, `k in o` is true, and `k` is one of its own keys. -/
structure Added (E : Env P) (eq : Nat → SV P → SV P → Bool) (o : XJ P) (r' : PR P) (k : PKey) (h' : H P) (σ' : Nat → SV P) (u : XJ P) : Prop where
  get : ∃ l, Reads eq (vGet E o k) h' σ' u h' l
  has : ∃ l, Reads eq (vHas E o k) h' σ' true h' l
  key : k ∈ keysNow E h' σ' r'

theorem mem_keysNow_src (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} {r : PR P} {k : PKey} {s : Nat} (hs : srcOf r.sources k = some s) (hv : cur h σ s ≠ .missing) :
    k ∈ keysNow E h σ r := by
  unfold keysNow
  cases hg : tGop E h.objs r.target k with
  | some d =>
    refine List.mem_append_left _ (List.mem_filter.2 ⟨(mem_tKeys hT _ _ _).2 (by rw [hg]; rfl), ?_⟩)
    simp [kept, hs, hv]
  | none =>
    refine List.mem_append_right _ (List.mem_map.2 ⟨(k, s), List.mem_filter.2 ⟨srcOf_mem _ _ _ hs, ?_⟩, rfl⟩)
    simp [extra, hv, hg]

theorem Wrote.added (hT : TLaws E.T) {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (w : Wrote E h σ i r k v s pv h' σ') {o : XJ P}
    (ho : proxyOf E o = some i) : ∃ u, Same E.O u pv ∧ cur h' σ' s = .js u ∧ Added E eq o { r with sources := addKey r.sources k s } k h' σ' u := by
  obtain ⟨u, e, hu⟩ := w.holds.same
  obtain ⟨l, hl⟩ := get_source (eq := eq) w.slot.rec_ w.slot.srcOf ho σ'
  rw [e] at hl
  exact ⟨u, hu, e, ⟨l, hl⟩, w.has ho, mem_keysNow_src hT w.slot.srcOf w.holds.not_missing⟩

/-- **The descriptor of a property that was added through the proxy** (req state.proxy.descriptor): a data descriptor that is writable, enumerable and configurable, with
  the current value `u`, which is what `o[k]` gives, also after further assignments. The property has a source that does not hold `~missing~`, and
  the target does not have it as its own. -/
theorem descriptor (hI : E.inv = ecma E.O) {h : H P} {σ : Nat → SV P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) {k : PKey} {s : Nat}
    (hs : srcOf r.sources k = some s) (hd : tGop E h.objs r.target k = none) (hx : tExt E r.target = true) (hv : cur h σ s ≠ .missing) :
    ∃ u l l', Reads eq (vGet E o k) h σ u h l ∧ Reads eq (vGop E o k) h σ (some (.data u true true true)) h l' := by
  obtain ⟨l, hl⟩ := get_source (eq := eq) hr hs ho σ
  obtain ⟨l', hl'⟩ := desc_reads (eq := eq) hI hr hs hd hx σ
  rw [ite_eq_right hv] at hl'
  exact ⟨_, l, l', hl, by rw [vGop_eq ho]; exact hl'⟩

/-- The same right after the assignment or the definition that adds it. -/
theorem Wrote.descriptor (hI : E.inv = ecma E.O) {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (w : Wrote E h σ i r k v s pv h' σ')
    {o : XJ P} (ho : proxyOf E o = some i) (hd : tGop E h.objs r.target k = none) (hx : tExt E r.target = true) :
    ∃ u l, Same E.O u pv ∧ cur h' σ' s = .js u ∧ Reads eq (vGop E o k) h' σ' (some (.data u true true true)) h' l := by
  obtain ⟨u, e, hu⟩ := w.holds.same
  obtain ⟨l, hl⟩ := desc_reads (eq := eq) hI w.slot.rec_ w.slot.srcOf (by simp only [w.slot.objs]; exact hd) hx σ'
  rw [ite_eq_right w.holds.not_missing, e] at hl
  exact ⟨u, l, hu, e, by rw [vGop_eq ho]; exact hl⟩

/-- When InheritedWriteIgnored(P, key) is false for a property that the target only inherits (sec-inheritedwriteignored): the target is extensible and the
  property that it inherits is a writable data property. -/
theorem inherited_iff {h : H P} {r : PR P} {k : PKey} (hh : tHas E h.objs r.target k = true) (hg : tGop E h.objs r.target k = none) :
    inhIgnored E h.objs r.target k = false ↔ tExt E r.target = true ∧ (∀ g s e c, tInh E h.objs r.target k ≠ some (.acc g s e c)) ∧ ∀ v e c, tInh E h.objs r.target k ≠ some (.data v false e c) := by
  unfold inhIgnored
  simp only [hh, hg, Bool.not_true, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  cases tExt E r.target
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
    cases tInh E h.objs r.target k with
    | none => simp
    | some d => cases d with
      | data v w e c => cases w <;> simp
      | acc g s e c => exact ⟨fun h => (by cases h), fun h => absurd rfl (h.1 g s e c)⟩

/-- **Assigning a property whose name is that of an inherited writable data property creates an own property of the proxy** (req state.proxy.set-inherited-key), on an extensible target: the
  assignment does not throw; after it `o[k]` is the value (as a state proxy if it is proxyable), `k` is one of the own keys of the proxy, which it was not, and its
  descriptor is that of an ordinary new property. -/
theorem set_inherited (hT : TLaws E.T) (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : srcOf r.sources k = none)
    (hh : tHas E h.objs r.target k = true) (hg : tGop E h.objs r.target k = none) (hx : tExt E r.target = true) {x : XJ P} {e c : Bool} (hi : tInh E h.objs r.target k = some (.data x true e c)) (v : XJ P) :
    had E h σ r k = false ∧ ∃ s pv h' σ' u l, Ends eq (setValY E o k v) h σ true h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' ∧ Same E.O u pv ∧
      Added E eq o { r with sources := addKey r.sources k s } k h' σ' u ∧ Reads eq (vGop E o k) h' σ' (some (.data u true true true)) h' l := by
  refine ⟨by simp only [had, hs, hg]; rfl, ?_⟩
  have hset : Settable E h r k := .inr (.inr ⟨hg, (inherited_iff hh hg).2 ⟨hx, by rw [hi]; exact fun _ _ _ _ h => (by cases h), by rw [hi]; exact fun _ _ _ h => (by cases h)⟩⟩)
  obtain ⟨s, pv, h', σ', a, w⟩ := set_run (eq := eq) hEq hk ho hr hw hl hset (by intro a b c d h2; rw [hg] at h2; cases h2) v
  have hb : E.inv.set (tGop E h.objs r.target k) v = true := by rw [hI, hg]; rfl
  rw [hb] at a
  obtain ⟨u, h1, h2, h3⟩ := w.added (eq := eq) hT ho
  obtain ⟨u', l, _, h4, h5⟩ := w.descriptor (eq := eq) hI ho hg hx
  rw [h2] at h4; cases h4
  exact ⟨s, pv, h', σ', u, l, a, w, h1, h3, h5⟩

/-- The other half (req state.proxy.set-inherited-key): on a target that is not extensible, the assignment has no effect and does not throw, as for an ordinary object in sloppy mode; so it is
  for an inherited property that is not writable. -/
theorem set_inherited_ignored (hI : E.inv = ecma E.O) {h : H P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) (hs : srcOf r.sources k = none)
    (hh : tHas E h.objs r.target k = true) (hg : tGop E h.objs r.target k = none) (hx : tExt E r.target = false ∨ ∃ x e c, tInh E h.objs r.target k = some (.data x false e c)) (v : XJ P) :
    setValY E o k v h = .ret (.ok () h) := by
  have : inhIgnored E h.objs r.target k = true := by
    cases hq : inhIgnored E h.objs r.target k with
    | true => rfl
    | false =>
      obtain ⟨a, _, b⟩ := (inherited_iff hh hg).1 hq
      rcases hx with h1 | ⟨x, e, c, h1⟩
      · rw [h1] at a; cases a
      · exact absurd h1 (b x e c)
  rw [set_ignored ho hr hw hl hs (by simp [hasOwn, this]) (by simp [tracked, hg]) (by intro a b c d h2; rw [hg] at h2; cases h2), hI, hg]
  rfl

/-! ### `Object.defineProperty` -/

/-- What step 1 of sec-stateproxydefineownproperty rejects: a descriptor without a value, an accessor descriptor, and one with a field `configurable`, `enumerable` or `writable` that is
  `false`. A field that is absent is not `false`. -/
theorem fixed_iff (d : DIn P) : fixed d = true ↔ d.value = none ∨ d.accessor = true ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false := by
  unfold fixed
  simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, or_assoc]

/-- **`Object.defineProperty` with an accessor descriptor, or with a `configurable`, `enumerable` or `writable` that is `false`, throws `state_descriptors_fixed`** (req state.proxy.define-fixed), for every
  property and every proxy; nothing is read or changed. -/
theorem define_fixed {h : H P} {i : Nat} {r : PR P} (hr : prxAt h i = some r) (k : PKey) {d : DIn P}
    (hd : d.accessor = true ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false) : defineY E i k d h = .ret (.err (.rt "state_descriptors_fixed") h) := by
  have : fixed d = true := (fixed_iff d).2 (.inr hd)
  simp only [defineY, hr, this, ite_true]
  rfl

theorem freeze_desc (d : Desc P) : fixed (freezeDesc d) = true := by cases d <;> rfl

theorem bind_err_run {α β : Type} {m : M P α} {f : α → M P β} {h h1 : H P} {σ σ1 : Nat → SV P} {x : Err} {A : List (Prg.Act (SV P))} (e : (m h).exec eq σ = (.err x h1, A, σ1)) :
    (M.bind m f h).exec eq σ = (.err x h1, A, σ1) := by
  unfold M.bind
  rw [Prg.exec_bind, e]
  simp [Prg.exec]

/-- `k in o` in a run of any kind, for a property that the proxy has: the memory after it, in which the property is still present. -/
theorem has_present (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} (hh : had E h σ r k = true) :
    ∃ h1 r1 l, Reads eq (phas E i k) h σ true h1 l ∧ prxAt h1 i = some r1 ∧ r1.target = r.target ∧ h1.objs = h.objs ∧ had E h1 σ r1 k = true := by
  by_cases hc : (srcOf r.sources k).isSome = true ∨ (h.rx.isSome = true ∧ (tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true))
  · obtain ⟨s, h1, l, a, b, _⟩ := has_reads (eq := eq) hT hk.fresh hr hc
    have hne : cur h1 σ s ≠ .missing := by
      cases hs : srcOf r.sources k with
      | some t =>
        rcases a.src with ⟨h2, h3⟩ | ⟨h2, _⟩
        · rw [hs] at h2; cases h2; rw [h3]; simpa [had, hs] using hh
        · rw [hs] at h2; cases h2
      | none =>
        intro h2
        have h3 := (a.val hs).1 h2
        simp only [had, hs] at hh
        cases hg : tGop E h.objs r.target k with
        | none => rw [hg] at hh; cases hh
        | some d => rw [tHas_of_gop E hT h _ _ _ hg] at h3; cases h3
    have : decide (cur h1 σ s ≠ .missing) = true := by simp [hne]
    rw [this] at b
    exact ⟨h1, _, l, b, a.rec_, rfl, a.objs, by simp only [had, a.srcOf]; simp [hne]⟩
  · have hs : srcOf r.sources k = none := by
      cases hs : srcOf r.sources k with
      | none => rfl
      | some s => exact absurd (.inl (by rw [hs]; rfl)) hc
    have hth : tHas E h.objs r.target k = true := by
      simp only [had, hs] at hh
      cases hg : tGop E h.objs r.target k with
      | none => rw [hg] at hh; cases hh
      | some d => exact tHas_of_gop E hT h _ _ _ hg
    have h2 : h.rx = none ∨ (tHas E h.objs r.target k = true ∧ tracked E h.objs r.target k = false) := by
      cases hx : h.rx with
      | none => exact .inl rfl
      | some q =>
        refine .inr ⟨hth, ?_⟩
        cases ht : tracked E h.objs r.target k with
        | false => rfl
        | true => exact absurd (.inr ⟨by rw [hx]; rfl, .inr ht⟩) hc
    have := has_untracked (E := E) (eq := eq) hr hs h2 σ
    rw [hth] at this
    exact ⟨h, r, [], this, hr, rfl, rfl, hh⟩

/-- **`Object.freeze` of a state proxy that has a property throws** (req state.proxy.define-fixed), and changes no source. `ks` are its keys.
  When they are not the keys of the target (a property was added or deleted through the proxy), the enumeration of the keys that comes first throws a `TypeError`, because the target is no longer
  extensible; otherwise the first property is defined again with `configurable: false`, and the error is `state_descriptors_fixed` when the target has that property as configurable. For a
  non-configurable one (`frozen` below) the read of its descriptor may throw a `TypeError` before. -/
theorem freeze_throws (hT : TLaws E.T) (hI : E.inv = ecma E.O) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {i : Nat} {r : PR P} (hr : prxAt h i = some r) {k : PKey} {ks : List PKey}
    (hu : Uniq r) (hks : keysNow E h σ r = k :: ks) :
    ∃ x h' A, (freezeY E i h).exec eq σ = (.err x h', A, σ) ∧ (x = .typeError ∨ x = .rt "state_descriptors_fixed") ∧
      (E.inv.keys false (tDescs E h.objs r.target) (k :: ks) = false → x = .typeError) ∧
      (E.inv.keys false (tDescs E h.objs r.target) (k :: ks) = true → (∀ d, tGop E h.objs r.target k = some d → conf d = true) → x = .rt "state_descriptors_fixed") := by
  have hmem : had E h σ r k = true := (mem_keysNow hT hu k).1 (by rw [hks]; exact List.mem_cons_self)
  obtain ⟨A1, e1, _, _⟩ := keys_run (E := E) (eq := eq) true hr σ
  rw [hks] at e1
  simp only [Bool.not_true, Bool.false_and] at e1
  cases hv : E.inv.keys false (tDescs E h.objs r.target) (k :: ks) with
  | false =>
    rw [hv] at e1
    simp only [Bool.false_eq_true, ite_false] at e1
    exact ⟨.typeError, h, A1, bind_err_run (m := keysX E true i) (f := freezeKeys E i) e1, .inl rfl, fun _ => rfl, fun h => (by cases h)⟩
  | true =>
    rw [hv] at e1
    simp only [ite_true] at e1
    have key : ∃ x h' A, (freezeKeys E i (k :: ks) h).exec eq σ = (.err x h', A, σ) ∧ (x = .typeError ∨ x = .rt "state_descriptors_fixed") ∧
        ((∀ d, tGop E h.objs r.target k = some d → conf d = true) → x = .rt "state_descriptors_fixed") := by
      obtain ⟨h1, r1, l1, ⟨B1, b1, _⟩, hr1, ht1, ho1, hh1⟩ := has_present (eq := eq) hT hk hr hmem
      have hdo : ∃ d B2, (descOf r1 k (tGop E h1.objs r1.target k) h1).exec eq σ = (.ok (some d) h1, B2, σ) ∧
          ((∀ d, tGop E h.objs r.target k = some d → conf d = true) → E.inv.gop false (tGop E h1.objs r1.target k) (some d) = true ∨ tGop E h.objs r.target k = none) := by
        rw [ho1, ht1]
        cases hs : srcOf r1.sources k with
        | none =>
          simp only [had, hs, ho1, ht1] at hh1
          cases hg : tGop E h.objs r.target k with
          | none => rw [hg] at hh1; cases hh1
          | some d =>
            refine ⟨d, [], by simp only [descOf, hs]; rfl, fun hc => .inl ?_⟩
            have hc := hc d rfl
            rw [hI]
            cases d with
            | data x w e c => simp only [conf] at hc; subst hc; simp [ecma, compatible, conf]
            | acc g s e c => simp only [conf] at hc; subst hc; simp [ecma, compatible, conf]
        | some s =>
          have hne : cur h1 σ s ≠ .missing := by simpa [had, hs] using hh1
          obtain ⟨l, B, b, _⟩ := (Reads.getAny (eq := eq) s h1 σ)
          have hrun : ∀ q, (descOf r1 k q h1).exec eq σ = (.ok (some (match q with | some (.data _ w e c) => .data (decode (cur h1 σ s)) w e c | _ => .data (decode (cur h1 σ s)) true true true)) h1, B ++ [], σ) := by
            intro q
            simp only [descOf, hs]
            rw [bind_ok b, ite_eq_right hne]
            cases q with
            | none => rfl
            | some d => cases d <;> rfl
          refine ⟨_, _, hrun _, fun hc => ?_⟩
          cases hg : tGop E h.objs r.target k with
          | none => exact .inr rfl
          | some d =>
            have hc := hc d hg
            refine .inl ?_
            rw [hI]
            cases d with
            | data x w e c => simp only [conf] at hc; subst hc; simp [ecma, compatible, conf]
            | acc g s e c => simp only [conf] at hc; subst hc; simp [ecma, compatible, conf]
      obtain ⟨d, B2, b2, hinv⟩ := hdo
      have hgo : (gopX E true i k h).exec eq σ = (if E.inv.gop false (tGop E h1.objs r1.target k) (some d) = true then .ok (some d) h1 else .err .typeError h1, B1 ++ (B2 ++ []), σ) := by
        unfold gopX
        rw [bind_ok b1]
        simp only [show ∀ (f : H P → M P (Option (Desc P))), M.bind M.getH f h1 = f h1 h1 from fun _ => rfl, hr1, Bool.not_true, Bool.false_and]
        rw [bind_ok b2]
        split <;> rfl
      cases hq : E.inv.gop false (tGop E h1.objs r1.target k) (some d) with
      | false =>
        rw [hq] at hgo
        simp only [Bool.false_eq_true, ite_false] at hgo
        refine ⟨.typeError, h1, _, by unfold freezeKeys; exact bind_err_run hgo, .inl rfl, fun hc => ?_⟩
        exfalso
        rcases hinv hc with h2 | h2
        · rw [h2] at hq; cases hq
        · -- the target does not have the first key, which the invariant of the keys excludes
          rw [hI] at hv
          simp only [ecma, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, false_or, List.all_cons, Bool.and_false] at hv
          obtain ⟨_, h3, _⟩ := hv
          rw [List.any_eq_true] at h3
          obtain ⟨⟨k', d'⟩, h4, h5⟩ := h3
          simp only [decide_eq_true_eq] at h5
          subst h5
          unfold tDescs at h4
          obtain ⟨k2, _, h6⟩ := List.mem_filterMap.1 h4
          cases hg : tGop E h.objs r.target k2 with
          | none => rw [hg] at h6; cases h6
          | some d2 => rw [hg] at h6; cases h6; rw [h2] at hg; cases hg
      | true =>
        rw [hq] at hgo
        simp only [ite_true] at hgo
        refine ⟨.rt "state_descriptors_fixed", h1, B1 ++ (B2 ++ []) ++ [], ?_, .inr rfl, fun _ => rfl⟩
        · unfold freezeKeys
          rw [bind_ok hgo]
          have : defineY E i k (freezeDesc d) h1 = .ret (.err (.rt "state_descriptors_fixed") h1) := by
            simp only [defineY, hr1, freeze_desc, ite_true]; rfl
          have h9 : (M.bind (defineY E i k (freezeDesc d)) (fun _ => freezeKeys E i ks) h1).exec eq σ = (.err (.rt "state_descriptors_fixed") h1, [], σ) :=
            bind_err_run (by rw [this]; rfl)
          simp only [h9]
    obtain ⟨x, h', A, a, b, c⟩ := key
    refine ⟨x, h', A1 ++ A, ?_, b, fun h => (by cases h), fun _ => c⟩
    unfold freezeY
    rw [bind_ok e1, a]

/-- **`Object.defineProperty` with a data descriptor that is not rejected stores the value as an assignment does** (req state.proxy.define-value): `o[k]` is then the value, as a new state proxy when it is
  proxyable, and `k in o`; also over an accessor property of the target, whose setter is not called: no function of the program is, for the run is given for every
  `E.fns`. That a new key runs the reactions again that enumerate the keys is `define_reruns`. -/
theorem define_value (hT : TLaws E.T) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length)) {d : DIn P} (hd : fixed d = false)
    {v : XJ P} (hv : d.value = some v) :
    ∃ s pv h' σ' u, Ends eq (defineY E i k d) h σ (defineOk E.O (tExt E r.target) d v (tGop E h.objs r.target k)) h' σ' (Touch E h σ r k) ∧ Wrote E h σ i r k v s pv h' σ' ∧
      Added E eq o { r with sources := addKey r.sources k s } k h' σ' u ∧
      (Proxyable E h v → ∃ n r', u = .prx n ∧ prxAt h n = none ∧ prxAt h' n = some r' ∧ r'.target = v) ∧ (¬ Proxyable E h v → Same E.O u v) := by
  obtain ⟨s, pv, h', σ', a, w⟩ := define_run (eq := eq) hEq hk hr hw hl hd hv
  obtain ⟨u, h1, _, h3⟩ := w.added (eq := eq) hT ho
  refine ⟨s, pv, h', σ', u, a, w, h3, fun hp => ?_, fun hp => by rw [← w.kept hp]; exact h1⟩
  obtain ⟨n, h4, h5, r', h6, h7, _⟩ := w.made hp
  subst h4
  exact ⟨n, r', h1.obj (fun p hp => (by cases hp)), h5, h6, h7⟩

/-! ### Deletion -/

/-- **A deleted property is absent** (req state.proxy.delete): `delete o[k]` completes, unless the target has the property as non-configurable; then `k in o` is false,
  `o[k]` is `undefined`, `k` is not one of the keys, and the other keys are as they were, in the same order. The target is unchanged (`Slot.objs`). -/
theorem delete_absent_after (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat} (ho : proxyOf E o = some i)
    {r : PR P} (hr : prxAt h i = some r) (hu : Uniq r) (hw : MayWrite r.version h) {k : PKey} (hs : (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = true)
    (hc : ∀ d, tGop E h.objs r.target k = some d → conf d = true ∧ tExt E r.target = true) :
    ∃ s h' σ', Ends eq (delVal E o k) h σ true h' σ' (fun x => x = (srcOf r.sources k).getD h.nsrc ∨ x = r.version) ∧ Gone E h σ i r k s h' σ' ∧
      (∃ l, Reads eq (vHas E o k) h' σ' false h' l) ∧ (∃ l, Reads eq (vGet E o k) h' σ' .undef h' l) ∧
      keysNow E h' σ' { r with sources := addKey r.sources k s } = (keysNow E h σ r).filter (fun k' => decide (k' ≠ k)) ∧ h'.objs = h.objs := by
  obtain ⟨s, h', σ', a, g⟩ := delete_run (eq := eq) hEq hk ho hr hw hs
  have hb : E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = true := by
    rw [hI]
    cases hg : tGop E h.objs r.target k with
    | none => rfl
    | some d => obtain ⟨h1, h2⟩ := hc d hg; simp [ecma, h1, h2]
  rw [hb] at a
  exact ⟨s, h', σ', a, g, g.has ho, g.get ho, g.keys hk hr hu, g.slot.objs⟩

/-- **Deleting a non-configurable own property of the target throws a `TypeError`** (req state.proxy.delete-non-configurable). The memory and the sources of the error are those after steps 3 and 4
  of the algorithm: the source of the property holds `~missing~` and [[Version]] is incremented. -/
theorem delete_non_configurable (hT : TLaws E.T) (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {o : XJ P} {i : Nat}
    (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} {d : Desc P} (hd : tGop E h.objs r.target k = some d) (hc : conf d = false) :
    ∃ s h' σ' A, (delVal E o k h).exec eq σ = (.err .typeError h', A, σ') ∧ Gone E h σ i r k s h' σ' := by
  obtain ⟨s, h', σ', ⟨A, a, _⟩, g⟩ := delete_run (eq := eq) hEq hk ho hr hw (.inr (tHas_of_gop E hT h _ _ _ hd))
  have hb : E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = false := by rw [hI, hd]; simp [ecma, hc]
  rw [hb] at a
  exact ⟨s, h', σ', A, by simpa using a, g⟩

/-- **Deleting a property that the target only inherits hides it** (req state.proxy.delete-inherited-key): `delete o[k]` evaluates to `true`; then `k in o` is false and `o[k]` is
  `undefined`; the objects, and so the prototype, are unchanged; and an assignment afterwards creates an own property with its value. -/
theorem delete_inherited (hG : EnvGood E) (hF : EnvFresh E) (hT : TLaws E.T) (hI : E.inv = ecma E.O) (hEq : ∀ s v w, eq s v w = svEq E.O v w) (J : Js P) {h : H P} {σ : Nat → SV P} (hk : Ok E h σ) {ρ : Env' P} {x : Nat} {i : Nat}
    (ho : proxyOf E (look ρ x) = some i) {r : PR P} (hr : prxAt h i = some r) (hw : MayWrite r.version h) {k : PKey} (hl : ¬ (r.isArray = true ∧ k = .length))
    (hh : tHas E h.objs r.target k = true) (hg : tGop E h.objs r.target k = none) :
    ∃ s h' σ' A, (evalE E J ρ (.del (.var x) k) h).exec eq σ = (.ok (.prim (J.bool true)) h', A, σ') ∧ Gone E h σ i r k s h' σ' ∧ h'.objs = h.objs ∧
      (∃ l, Reads eq (vHas E (look ρ x) k) h' σ' false h' l) ∧ (∃ l, Reads eq (vGet E (look ρ x) k) h' σ' .undef h' l) ∧
      (∀ v, ∃ s2 pv h2 σ2 u W, Ends eq (setValY E (look ρ x) k v) h' σ' true h2 σ2 W ∧ Same E.O u pv ∧ (¬ Proxyable E h' v → pv = v) ∧
        Added E eq (look ρ x) { r with sources := addKey (addKey r.sources k s) k s2 } k h2 σ2 u) := by
  obtain ⟨s, h', σ', a, g⟩ := delete_run (eq := eq) hEq hk ho hr hw (.inr hh)
  have hb : E.inv.del (tExt E r.target) (tGop E h.objs r.target k) = true := by rw [hI, hg]; rfl
  rw [hb] at a
  obtain ⟨A, a, _⟩ := a
  refine ⟨s, h', σ', [] ++ (A ++ []), ?_, g, g.slot.objs, g.has ho, g.get ho, fun v => ?_⟩
  · show (M.bind (M.pure (look ρ x)) (fun w => M.bind (delVal E w k) (fun _ => M.pure (XJ.prim (J.bool true)))) h).exec eq σ = _
    rw [bind_ok (A := []) (h1 := h) (σ1 := σ) (a := look ρ x) rfl, bind_ok (by simpa using a)]
    rfl
  · have hk' : Ok E h' σ' := by
      have := hk.op (eq := eq) ((prm_good hG).delVal (look ρ x) k h) ((prm_fresh hF).delVal (look ρ x) k h)
      rw [a] at this; exact this
    have hd : tGop E h'.objs r.target k = none := by rw [g.slot.objs]; exact hg
    obtain ⟨s2, pv, h2, σ2, b, w⟩ := set_run (eq := eq) hEq hk' ho g.slot.rec_ (g.slot.may (hk.ver (r := r) hr) hw) (k := k) hl (.inl (by rw [g.slot.srcOf]; rfl))
      (by intro a b c d h2; simp only [hd] at h2; cases h2) v
    have hb : E.inv.set (tGop E h'.objs r.target k) v = true := by rw [hI, hd]; rfl
    simp only [hb] at b
    obtain ⟨u, h1, _, h3⟩ := w.added (eq := eq) hT ho
    exact ⟨s2, pv, h2, σ2, u, _, b, h1, w.kept, h3⟩

/-! ### The order of the keys -/

/-- **The keys of the target that were not deleted come first, in the order of the target, followed by the keys that were added through the proxy** (req state.proxy.ownkeys-order). `Reflect.ownKeys(o)` gives
  exactly the list `ts ++ as` (or throws, when it breaks an invariant of a target that is not extensible): `ts` are the keys of the target whose property the proxy has, in the order of the
  target; `as` are keys that the target does not have and the proxy has, in the order in which they were first used. -/
theorem ownkeys_order (hT : TLaws E.T) {h : H P} {σ : Nat → SV P} {o : XJ P} {i : Nat} (ho : proxyOf E o = some i) {r : PR P} (hr : prxAt h i = some r) (hu : Uniq r) :
    ∃ as A, (vOwnKeys E o h).exec eq σ = (if E.inv.keys (tExt E r.target) (tDescs E h.objs r.target) ((tKeys E h.objs r.target).filter (had E h σ r) ++ as) = true
        then .ok ((tKeys E h.objs r.target).filter (had E h σ r) ++ as) h else .err .typeError h, A, σ) ∧
      as.Sublist (r.sources.map (·.1)) ∧ ∀ k, k ∈ as ↔ had E h σ r k = true ∧ tGop E h.objs r.target k = none := by
  obtain ⟨A, e, _⟩ := keys_run (E := E) (eq := eq) false hr σ
  have hq : (tKeys E h.objs r.target).filter (kept h σ r) = (tKeys E h.objs r.target).filter (had E h σ r) := by
    refine filter_ne_congr (fun k hk => ?_)
    have := (mem_tKeys hT _ _ _).1 hk
    unfold kept had
    cases srcOf r.sources k with
    | none => exact this.symm
    | some s => rfl
  refine ⟨(r.sources.filter (extra E h σ r)).map (·.1), A, ?_, List.filter_sublist.map _, fun k => ?_⟩
  · rw [vOwnKeys_eq ho, pownKeys_eq, e]
    unfold keysNow
    rw [hq]
    simp only [Bool.not_false, Bool.true_and]
  · simp only [List.mem_map, List.mem_filter, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨s, h1, h2⟩
      have h3 := uniq_src hu h1
      simp only [extra, Bool.and_eq_true, Option.isNone_iff_eq_none] at h2
      exact ⟨by simp only [had, h3]; exact h2.1, h2.2⟩
    · rintro ⟨h1, h2⟩
      cases hs : srcOf r.sources k with
      | none => simp [had, hs, h2] at h1
      | some s =>
        refine ⟨s, srcOf_mem _ _ _ hs, ?_⟩
        simp only [had, hs] at h1
        simp only [extra, h1, h2, Option.isNone_none, Bool.and_self]

/-- A property that is added goes to the end of the keys (req state.proxy.ownkeys-order), when the proxy never had a source for it. -/
theorem Wrote.keys_new (hT : TLaws E.T) {h h' : H P} {σ σ' : Nat → SV P} {i : Nat} {r : PR P} {k : PKey} {v pv : XJ P} {s : Nat} (w : Wrote E h σ i r k v s pv h' σ')
    (hk : Ok E h σ) (hr : prxAt h i = some r) (hu : Uniq r) (hs : srcOf r.sources k = none) (hg : tGop E h.objs r.target k = none) (ha : ∀ n, r.isArray = true → k ≠ .idx n) :
    keysNow E h' σ' { r with sources := addKey r.sources k s } = keysNow E h σ r ++ [k] := by
  have hv : ∀ k' x, k' ≠ k → srcOf r.sources k' = some x → decide (cur h' σ' x ≠ .missing) = decide (cur h σ x ≠ .missing) := by
    intro k' x _ hx
    have hxs : x ≠ s := by
      rcases w.slot.src with h1 | ⟨_, h1⟩
      · rw [hs] at h1; cases h1
      · rw [h1]; exact Nat.ne_of_lt (hk.src hr hx)
    rw [w.slot.cur (hk.src hr hx) (w.vals x hxs ?_)]
    rintro (h1 | ⟨h1, ⟨n, h2⟩, _⟩)
    · exact hk.ver_ne hr hx h1.symm
    · exact ha n h1 h2
  obtain ⟨p1, p2⟩ := w.slot.keys (E := E) (σ := σ) (σ' := σ') hu hv
  have hkt : ∀ k' ∈ tKeys E h.objs r.target, k' ≠ k := by
    rintro k' h1 rfl
    have := (mem_tKeys hT _ _ _).1 h1
    rw [hg] at this; cases this
  have hkr : ∀ ks ∈ r.sources, ks.1 ≠ k := fun ks h1 h2 => srcOf_none_iff.1 hs (h2 ▸ List.mem_map_of_mem h1)
  unfold keysNow
  simp only [w.slot.objs]
  rw [filter_ne_congr (fun k' h1 => p1 k' h1 (hkt k' h1)), List.append_assoc]
  congr 1
  have hks : addKey r.sources k s = r.sources ++ [(k, s)] := addKey_none hs
  have he : extra E h' σ' { r with sources := addKey r.sources k s } (k, s) = true := by
    simp only [extra, w.slot.objs, hg, Option.isNone_none, Bool.and_true, decide_eq_true_eq]
    exact w.holds.not_missing
  rw [filter_ne_congr (l := addKey r.sources k s) (q := fun ks => extra E h' σ' { r with sources := addKey r.sources k s } ks) (fun _ _ => rfl)]
  rw [show List.filter (fun ks => extra E h' σ' { r with sources := addKey r.sources k s } ks) (addKey r.sources k s) =
      List.filter (fun ks => extra E h' σ' { r with sources := addKey r.sources k s } ks) (r.sources ++ [(k, s)]) by rw [← hks]]
  rw [List.filter_append, filter_ne_congr (fun ks h1 => p2 ks h1 (hkr ks h1))]
  simp [List.filter, he]

end SvelteReactivity.Pkg04State08
