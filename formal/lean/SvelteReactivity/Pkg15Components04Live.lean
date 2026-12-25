/-
  Annex D.1, package 15-components-04 (sec-annex-d-lean-pkg-15-components-04): the child observes the current
  value of its props (component.props.live), of a spread attribute (component.props.spread), and of the
  `props` option of `mount` (component.mount.props).

  * `reads_are_deps`: every source that a read of a prop reads with Get is a dependency of the effect of
    the child that performs the read;
  * `get_tracks`, `spread_tracks`, `phas_tracks`, `pget_tracks`, `keys_tracks`: which sources these are:
    those that the expression of each consulted layer reads, and, for a spread of a state proxy, the
    source of the key (also when the proxy does not have the key) and, for `Object.keys`, [[Version]];
  * `pset_reads`, `pdelete_reads`, `padd_version`, `setVar_reads`: the assignments that change these sources;
  * `untracked_property`: a spread of an ordinary object records nothing for a data property;
  * `attribute_live`, `spread_live`, `keys_live`, `mount_live`: together, on the machine: the change schedules
    the effect of the child, the flush runs it again, and the instance of the child is kept.

  Clause references: sec-component-props-layers, sec-attributepropdefinition, sec-stateproxyhas,
  sec-stateproxyownkeys, sec-get, sec-flush, sec-mount.
-/
import SvelteReactivity.Pkg15Components04Create
import SvelteReactivity.Pkg15Components04Kept

namespace SvelteReactivity.Pkg15Components04

open SvelteReactivity SvelteReactivity.StateExt
open SvelteCore (AttrItem Attribute)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {P : Type} [DecidableEq P]

/-! ### The sources that an operation reads -/

/-- The sources that a run of `m` reads with Get, tracked (sec-get). -/
def reads {α : Type} (eq : Nat → SV P → SV P → Bool) (m : M P α) (σ : Nat → SV P) (h : H P) : List Nat :=
  Prg.Act.tracked ((m h).exec eq σ).2.1

variable (eq : Nat → SV P → SV P → Bool)

theorem reads_bind {α β : Type} {m : M P α} {f : α → M P β} {σ σ1 : Nat → SV P} {h h1 : H P} {a : α}
    (hm : To eq m σ h a σ1 h1) : reads eq (M.bind m f) σ h = reads eq m σ h ++ reads eq (f a) σ1 h1 := by
  obtain ⟨h2, h3⟩ := hm
  unfold reads M.bind
  rw [Prg.exec_bind, h2, tracked_append, ← h3]

theorem reads_bind_left {α β : Type} {m : M P α} {f : α → M P β} {σ : Nat → SV P} {h : H P} {s : Nat}
    (hs : s ∈ reads eq m σ h) : s ∈ reads eq (M.bind m f) σ h := by
  unfold reads M.bind at *
  rw [Prg.exec_bind, tracked_append]
  exact List.mem_append_left _ hs

/-- **What a read of a prop reads, the effect depends on (component.props.live).** In a run of an effect
  of the child that performs `pre` and then the read `rd`, every source that `rd` reads is a dependency
  of the effect after the run, whatever comes next. -/
theorem reads_are_deps {α β : Type} (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK)
    (pre : M P α) (rd : α → M P β) (rest : β → M P Unit)
    (hge : g.eff e = react k (M.bind pre (fun a => M.bind (rd a) rest))) (st : St (SV P)) (h : H P)
    (hc : st.src.val cell = .mem h) {a : α} {σ1 : Nat → SV P} {h1 : H P}
    (hp : To g.srcEquals pre st.src.val (startRun k h) a σ1 h1) {s : Nat} (hs : s ∈ reads g.srcEquals (rd a) σ1 h1) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  rw [react_run_deps g hv e k _ hge st h hc]
  apply Rows46.mem_addSigs
  apply List.mem_map_of_mem
  show s ∈ reads g.srcEquals _ _ _
  rw [reads_bind _ hp]
  exact List.mem_append_right _ (reads_bind_left _ hs)

/-! ### What the layers read -/

section layers
variable (E : Env P)

theorem getR_reads (k : PKey) {l : Entry P} {ls : List (Entry P)} {s : Nat} {B : List (Entry P)}
    {σ σ1 : Nat → SV P} {h h1 : H P} (hB : Lacks E eq k B σ h σ1 h1) (hs : s ∈ reads eq (lookup E l k) σ1 h1) :
    s ∈ reads eq (getR E (B ++ l :: ls) k) σ h := by
  induction hB with
  | nil => exact reads_bind_left _ hs
  | cons hx _ ih =>
    simp only [List.cons_append, getR]
    rw [reads_bind _ hx]
    exact List.mem_append_right _ (ih hs)

/-- **[[Get]] of the props object reads what each consulted layer reads (component.props.live,
  component.props.spread).** When the layers after `l` do not have the key, the read consults `l`, and
  every source that this reads is read by [[Get]]: so the child also depends on a layer that does
  not have the key now. -/
theorem get_tracks (k : PKey) {A B : List (Entry P)} {l : Entry P} {s : Nat} {σ σ1 : Nat → SV P} {h h1 : H P}
    (hB : Lacks E eq k B.reverse σ h σ1 h1) (hs : s ∈ reads eq (lookup E l k) σ1 h1) :
    s ∈ reads eq (propsGet E (A ++ l :: B) k) σ h := by
  unfold propsGet
  rw [List.reverse_append, List.reverse_cons, List.append_assoc]
  exact getR_reads eq E k hB hs

/-- The layer of a spread attribute reads what its expression reads, and what the operator `in` reads for
  the value of the expression. -/
theorem spread_tracks (k : PKey) (o : M P (XJ P)) {σ σ1 : Nat → SV P} {h h1 : H P} {x : XJ P} {s : Nat}
    (ho : To eq o σ h x σ1 h1) (hs : s ∈ reads eq o σ h ∨ s ∈ reads eq (vHas E x k) σ1 h1) :
    s ∈ reads eq (lookup E (.spread o) k) σ h := by
  unfold lookup
  rcases hs with hs | hs
  · exact reads_bind_left _ hs
  · rw [reads_bind _ ho]
    exact List.mem_append_right _ (reads_bind_left _ hs)

/-! ### State proxies -/

theorem srcOf_append_new : ∀ (l : List (PKey × Nat)) (k : PKey) (s : Nat), srcOf l k = none →
    srcOf (l ++ [(k, s)]) k = some s
  | [], k, s, _ => by simp [srcOf]
  | (k', t) :: l, k, s, h => by
    unfold srcOf at h
    split at h
    · cases h
    · rename_i hk
      simp only [List.cons_append, srcOf, hk, ite_false]
      exact srcOf_append_new l k s h

/-- CreateStateProxy adds proxies and changes none. -/
theorem proxifyO_prx (own : Bool) (v : XJ P) (h : H P) : ∃ w h' t, proxifyO E own v h = .ret (.ok w h') ∧
    h'.prx = h.prx ++ t ∧ h'.untrack = h.untrack := by
  unfold proxifyO
  split
  · exact ⟨v, h, [], rfl, by simp, rfl⟩
  · have key : ∀ arr, ∃ w h' t, mkProxyO E own v arr h = .ret (.ok w h') ∧ h'.prx = h.prx ++ t ∧
        h'.untrack = h.untrack := by
      intro arr
      cases arr <;> cases own <;>
      · simp only [mkProxyO, M.bind_eq, M.bind, M.getH, M.newSrc, M.setH, Prg.bind, M.pure_eq, M.pure,
          Bool.false_eq_true, ite_false, ite_true, M.pureStd_app]
        exact ⟨_, _, _, rfl, rfl, rfl⟩
    split
    · exact key false
    · exact key true
    · exact ⟨v, h, [], rfl, by simp, rfl⟩

/-- A key of a state proxy that has a source or gets one when it is read in a reaction: every key but
  those of accessors, of read-only properties and of the prototype (sec-istrackedownproperty). -/
def Trackable (h : H P) (r : PR P) (k : PKey) : Prop :=
  (srcOf r.sources k).isSome = true ∨ tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true

/-- The run can depend on the key: it is not untracked, and it did not create the source or the proxy
  itself (reactivity.owned.effect-sync). -/
def NotOwn (h : H P) (r : PR P) (k : PKey) : Prop :=
  h.untrack = false ∧ (∀ s, srcOf r.sources k = some s → s ∉ h.owned) ∧ ownAs h r.born = false

/-- Creating the source of a key that has none, and reading it. -/
theorem newKey_tracks {β : Type} (i : Nat) (r : PR P) (k : PKey) (has : Bool) (h : H P) (σ : Nat → SV P)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hc : has = false ∨ tracked E h.objs r.target k = true)
    (ho : NotOwn h r k) (hf : Fresh h σ) (f : SV P → β) :
    ∃ s b h' r', To eq (M.bind (initial E r.born r.target k has) (fun init => M.bind (createProp i k init)
        (fun s => M.bind (M.getS s) (fun v => M.pure (f v))))) σ h b σ h' ∧
      s ∈ reads eq (M.bind (initial E r.born r.target k has) (fun init => M.bind (createProp i k init)
        (fun s => M.bind (M.getS s) (fun v => M.pure (f v))))) σ h ∧
      prxAt h' i = some r' ∧ srcOf r'.sources k = some s := by
  have key : ∀ (w : SV P) (h1 : H P) (t : List (PR P)), h1.prx = h.prx ++ t → h1.untrack = h.untrack →
      h1.nsrc ∉ h1.owned → ownAs h1 r.born = false →
      ∃ s b h' r', (M.bind (createProp i k w) (fun s => M.bind (M.getS s) (fun v => M.pure (f v))) h1).exec eq σ =
        (.ok b h', [.get s], σ) ∧ prxAt h' i = some r' ∧ srcOf r'.sources k = some s := by
    intro w h1 t hp hu hno hob
    have hr1 : prxAt h1 i = some r := by
      unfold prxAt at hr ⊢
      rw [hp, List.getElem?_append_left (by
        have := List.getElem?_eq_some_iff.mp hr; exact this.1)]
      exact hr
    have hu' : h1.untrack = false := hu.trans ho.1
    let r' : PR P := { r with sources := r.sources ++ [(k, h1.nsrc)] }
    let h2 : H P := { h1 with nsrc := h1.nsrc + 1, inits := h1.inits ++ [(h1.nsrc, w)], prx := lset h1.prx i r' }
    have hc2 : createProp i k w h1 = .ret (.ok h1.nsrc h2) := by
      have hr2 : prxAt { h1 with nsrc := h1.nsrc + 1, owned := h1.owned, inits := h1.inits ++ [(h1.nsrc, w)] } i =
          some r := hr1
      simp only [M.bind, createProp, hr1, hob, M.newSrc, Prg.bind, addSource, M.pure, Bool.false_eq_true,
        ite_false, hr2]
      rfl
    refine ⟨h1.nsrc, f (M.resolve h2 h1.nsrc (σ h1.nsrc)), h2, r', ?_, ?_, srcOf_append_new _ _ _ hs⟩
    · have hno2 : h1.nsrc ∉ h2.owned := hno
      have hu2 : h2.untrack = false := hu'
      unfold M.bind
      rw [hc2]
      simp [Prg.bind, M.getS, hu2, hno2, Prg.exec, M.pure]
    · show (lset h1.prx i r')[i]? = _
      exact lset_self _ _ _ r hr1
  cases has with
  | false =>
    obtain ⟨s, b, h', r', e1, e2, e3⟩ := key .missing h [] (by simp) rfl hf.next.2.2 ho.2.2
    have he : ∀ {γ : Type} (F : SV P → M P γ), M.bind (initial E r.born r.target k false) F = F .missing := by
      intro γ F; funext m; simp [initial, M.bind, M.pure, Prg.bind]
    refine ⟨s, b, h', r', ?_, ?_, e2, e3⟩
    · rw [he]; unfold To; rw [e1]; exact ⟨rfl, rfl⟩
    · rw [he]; unfold reads; rw [e1]; simp [Prg.Act.tracked]
  | true =>
    have htr := hc.resolve_left (by simp)
    unfold tracked at htr
    cases hd : tGop E h.objs r.target k with
    | none => simp [hd] at htr
    | some d =>
      cases d with
      | acc => simp [hd] at htr
      | data v w e c =>
        obtain ⟨x, h1, t, hx, p1, p2⟩ := proxifyO_prx E (ownAs h r.born) v h
        have hsame : SameRun h h1 := by
          have := keeps_proxifyO E (ownAs h r.born) v h
          rw [hx] at this; exact this
        have hf1 : Fresh h1 σ := by
          have := (fresh_proxifyO E (ownAs h r.born) v).app (eq := eq) hf
          rw [hx] at this; exact this
        obtain ⟨s, b, h', r', e1, e2, e3⟩ := key (.js x) h1 t p1 p2 hf1.next.2.2 (by
          simp only [ownAs, inReaction, hsame.rx, hsame.run]; exact ho.2.2)
        have he : ∀ {γ : Type} (F : SV P → M P γ), M.bind (initial E r.born r.target k true) F h = F (.js x) h1 := by
          intro γ F; simp [initial, M.bind, tGet, hd, M.pure, Prg.bind, hx]
        refine ⟨s, b, h', r', ?_, ?_, e2, e3⟩
        · unfold To; rw [he, e1]; exact ⟨rfl, rfl⟩
        · unfold reads; rw [he, e1]; simp [Prg.Act.tracked]

/-- **The operator `in` on a state proxy reads the source of the key (component.props.spread).** In a
  reaction, asking a state proxy for a key reads a source, which is then the source of that key in
  [[Sources]], also when the proxy does not have the key. -/
theorem phas_tracks (i : Nat) (r : PR P) (k : PKey) (h : H P) (σ : Nat → SV P)
    (hr : prxAt h i = some r) (hrx : inReaction h = true) (ht : Trackable E h r k) (ho : NotOwn h r k) (hf : Fresh h σ) :
    ∃ s b h' r', To eq (phas E i k) σ h b σ h' ∧ s ∈ reads eq (phas E i k) σ h ∧
      prxAt h' i = some r' ∧ srcOf r'.sources k = some s := by
  cases hs : srcOf r.sources k with
  | some s =>
    have hn := ho.2.1 s hs
    refine ⟨s, if M.resolve h s (σ s) = .missing then false
      else (decide (M.resolve h s (σ s) ≠ .missing) || tHas E h.objs r.target k), h, r, ?_, ?_, hr, hs⟩
    · unfold To
      simp only [phas, hr, hs, M.bind, M.peekS, Prg.bind, Prg.exec, M.pure, Option.isSome_some, Bool.true_or,
        ite_true, M.getS, ho.1, hn, Bool.false_eq_true, false_or, ite_false]
      exact ⟨trivial, trivial⟩
    · unfold reads
      simp [phas, hr, hs, M.bind, M.peekS, Prg.bind, Prg.exec, M.pure, M.getS, ho.1, hn, Prg.Act.tracked]
  | none =>
    have hc : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true := by
      rcases ht with h1 | h1
      · rw [hs] at h1; cases h1
      · exact h1
    obtain ⟨s, b, h', r', h1, h2, h3, h4⟩ := newKey_tracks eq E i r k (tHas E h.objs r.target k) h σ hr hs hc ho hf
      (fun v => if v = .missing then false else tHas E h.objs r.target k)
    have he : phas E i k h = M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init =>
        M.bind (createProp i k init) (fun s => M.bind (M.getS s) (fun v =>
          M.pure (if v = .missing then false else tHas E h.objs r.target k)))) h := by
      have hcc : (inReaction h && (!(tHas E h.objs r.target k) || tracked E h.objs r.target k)) = true := by
        rcases hc with hc | hc <;> simp [hrx, hc]
      have h0 : phas E i k h = M.bind (M.bind (initial E r.born r.target k (tHas E h.objs r.target k))
          (fun init => createProp i k init)) (fun s => M.bind (M.getS s) (fun v =>
          M.pure (if v = .missing then false else tHas E h.objs r.target k))) h := by
        simp only [phas, hr, hs, Option.isSome_none, Bool.false_or]
        show (if _ then _ else _) = _
        rw [ite_eq_left hcc]
      rw [h0, M_bind_assoc]
    refine ⟨s, b, h', r', ?_, ?_, h3, h4⟩
    · unfold To at h1 ⊢; rw [he]; exact h1
    · unfold reads at h2 ⊢; rw [he]; exact h2

/-- The same for [[Get]] of a state proxy (component.mount.props). -/
theorem pget_tracks (i : Nat) (r : PR P) (k : PKey) (h : H P) (σ : Nat → SV P)
    (hr : prxAt h i = some r) (ht : Trackable E h r k) (ho : NotOwn h r k) (hf : Fresh h σ) :
    ∃ s v h' r', To eq (pget E i k) σ h v σ h' ∧ s ∈ reads eq (pget E i k) σ h ∧
      prxAt h' i = some r' ∧ srcOf r'.sources k = some s := by
  cases hs : srcOf r.sources k with
  | some s =>
    have hn := ho.2.1 s hs
    refine ⟨s, decode (M.resolve h s (σ s)), h, r, ?_, ?_, hr, hs⟩
    · unfold To
      simp only [pget, hr, hs, M.bind, Prg.bind, Prg.exec, M.pure, M.getS, ho.1, hn, Bool.false_eq_true, false_or,
        ite_false]
      exact ⟨trivial, trivial⟩
    · unfold reads
      simp [pget, hr, hs, M.bind, Prg.bind, Prg.exec, M.pure, M.getS, ho.1, hn, Prg.Act.tracked]
  | none =>
    have hc : tHas E h.objs r.target k = false ∨ tracked E h.objs r.target k = true := by
      rcases ht with h1 | h1
      · rw [hs] at h1; cases h1
      · exact h1
    obtain ⟨s, v, h', r', h1, h2, h3, h4⟩ := newKey_tracks eq E i r k (tHas E h.objs r.target k) h σ hr hs hc ho hf decode
    have he : pget E i k h = M.bind (initial E r.born r.target k (tHas E h.objs r.target k)) (fun init =>
        M.bind (createProp i k init) (fun s => M.bind (M.getS s) (fun v => M.pure (decode v)))) h := by
      have hcc : (!(tHas E h.objs r.target k) || tracked E h.objs r.target k) = true := by
        rcases hc with hc | hc <;> simp [hc]
      simp only [pget, hr, hs]
      rw [ite_eq_left hcc]
    refine ⟨s, v, h', r', ?_, ?_, h3, h4⟩
    · unfold To at h1 ⊢; rw [he]; exact h1
    · unfold reads at h2 ⊢; rw [he]; exact h2

/-- **`Object.keys` of a spread state proxy reads [[Version]] (component.props.spread),** so the child
  depends on the addition and the removal of keys. -/
theorem keys_tracks (x : XJ P) (i : Nat) (hx : proxyOf E x = some i) (r : PR P) (h : H P) (σ : Nat → SV P)
    (hr : prxAt h i = some r) (hu : h.untrack = false) (hn : r.version ∉ h.owned) :
    r.version ∈ reads eq (vKeys E x) σ h := by
  have h1 : r.version ∈ reads eq (vOwnKeys E x) σ h := by
    unfold reads
    simp only [vOwnKeys, hx, pownKeys, hr, M.bind_eq, M.bind, M.getS, hu, hn, Bool.false_eq_true, false_or,
      ite_false, Prg.bind, Prg.exec, Prg.Act.tracked]
    exact List.mem_cons_self ..
  exact reads_bind_left _ h1

theorem keysAll_tracks {A B : List (Entry P)} {l : Entry P} {s : Nat} {σ σ1 : Nat → SV P} {h h1 : H P} {ks : List PKey}
    (hA : To eq (keysAll E A) σ h ks σ1 h1) (hs : s ∈ reads eq (keysE E l) σ1 h1) :
    s ∈ reads eq (propsKeys E (A ++ l :: B)) σ h := by
  refine reads_bind_left _ ?_
  induction A generalizing σ h ks with
  | nil =>
    obtain ⟨_, rfl, rfl⟩ := To.pure_iff.mp hA
    exact reads_bind_left _ hs
  | cons a A ih =>
    obtain ⟨x, σ2, h2, ha, hr⟩ := To.bind_iff.mp hA
    obtain ⟨y, σ3, h3, hb, hp⟩ := To.bind_iff.mp hr
    obtain ⟨_, rfl, rfl⟩ := To.pure_iff.mp hp
    simp only [List.cons_append, keysAll]
    rw [reads_bind _ ha]
    exact List.mem_append_right _ (reads_bind_left _ (ih hb))

/-- **A spread of an object that is not reactive is not tracked (component.props.spread).** For an ordinary
  object with an own data property `k`, consulting the layer reads nothing but what the expression
  reads: a mutation of the object schedules nothing. -/
theorem untracked_property (hT : TLaws E.T) (o : M P (XJ P)) (x : XJ P) (hx : Ordinary E x) (k : PKey)
    (σ σ1 : Nat → SV P) (h h1 : H P) (ho : To eq o σ h x σ1 h1) {v : XJ P} {w e c : Bool}
    (hd : tGop E h1.objs x k = some (.data v w e c)) :
    reads eq (lookup E (.spread o) k) σ h = reads eq o σ h := by
  obtain ⟨p1, p2⟩ := own_property E hT x hx k h1 _ hd
  have t1 : To eq (vHas E x k) σ1 h1 true σ1 h1 := by unfold To; rw [p1]; exact ⟨rfl, rfl⟩
  have t2 : To eq (vGet E x k) σ1 h1 v σ1 h1 := by unfold To; rw [p2]; exact ⟨rfl, rfl⟩
  have r1 : reads eq (vHas E x k) σ1 h1 = [] := by unfold reads; rw [p1]; rfl
  have r2 : reads eq (vGet E x k) σ1 h1 = [] := by unfold reads; rw [p2]; rfl
  unfold lookup
  rw [reads_bind _ ho, reads_bind _ t1]
  simp only [ite_true]
  rw [reads_bind _ t2, r1, r2]
  simp [reads, M.pure, Prg.exec, Prg.Act.tracked]

/-! ### The changes -/

/-- The value `w`, stored for the assigned value `v`, differs from the value of the source `s` (step 1 of
  sec-internalset). -/
def NewValue (h : H P) (σ : Nat → SV P) (s : Nat) (v : XJ P) : Prop :=
  ∀ w h', proxify E v h = .ret (.ok w h') → eq s (.js w) (σ s) = false ∧
    (σ s = .unset → M.initOf h'.inits s ≠ .js w)

theorem bind_changes {α β : Type} {m : M P α} {f : α → M P β} {s : Nat} {σ : Nat → SV P} {h : H P}
    (hm : (m h).Changes eq s σ) : (M.bind m f h).Changes eq s σ := Prg.Changes.bind eq s _ σ _ hm

theorem bind_ok {α β : Type} {m : M P α} {f : α → M P β} {h h' : H P} {a : α} (hm : m h = .ret (.ok a h')) :
    M.bind m f h = f a h' := by unfold M.bind; rw [hm]; rfl

theorem setS_changes (s : Nat) (w : SV P) (σ : Nat → SV P) (h : H P) (hlt : s < h.nsrc)
    (hne : eq s w (σ s) = false) (hun : σ s = .unset → M.initOf h.inits s ≠ w) :
    (M.setS s w h).Changes eq s σ := by
  have hni : ¬ (σ s = .unset ∧ M.resolve h s (σ s) = w) := by
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact hun h1 h2
  unfold M.setS
  simp only [Prg.Changes, hlt, hni, not_false_eq_true, and_self, ite_true, true_and]
  exact Or.inl hne

theorem proxify_then (s : Nat) (v : XJ P) (σ : Nat → SV P) (h : H P) (hlt : s < h.nsrc)
    (hne : NewValue eq E h σ s v) :
    (M.bind (proxify E v) (fun pv => M.setS s (.js pv)) h).Changes eq s σ := by
  obtain ⟨w, h', t, hw, _⟩ := proxifyO_prx E (inReaction h) v h
  have hw' : proxify E v h = .ret (.ok w h') := hw
  have hsame : SameRun h h' := by
    have := keeps_proxify E v h
    rw [hw'] at this; exact this
  rw [bind_ok hw']
  exact setS_changes eq s _ σ h' (Nat.lt_of_lt_of_le hlt hsame.nsrc) (hne w h' hw').1 (hne w h' hw').2

/-- **Replacing or adding a property of the state (component.props.spread).** Assigning any value to a key
  of a state proxy that has a source, outside a reaction, changes the source of the key, when the
  stored value differs; the key may be there (it is replaced) or not (it is added). -/
theorem pset_reads (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (s : Nat) (σ : Nat → SV P) (h : H P)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hrx : h.rx = none) (hlt : s < h.nsrc) (hne : NewValue eq E h σ s v) :
    (pset E i k v h).Changes eq s σ := by
  have hc : checkMutation r.version h = .ret (.ok () h) := by simp [checkMutation, hrx]
  simp only [pset, hr, M.bind_eq, M.pure_eq]
  rw [bind_ok hc, bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
  simp only [hk, ite_false, psetTail, hs, M.bind_eq, M.pure_eq]
  show Prg.Changes eq s σ (M.bind (proxify E v) (fun pv => M.bind (M.setS s (.js pv)) _) h)
  rw [← M_bind_assoc]
  exact bind_changes eq (proxify_then eq E s v σ h hlt hne)

/-- **Removing a property of the state (component.props.spread)** changes the source of the key too. -/
theorem pdelete_reads (i : Nat) (r : PR P) (k : PKey) (s : Nat) (σ : Nat → SV P) (h : H P)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (hrx : h.rx = none) (hlt : s < h.nsrc)
    (hne : eq s .missing (σ s) = false) (hun : σ s = .unset → M.initOf h.inits s ≠ .missing) :
    (pdelete E i k h).Changes eq s σ := by
  have hc : checkMutation r.version h = .ret (.ok () h) := by simp [checkMutation, hrx]
  simp only [pdelete, hr, hs, M.bind_eq, M.pure_eq]
  rw [bind_ok hc]
  exact bind_changes eq (setS_changes eq s .missing σ h hlt hne hun)

theorem peek_changes {β : Type} {s t : Nat} {f : SV P → M P β} {σ : Nat → SV P} {h : H P}
    (hf : (f (M.resolve h s (σ s)) h).Changes eq t σ) : (M.bind (M.peekS s) f h).Changes eq t σ := hf

theorem set_then {β : Type} {s t : Nat} {w : SV P} {f : Unit → M P β} {σ : Nat → SV P} {h : H P}
    (hf : ∀ σ1, (f () h).Changes eq t σ1) : (M.bind (M.setS s w) f h).Changes eq t σ := by
  unfold M.bind M.setS
  simp only [Prg.bind, Prg.Changes]
  split
  · exact Or.inr (hf _)
  · exact hf _

/-- **Adding a property changes [[Version]] (component.props.spread),** so what depends on the keys of the
  state proxy (`keys_tracks`) is updated: a key that a read found missing, or that was deleted, of a
  proxy of an object that is not an array. -/
theorem padd_version (i : Nat) (r : PR P) (k : PKey) (p : P) (s : Nat) (σ : Nat → SV P) (h : H P)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (ha : r.isArray = false) (hrx : h.rx = none)
    (hm : M.resolve h s (σ s) = .missing) (hd : tGop E h.objs r.target k = none)
    (hlt : r.version < h.nsrc) (hv : ∀ n v, eq r.version (.ver n) v = true → v = .ver n) :
    (pset E i k (.prim p) h).Changes eq r.version σ := by
  have hc : checkMutation r.version h = .ret (.ok () h) := by simp [checkMutation, hrx]
  have hel : extendLen E r k h = (.ret (.ok () h) : Prg (SV P) (Res P Unit)) := by
    unfold extendLen
    simp only [ha, Bool.false_eq_true, ite_false]
    cases srcOf r.sources PKey.length <;> cases k <;> rfl
  have hb : ∀ v : SV P, ∃ n, bumpV v = .ver n ∧ v ≠ .ver n := by
    intro v; cases v <;> simp [bumpV]
  have hbump : ∀ σ1 : Nat → SV P, (bumpVersion r h).Changes eq r.version σ1 := by
    intro σ1
    simp only [bumpVersion, M.bind_eq]
    show (M.setS r.version (bumpV (M.resolve h r.version (σ1 r.version))) h).Changes eq r.version σ1
    obtain ⟨n, h1, h2⟩ := hb (M.resolve h r.version (σ1 r.version))
    rw [h1]
    refine setS_changes eq _ _ σ1 h hlt ?_ (fun hu => ?_)
    · cases he : eq r.version (.ver n) (σ1 r.version) with
      | false => rfl
      | true => have := hv _ _ he; rw [this] at h2; exact absurd rfl h2
    · rw [hu] at h2; exact h2
  have htail : ∀ σ1 : Nat → SV P, (M.bind (extendLen E r k) (fun _ => bumpVersion r) h).Changes eq r.version σ1 := by
    intro σ1; rw [bind_ok hel]; exact hbump σ1
  have hpx : proxify E (.prim p) h = .ret (.ok (.prim p) h) := by
    simp [proxify, proxifyO, isStateProxy, kindOf, M.pure]
  simp only [pset, hr, M.bind_eq, M.pure_eq]
  rw [bind_ok hc, bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
  simp only [ha, Bool.false_eq_true, false_and, ite_false, psetTail, hs, M.bind_eq, M.pure_eq]
  refine peek_changes eq ?_
  rw [bind_ok hpx]
  refine set_then eq (fun σ1 => ?_)
  rw [bind_ok (rfl : (pure (decide (M.resolve h s (σ s) ≠ .missing)) : M P Bool) h = .ret (.ok _ h)),
    bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
  simp only [hd, hm, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ite_true]
  rw [bind_ok (rfl : (M.getH : M P (H P)) h = .ret (.ok h h))]
  simp only [hr]
  exact htail σ1

/-- **Replacing the object that is spread, or the value of an attribute (component.props.live,
  component.props.spread):** assigning a state variable changes the source that its reads read. -/
theorem setVar_reads (x : Nat) (raw : Bool) (v : XJ P) (σ : Nat → SV P) (h : H P) (hrx : h.rx = none)
    (hlt : x < h.nsrc) (hne : if raw = true then eq x (.js v) (σ x) = false ∧
      (σ x = .unset → M.initOf h.inits x ≠ .js v) else NewValue eq E h σ x v) :
    (setVar E x raw v h).Changes eq x σ := by
  have hc : checkMutation x h = .ret (.ok () h) := by simp [checkMutation, hrx]
  cases raw with
  | true =>
    simp only [ite_true] at hne
    simp only [setVar, M.bind_eq, M.pure_eq, ite_true]
    rw [bind_ok hc]
    exact setS_changes eq x (.js v) σ h hlt hne.1 hne.2
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hne
    simp only [setVar, M.bind_eq, M.pure_eq, Bool.false_eq_true, ite_false]
    rw [bind_ok hc]
    exact proxify_then eq E x v σ h hlt hne

theorem setVar_tracks (x : Nat) (σ : Nat → SV P) (h : H P) (hu : h.untrack = false) (hn : x ∉ h.owned) :
    x ∈ reads eq (getVar x) σ h := by
  unfold reads
  simp [getVar, M.bind_eq, M.bind, M.getS, hu, hn, Prg.bind, Prg.exec, Prg.Act.tracked]

end layers

/-! ### On the machine -/

/-- **An update reaches the child without a new instance (component.props.live).** In every reachable state,
  let `e` be an effect of the child that depends on the source `s` (as every effect that reads a prop
  does on what the prop reads, `reads_are_deps`), and let an operation of the parent outside a
  reaction change `s`. Then `e` is scheduled; and after the flush that follows, if it completes, `e`
  (unless the flush destroyed or paused it, or it threw) has run with the current value of every
  signal that it reads, while the instance of the child, `S`, was neither created again nor run
  nor destroyed. -/
theorem update_reaches {S : Nat → Prop} {g : Graph (SV P)} (hgr : g.Acyclic) (hrm : g.Std) (hS : Up g S)
    {st : St (SV P)} (hx : SReach g st) (hk : Kept S st) {h : H P} (hm : st.src.val cell = .mem h) (body : M P Unit)
    (s e : Nat) (he : e < g.nEff) (hl : st.live e = true) (hh : e ∉ st.held) (hd : Sig.src s ∈ sigs (st.effDeps e))
    (hc : (body (endRun h)).Changes g.srcEquals s st.src.val) :
    e ∈ (topRun g (top body) st).sched ∧ Kept S (topRun g (top body) st) ∧
    ∀ n st', flush g n (topRun g (top body) st) = .ok st' →
      (Kept S st' ∧ ∃ L, st'.ev = st.ev ++ L ∧ Away S L) ∧
      (st'.live e = true → e ∉ st'.held → st'.susp e = false → e ∉ st'.failed →
        st'.effStatus e = .clean ∧ ∀ d ∈ st'.effDeps e, d.val = trueVal g st'.src d.sig) := by
  have hd' : ∃ d ∈ st.effDeps e, d.sig = .src s := by
    simp only [sigs, List.mem_map] at hd; exact hd
  obtain ⟨h1, L1, e1, a1⟩ := topRun_kept g body hk
  refine ⟨top_write_schedules hgr hrm hx hm body s e he hl hh hd' hc, h1, fun n st' hf => ⟨?_, fun hl' hh' hs' hfl => ?_⟩⟩
  · obtain ⟨h2, L2, e2, a2⟩ := flush_kept hS n h1
    rw [hf] at h2 e2
    exact ⟨h2, L1 ++ L2, by rw [← List.append_assoc, ← e1]; exact e2, a1.append a2⟩
  · obtain ⟨c1, _, c3, _⟩ := sx_no_lost_updates hgr hrm (.top body hx) n hf e he hl' hh' (Or.inl hs') hfl
    exact ⟨c1, fun d hd => (c3 d hd).2.1⟩

/-- **An attribute whose value depends on reactive state (component.props.live).** Let the attribute `a` give
  its prop and not be evaluated once. An effect of the child that reads the prop, at any point of
  its function, depends on every source that the expressions of the attribute read at that moment, and
  what it reads is the value of the attribute then (`attribute_prop`). -/
theorem attribute_live {α : Type} (E : Env P) (I : Host P) (pre post : List AttrItem) (a : Attribute)
    (content : List (Entry P)) (hg : Gives pre a post content) (ho : attrOnce I a.value = false)
    (σ σ' : Nat → SV P) (h0 h0' : H P) (L : List (Entry P))
    (g : Graph (SV P)) (hv : g.variant = .spec)
    (hcr : To g.srcEquals (createProps I (pre ++ .attribute a :: post) content) σ h0 L σ' h0')
    (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind before (fun _ => M.bind (propsGet E L (keyOf a.name)) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P}
    (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1) {s : Nat}
    (hs : s ∈ reads g.srcEquals (attrVal I a.value) σ1 h1) :
    Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  refine reads_are_deps g hv e k before (fun _ => propsGet E L (keyOf a.name)) rest hge st h hc hp ?_
  rw [attribute_prop E I pre post a content hg ho g.srcEquals σ σ' h0 h0' L hcr]
  exact hs

/-- **A spread of reactive state (component.props.spread, component.props.live).** An effect of the child that
  reads the key `k`, when the layers `B` after the spread layer do not have it and the expression of
  the spread attribute gives a state proxy, depends on every source that the expression reads, and on
  the source of the key `k` of the state proxy, whether the proxy has the key or not. So replacing
  the object, and adding, removing and replacing the property (`setVar_reads`, `pset_reads`,
  `pdelete_reads`) schedule the effect (`update_reaches`). -/
theorem spread_live {α : Type} (E : Env P) (A B : List (Entry P)) (o : M P (XJ P)) (key : PKey)
    (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind before (fun _ => M.bind (propsGet E (A ++ .spread o :: B) key) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P}
    (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1)
    {σ2 σ3 : Nat → SV P} {h2 h3 : H P} (hB : Lacks E g.srcEquals key B.reverse σ1 h1 σ2 h2) {x : XJ P} {i : Nat}
    (ho : To g.srcEquals o σ2 h2 x σ3 h3) (hx : proxyOf E x = some i) {r : PR P} (hr : prxAt h3 i = some r)
    (hrx : inReaction h3 = true) (ht : Trackable E h3 r key) (hno : NotOwn h3 r key) (hf : Fresh h3 σ3) :
    (∀ s ∈ reads g.srcEquals o σ2 h2, Sig.src s ∈ sigs ((runEff g e st).effDeps e)) ∧
    ∃ s h' r' c, To g.srcEquals (vHas E x key) σ3 h3 c σ3 h' ∧ prxAt h' i = some r' ∧ srcOf r'.sources key = some s ∧
      Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  have dep : ∀ s, (s ∈ reads g.srcEquals o σ2 h2 ∨ s ∈ reads g.srcEquals (vHas E x key) σ3 h3) →
      Sig.src s ∈ sigs ((runEff g e st).effDeps e) := fun s hs =>
    reads_are_deps g hv e k before (fun _ => propsGet E (A ++ .spread o :: B) key) rest hge st h hc hp
      (get_tracks _ E key hB (spread_tracks _ E key o ho hs))
  have hvh : vHas E x key h3 = phas E i key h3 := by simp [vHas, hx]
  obtain ⟨s, c, h', r', t1, t2, t3, t4⟩ := phas_tracks g.srcEquals E i r key h3 σ3 hr hrx ht hno hf
  refine ⟨fun s hs => dep s (Or.inl hs), s, h', r', c, ?_, t3, t4, dep s (Or.inr ?_)⟩
  · unfold To at t1 ⊢; rw [hvh]; exact t1
  · unfold reads at t2 ⊢; rw [hvh]; exact t2

/-- **`Object.keys` of the props with a spread of reactive state (component.props.spread).** The effect
  depends on [[Version]] of the state proxy, which the addition and the removal of a key change. -/
theorem keys_live {α : Type} (E : Env P) (A B : List (Entry P)) (o : M P (XJ P))
    (g : Graph (SV P)) (hv : g.variant = .spec) (e : Nat) (k : RK) (before : M P α) (rest : List PKey → M P Unit)
    (hge : g.eff e = react k (M.bind before (fun _ => M.bind (propsKeys E (A ++ .spread o :: B)) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P}
    (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1)
    {σ2 σ3 : Nat → SV P} {h2 h3 : H P} {ks : List PKey} (hA : To g.srcEquals (keysAll E A) σ1 h1 ks σ2 h2) {x : XJ P}
    {i : Nat} (ho : To g.srcEquals o σ2 h2 x σ3 h3) (hx : proxyOf E x = some i) {r : PR P} (hr : prxAt h3 i = some r)
    (hu : h3.untrack = false) (hn : r.version ∉ h3.owned) :
    Sig.src r.version ∈ sigs ((runEff g e st).effDeps e) := by
  refine reads_are_deps g hv e k before (fun _ => propsKeys E (A ++ .spread o :: B)) rest hge st h hc hp
    (keysAll_tracks _ E hA ?_)
  unfold keysE
  rw [reads_bind _ ho]
  exact List.mem_append_right _ (keys_tracks _ E x i hx r h3 σ3 hr hu hn)

/-! ### The `props` option of `mount` -/

/-- **The value of the option is the props object itself (component.mount.props):** every internal method of
  the props object of the root instance is that of the given object, so what the instance reads is
  what the object has at that read. -/
theorem mount_given (E : Env P) (v : XJ P) (σ : Nat → SV P) (h : H P) :
    To eq (mountObj (some v)) σ h v σ h ∧ (objProps E v).get = vGet E v ∧ (objProps E v).has = vHas E v ∧
      (objProps E v).keys = vKeys E v := ⟨To.pure_iff.mpr ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Without the option it is a new empty object (component.mount.props):** an object that did not exist, with
  no own property; `Object.keys` gives the empty list, and a name that %Object.prototype% does not
  have reads undefined. -/
theorem mount_empty (E : Env P) (hT : TLaws E.T) (σ : Nat → SV P) (h : H P) :
    ∃ v h', To eq (mountObj none) σ h v σ h' ∧ v = .ho h.objs.length ∧ h.objs[h.objs.length]? = none ∧
      (∀ k, tGop E h'.objs v k = none) ∧ To eq (objProps E v).keys σ h' [] σ h' ∧
      ∀ k, E.T.has E.T.objProto k = false →
        To eq ((objProps E v).has k) σ h' false σ h' ∧ To eq ((objProps E v).get k) σ h' .undef σ h' := by
  have hg : ∀ k, tGop E (h.objs ++ [HObj.ord false [] 0]) (.ho h.objs.length) k = none := by
    intro k; simp [tGop, propOf]
  have hpr : hoProto E (h.objs ++ [HObj.ord false [] 0]) h.objs.length = E.T.objProto := by simp [hoProto]
  refine ⟨.ho h.objs.length, { h with objs := h.objs ++ [.ord false [] 0] }, ⟨rfl, rfl⟩, rfl, by simp, hg, ?_, ?_⟩
  · constructor <;>
    simp [objProps, vKeys, M.bind_eq, M.bind, vOwnKeys, proxyOf, tKeys, M.pure, Prg.bind, vKeys.go, Prg.exec, M.pure_eq]
  · intro k hk
    have hh : tHas E (h.objs ++ [HObj.ord false [] 0]) (.ho h.objs.length) k = false := by
      simp [tHas, hg, hpr, hk]
    have hi : E.T.inh E.T.objProto k = none := by
      cases hi : E.T.inh E.T.objProto k with
      | none => rfl
      | some d => have := ((hT.inh_iff _ k).mp (by rw [hi]; rfl)).1; rw [hk] at this; cases this
    have hgp : E.T.gop E.T.objProto k = none := by
      cases hi : E.T.gop E.T.objProto k with
      | none => rfl
      | some d => have := hT.own_has _ _ _ hi; rw [hk] at this; cases this
    constructor
    · constructor <;> simp [objProps, vHas, proxyOf, hh, M.pure, Prg.exec]
    · constructor <;> simp [objProps, vGet, proxyOf, tGet, hg, tInh, hpr, hgp, hi, M.pure, Prg.exec]

/-- **A state proxy as the option (component.mount.props).** An effect of the instance that reads the prop
  `key` depends on the source of that key of the state proxy, which the proxy has from then on,
  whether it has the property or not; so a change of the property (`pset_reads`, `pdelete_reads`)
  updates the instance, which is kept (`update_reaches`). -/
theorem mount_live {α : Type} (E : Env P) (i : Nat) (key : PKey) (g : Graph (SV P)) (hv : g.variant = .spec)
    (e : Nat) (k : RK) (before : M P α) (rest : XJ P → M P Unit)
    (hge : g.eff e = react k (M.bind before (fun _ => M.bind ((objProps E (.prx i)).get key) rest)))
    (st : St (SV P)) (h : H P) (hc : st.src.val cell = .mem h) {b : α} {σ1 : Nat → SV P} {h1 : H P}
    (hp : To g.srcEquals before st.src.val (startRun k h) b σ1 h1) {r : PR P} (hr : prxAt h1 i = some r)
    (ht : Trackable E h1 r key) (hno : NotOwn h1 r key) (hf : Fresh h1 σ1) :
    ∃ s v h' r', To g.srcEquals ((objProps E (.prx i)).get key) σ1 h1 v σ1 h' ∧ prxAt h' i = some r' ∧
      srcOf r'.sources key = some s ∧ Sig.src s ∈ sigs ((runEff g e st).effDeps e) := by
  obtain ⟨s, v, h', r', t1, t2, t3, t4⟩ := pget_tracks g.srcEquals E i r key h1 σ1 hr ht hno hf
  exact ⟨s, v, h', r', t1, t3, t4, reads_are_deps g hv e k before (fun _ => (objProps E (.prx i)).get key) rest hge st h hc hp t2⟩

end SvelteReactivity.Pkg15Components04
