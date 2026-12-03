/-
  Annex D.1, reactivity values: theorems about state proxies (sec-state-proxies), state fields
  (sec-state-fields) and snapshots (sec-state-snapshot), and their consequences for the machine
  (`ValuesMachine.lean`).
-/
import SvelteReactivity.ValuesMachine

namespace SvelteReactivity.Values

set_option linter.unusedSectionVars false

variable {P : Type} [DecidableEq P] (E : Env P)

/-! ### Basic facts -/

/-- The Gets of a list of operations on sources: the sources that a reaction performing them
  depends on (step 4 of sec-get, AddDependency). -/
def gets : List (Act P) → List Nat
  | [] => []
  | .get i :: l => i :: gets l
  | _ :: l => gets l

/-- The Sets of a list of operations on sources (sec-set). -/
def sets : List (Act P) → List (Nat × Val P)
  | [] => []
  | .set i v :: l => (i, v) :: sets l
  | _ :: l => sets l

@[simp] theorem gets_append (l l' : List (Act P)) : gets (l ++ l') = gets l ++ gets l' := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [gets, ih]

@[simp] theorem sets_append (l l' : List (Act P)) : sets (l ++ l') = sets l ++ sets l' := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [sets, ih]

/-- A list of CreateSource operations (sec-createsource) of sources numbered at least `n`. -/
def Creates (n : Nat) (l : List (Act P)) : Prop := ∀ a ∈ l, ∃ i v, a = .create i v ∧ n ≤ i

theorem Creates.nil (n : Nat) : Creates n ([] : List (Act P)) := by simp [Creates]

theorem Creates.append {n : Nat} {l l' : List (Act P)} (h : Creates n l) (h' : Creates n l') :
    Creates n (l ++ l') := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · exact h' a ha

theorem Creates.mono {n m : Nat} {l : List (Act P)} (h : Creates m l) (hm : n ≤ m) : Creates n l :=
  fun a ha => let ⟨i, v, h1, h2⟩ := h a ha; ⟨i, v, h1, Nat.le_trans hm h2⟩

theorem Creates.gets {n : Nat} {l : List (Act P)} (h : Creates n l) : gets l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i, v, rfl, _⟩ := h a (by simp)
    simp only [Values.gets]
    exact ih (fun b hb => h b (by simp [hb]))

theorem Creates.sets {n : Nat} {l : List (Act P)} (h : Creates n l) : sets l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i, v, rfl, _⟩ := h a (by simp)
    simp only [Values.sets]
    exact ih (fun b hb => h b (by simp [hb]))

theorem applyσ_append (O : PrimOracle P) (σ : Nat → Val P) (l l' : List (Act P)) :
    applyσ O σ (l ++ l') = applyσ O (applyσ O σ l) l' := by
  simp [applyσ, List.foldl_append]

/-- CreateSource operations of sources numbered at least `n` leave the sources below `n`. -/
theorem Creates.applyσ_lt (O : PrimOracle P) {n : Nat} {l : List (Act P)} (h : Creates n l)
    (σ : Nat → Val P) (j : Nat) (hj : j < n) : applyσ O σ l j = σ j := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i, v, rfl, hi⟩ := h a (by simp)
    show applyσ O (stepσ O σ (.create i v)) l j = σ j
    rw [ih (fun b hb => h b (by simp [hb]))]
    simp [stepσ, fset, show j ≠ i by omega]

theorem val_append (c : Ctx P) (l : List (Act P)) :
    Ctx.val { c with acts := c.acts ++ l } E = applyσ E.O (c.val E) l := by
  simp [Ctx.val, applyσ_append]

/-- A context `c'` extends `c`: the objects of `c` are unchanged but for the proxy records that
  `c'` extends with new sources (CreatePropertySource), the memory and the numbering of sources
  only grow, and the operations of `c` are a prefix of those of `c'` (sec-createpropertysource). -/
structure Ext (c c' : Ctx P) : Prop where
  len : c.heap.length ≤ c'.heap.length
  nsrc : c.nsrc ≤ c'.nsrc
  acts : ∃ l, c'.acts = c.acts ++ l
  obj : ∀ a < c.heap.length, (∀ r, c.heap[a]? = some (.proxy r) → ∃ l, c'.heap[a]? = some (.proxy { r with sources := r.sources ++ l })) ∧
    (∀ o, c.heap[a]? = some o → (∀ r, o ≠ .proxy r) → c'.heap[a]? = some o)

theorem Ext.refl (c : Ctx P) : Ext c c :=
  ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], by simp⟩, fun a _ => ⟨fun r h => ⟨[], by simpa using h⟩, fun o h _ => h⟩⟩

theorem Ext.trans {c1 c2 c3 : Ctx P} (h1 : Ext c1 c2) (h2 : Ext c2 c3) : Ext c1 c3 := by
  refine ⟨Nat.le_trans h1.len h2.len, Nat.le_trans h1.nsrc h2.nsrc, ?_, ?_⟩
  · obtain ⟨l1, e1⟩ := h1.acts; obtain ⟨l2, e2⟩ := h2.acts
    exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩
  · intro a ha
    refine ⟨fun r hr => ?_, fun o ho hno => ?_⟩
    · obtain ⟨l1, e1⟩ := (h1.obj a ha).1 r hr
      obtain ⟨l2, e2⟩ := (h2.obj a (Nat.lt_of_lt_of_le ha h1.len)).1 _ e1
      exact ⟨l1 ++ l2, by simpa [List.append_assoc] using e2⟩
    · exact (h2.obj a (Nat.lt_of_lt_of_le ha h1.len)).2 o ((h1.obj a ha).2 o ho hno) hno

theorem Ext.newSrc (c : Ctx P) (v : Val P) : Ext c (c.newSrc v).2 :=
  ⟨Nat.le_refl _, by simp [Ctx.newSrc], ⟨_, rfl⟩, fun _ _ => ⟨fun r h => ⟨[], by simpa [Ctx.newSrc] using h⟩, fun _ h _ => h⟩⟩

theorem Ext.read (c : Ctx P) (i : Nat) : Ext c (c.read E i).2 :=
  ⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, fun _ _ => ⟨fun r h => ⟨[], by simpa [Ctx.read] using h⟩, fun _ h _ => h⟩⟩

theorem Ext.write (c : Ctx P) (i : Nat) (v : Val P) : Ext c (c.write E i v) :=
  ⟨Nat.le_refl _, Nat.le_refl _, ⟨_, rfl⟩, fun _ _ => ⟨fun r h => ⟨[], by simpa [Ctx.write] using h⟩, fun _ h _ => h⟩⟩

theorem Ext.alloc (c : Ctx P) (o : Obj P) : Ext c (c.alloc o).2 := by
  refine ⟨by simp [Ctx.alloc], Nat.le_refl _, ⟨[], by simp [Ctx.alloc]⟩, fun a ha => ⟨fun r h => ⟨[], ?_⟩, fun o' h _ => ?_⟩⟩
  · simp only [Ctx.alloc, List.append_nil]; rw [List.getElem?_append_left ha]; simpa using h
  · simp only [Ctx.alloc]; rw [List.getElem?_append_left ha]; exact h

theorem Ext.addSource (c : Ctx P) (p : Nat) (k : Key) (s : Nat) : Ext c (Values.addSource p k s c) := by
  unfold Values.addSource
  split
  · rename_i r hr
    refine ⟨by simp, Nat.le_refl _, ⟨[], by simp⟩, fun a ha => ⟨fun r' h => ?_, fun o h hno => ?_⟩⟩
    · by_cases hap : a = p
      · subst hap
        rw [hr] at h; cases h
        exact ⟨[(k, s)], by simp [List.getElem?_set_self ha]⟩
      · exact ⟨[], by simpa [List.getElem?_set_ne (Ne.symm hap)] using h⟩
    · by_cases hap : a = p
      · subst hap; rw [hr] at h; cases h; exact absurd rfl (hno r)
      · simpa [List.getElem?_set_ne (Ne.symm hap)] using h
  · exact Ext.refl c

/-- A context that only appends objects, sources and operations extends the context. -/
theorem Ext.of_append {c c' : Ctx P} (hs : List (Obj P)) (h1 : c'.heap = c.heap ++ hs)
    (h2 : c.nsrc ≤ c'.nsrc) (l : List (Act P)) (h3 : c'.acts = c.acts ++ l) : Ext c c' := by
  refine ⟨by simp [h1], h2, ⟨l, h3⟩, fun a ha => ⟨fun r h => ⟨[], ?_⟩, fun o h _ => ?_⟩⟩
  · rw [h1, List.getElem?_append_left ha]; simpa using h
  · rw [h1, List.getElem?_append_left ha]; exact h

theorem Ext.proxify (v : JV P) (c : Ctx P) : Ext c (Values.proxify E v c).2 := by
  unfold Values.proxify
  split
  · split
    · rename_i arr _ _ _
      cases arr
      · exact Ext.of_append _ (by simp [Ctx.newSrc, Ctx.alloc] <;> rfl) (by simp [Ctx.newSrc, Ctx.alloc] <;> rfl) _
          (by simp [Ctx.newSrc, Ctx.alloc] <;> rfl)
      · exact Ext.of_append _ (by simp [Ctx.newSrc, Ctx.alloc] <;> rfl) (by simp [Ctx.newSrc, Ctx.alloc]; omega) _
          (by simp [Ctx.newSrc, Ctx.alloc] <;> rfl)
    · exact Ext.refl c
  · exact Ext.refl c

/-- CreateStateProxy performs only CreateSource operations, of new sources. -/
theorem proxify_acts (v : JV P) (c : Ctx P) :
    ∃ l, (proxify E v c).2.acts = c.acts ++ l ∧ Creates c.nsrc l := by
  unfold proxify
  split
  · split
    · simp only
      split
      · refine ⟨[.create c.nsrc (.ver 0), .create (c.nsrc + 1) _],
          by simp [Ctx.newSrc, Ctx.alloc] <;> rfl, ?_⟩
        intro a ha; simp at ha; rcases ha with rfl | rfl
        · exact ⟨_, _, rfl, Nat.le_refl _⟩
        · exact ⟨_, _, rfl, Nat.le_succ _⟩
      · refine ⟨[.create c.nsrc (.ver 0)], by simp [Ctx.newSrc, Ctx.alloc] <;> rfl, ?_⟩
        intro a ha; simp at ha; subst ha; exact ⟨_, _, rfl, Nat.le_refl _⟩
    · exact ⟨[], by simp, Creates.nil _⟩
  · exact ⟨[], by simp, Creates.nil _⟩

/-- A context `c'` grows `c`: objects and operations are only appended, and sources only
  created (sec-createstateproxy). -/
def Grow (c c' : Ctx P) : Prop :=
  (∃ hs, c'.heap = c.heap ++ hs) ∧ c.nsrc ≤ c'.nsrc ∧ ∃ l, c'.acts = c.acts ++ l ∧ Creates c.nsrc l

theorem Grow.refl (c : Ctx P) : Grow c c := ⟨⟨[], by simp⟩, Nat.le_refl _, [], by simp, Creates.nil _⟩

theorem Grow.heap_lt {c c' : Ctx P} (h : Grow c c') {a : Nat} (ha : a < c.heap.length) :
    c'.heap[a]? = c.heap[a]? := by
  obtain ⟨⟨hs, e⟩, _⟩ := h
  rw [e, List.getElem?_append_left ha]

theorem Grow.proxify (v : JV P) (c : Ctx P) : Grow c (Values.proxify E v c).2 := by
  refine ⟨?_, (Ext.proxify E v c).nsrc, proxify_acts E v c⟩
  unfold Values.proxify
  split
  · split
    · rename_i arr _ _ _
      cases arr <;> exact ⟨_, by simp [Ctx.newSrc, Ctx.alloc] <;> rfl⟩
    · exact ⟨[], by simp⟩
  · exact ⟨[], by simp⟩

/-! ### CreateStateProxy (sec-createstateproxy) -/

/-- A primitive or `undefined` is returned as is, and nothing is created
  (state.proxy.non-proxyable). -/
theorem proxify_prim (c : Ctx P) (p : P) : proxify E (.prim p) c = (.prim p, c) ∧
    proxify E .undef c = (.undef, c) := by
  simp [proxify]

/-- A state proxy is returned as is (state.proxy.idempotent). -/
theorem proxify_proxy (c : Ctx P) (a : Nat) (r : PRec) (h : c.heap[a]? = some (.proxy r)) :
    proxify E (.obj a) c = (.obj a, c) := by
  simp [proxify, h]

/-- A class instance and an object that is not an ordinary object or array (a `Date`, a `Map`, a
  function, ...) are returned as is (state.proxy.non-proxyable). -/
theorem proxify_opaque (c : Ctx P) (a : Nat) (h : (∃ fs, c.heap[a]? = some (.inst fs)) ∨
    (∃ b, c.heap[a]? = some (.other b))) :
    proxify E (.obj a) c = (.obj a, c) := by
  rcases h with ⟨fs, h⟩ | ⟨b, h⟩ <;> simp [proxify, h]

/-- An ordinary object or array gives a new state proxy: a new object, distinct from its target
  and from every existing object (state.proxy.proxyable, state.proxy.distinct,
  state.proxy.identity), whose [[Target]] is the object, whose [[Version]] is a new source
  holding 0 and whose [[Sources]] has only `length` for an array, a new source holding the
  length. Creating it performs no Get and no Set, so it notifies no reaction. -/
theorem proxify_plain (c : Ctx P) (a : Nat) (arr : Bool) (props : List (Key × JV P)) (len : Nat)
    (h : c.heap[a]? = some (.plain arr props len)) :
    let (q, c') := proxify E (.obj a) c
    q = .obj c.heap.length ∧ a < c.heap.length ∧
    c'.proxyAt c.heap.length = some ⟨a, if arr then [(Key.length, c.nsrc + 1)] else [], c.nsrc, arr⟩ ∧
    c'.val E c.nsrc = .ver 0 ∧
    (arr = true → c'.val E (c.nsrc + 1) = .js (.prim (E.O.ofNat len))) ∧
    gets c'.acts = gets c.acts ∧ sets c'.acts = sets c.acts := by
  have ha : a < c.heap.length := by
    rcases Nat.lt_or_ge a c.heap.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  simp only [proxify, h]
  cases arr <;>
  simp [Ctx.newSrc, Ctx.alloc, Ctx.proxyAt, Ctx.val, applyσ, stepσ,
    gets, sets, ha, fset]

/-! ### StateProxyGet (sec-stateproxyget) -/

/-- The first source of a key in an extended map of sources. -/
theorem srcOf_append_none {l : List (Key × Nat)} {k : Key} (h : srcOf l k = none) (s : Nat) :
    srcOf (l ++ [(k, s)]) k = some s := by
  induction l with
  | nil => simp [srcOf]
  | cons x l ih =>
    obtain ⟨k', s'⟩ := x
    by_cases hk : k' = k
    · simp [srcOf, hk] at h
    · simp [srcOf, hk] at h ⊢; exact ih h

theorem srcOf_append_some {l : List (Key × Nat)} {k : Key} {s : Nat} (h : srcOf l k = some s)
    (l' : List (Key × Nat)) : srcOf (l ++ l') k = some s := by
  induction l with
  | nil => simp [srcOf] at h
  | cons x l ih =>
    obtain ⟨k', s'⟩ := x
    simp only [srcOf] at h
    simp only [List.cons_append, srcOf]
    split
    · simpa [*] using h
    · split at h
      · contradiction
      · exact ih h

/-- **Reading a property that has a source** performs one Get, of that source, and nothing else,
  and returns its value (`undefined` for `~missing~`) (state.proxy.get-tracking,
  state.proxy.get-missing). -/
theorem pget_src (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (s : Nat) (hp : c.proxyAt p = some r)
    (hs : srcOf r.sources k = some s) :
    pget E p k c = (decode (c.val E s), { c with acts := c.acts ++ [.get s] }) := by
  simp [pget, hp, hs, Ctx.read]

theorem proxyAt_lt {c : Ctx P} {p : Nat} {r : PRec} (hp : c.proxyAt p = some r) :
    p < c.heap.length ∧ c.heap[p]? = some (.proxy r) := by
  unfold Ctx.proxyAt at hp
  constructor
  · rcases Nat.lt_or_ge p c.heap.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hp; cases hp
  · split at hp <;> simp_all

/-- CreatePropertySource(P, key, initial) for a key without source: a new source, appended to
  [[Sources]] of the proxy; the other objects are unchanged, and only CreateSource operations are
  performed (the creation of the source, and of the proxy for the initial value). -/
theorem createProp_spec (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (hp : c.proxyAt p = some r) :
    let (s, c') := createProp E p r k c
    c.nsrc ≤ s ∧ c'.nsrc = s + 1 ∧ c'.proxyAt p = some { r with sources := r.sources ++ [(k, s)] } ∧
    (∃ l, c'.acts = c.acts ++ l ∧ Creates c.nsrc l) ∧ c.heap.length ≤ c'.heap.length ∧
    (∀ a < c.heap.length, a ≠ p → c'.heap[a]? = c.heap[a]?) := by
  obtain ⟨hpl, hpr⟩ := proxyAt_lt hp
  unfold createProp
  obtain ⟨init, c1, e1, g1⟩ : ∃ init c1, (if tgtHas c r.target k then
      (let (x, c) := proxify E (tgtGet E c r.target k) c; (Val.js x, c)) else (Val.missing, c)) = (init, c1) ∧
      Grow c c1 := by
    split
    · exact ⟨_, _, rfl, Grow.proxify E _ c⟩
    · exact ⟨_, _, rfl, Grow.refl c⟩
  rw [e1]
  obtain ⟨⟨hs, eh⟩, hn, l, el, hl⟩ := g1
  have hp1 : c1.heap[p]? = some (.proxy r) := by rw [eh, List.getElem?_append_left hpl]; exact hpr
  have hpl1 : p < c1.heap.length := by rw [eh]; simp; omega
  simp only [Ctx.newSrc, addSource, hp1]
  refine ⟨hn, by simp, ?_, ⟨l ++ [.create c1.nsrc init], by simp [el], ?_⟩, ?_, ?_⟩
  · simp [Ctx.proxyAt, List.getElem?_set_self hpl1]
  · exact Creates.append hl (by intro a ha; simp at ha; subst ha; exact ⟨_, _, rfl, hn⟩)
  · simp [eh]
  · intro a ha hap
    rw [List.getElem?_set_ne (Ne.symm hap), eh, List.getElem?_append_left ha]

/-- **StateProxyGet** (sec-stateproxyget): after the read, the key has a source `s`; the read
  returns the value of `s` (`undefined` for `~missing~`); its only Get is of `s`
  (state.proxy.get-tracking: a reaction depends on that property only); it performs no Set, so
  it notifies no reaction; and it changes no other object. -/
theorem pget_spec (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (hp : c.proxyAt p = some r) :
    let (v, c') := pget E p k c
    ∃ s l, srcOf ((c'.proxyAt p).getD r).sources k = some s ∧ v = decode (c'.val E s) ∧
      c'.acts = c.acts ++ l ∧ gets l = [s] ∧ sets l = [] ∧ c'.proxyAt p ≠ none ∧
      (∀ a < c.heap.length, a ≠ p → c'.heap[a]? = c.heap[a]?) := by
  unfold pget
  simp only [hp]
  cases hs : srcOf r.sources k with
  | some s =>
    simp only [Ctx.read]
    refine ⟨s, [.get s], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show srcOf ((c.proxyAt p).getD r).sources k = some s
      simp [hp, hs]
    · simp [Ctx.val, applyσ, stepσ]
    · rfl
    · rfl
    · rfl
    · show c.proxyAt p ≠ none
      simp [hp]
    · intros; trivial
  | none =>
    have h := createProp_spec E c p r k hp
    rcases hcp : createProp E p r k c with ⟨s, c1⟩
    rw [hcp] at h
    obtain ⟨_, _, hp1, ⟨l, el, hl⟩, _, hoth⟩ := h
    simp only [Ctx.read]
    refine ⟨s, l ++ [.get s], ?_, ?_, ?_, ?_, ?_, ?_, hoth⟩
    · show srcOf ((c1.proxyAt p).getD r).sources k = some s
      rw [hp1]; exact srcOf_append_none hs s
    · simp [Ctx.val, applyσ, stepσ]
    · simp [el]
    · simp [hl.gets, gets]
    · simp [hl.sets, sets]
    · show c1.proxyAt p ≠ none
      simp [hp1]

@[simp] theorem proxyAt_acts (c : Ctx P) (l : List (Act P)) (p : Nat) :
    Ctx.proxyAt { c with acts := l } p = c.proxyAt p := rfl

/-- **Repeated reads** of a property return the same value, and the second read performs only a
  Get of the same source: reading a plain object or array property twice returns the same state
  proxy (state.proxy.get-deep), and reading through a cycle returns the same proxies
  (state.proxy.cycle). -/
theorem pget_stable (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (hp : c.proxyAt p = some r) :
    let (v, c') := pget E p k c
    ∃ s, pget E p k c' = (v, { c' with acts := c'.acts ++ [.get s] }) := by
  have h := pget_spec E c p r k hp
  rcases hpg : pget E p k c with ⟨v, c'⟩
  rw [hpg] at h
  obtain ⟨s, l, hs, hv, _, _, _, hne, _⟩ := h
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hr'] at hs
  refine ⟨s, ?_⟩
  rw [pget_src E c' p r' k s hr' hs, hv]

/-- An assignment of a key other than `length` of an array is steps 6 to 11 of StateProxySet. -/
theorem pset_tail (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (v : JV P)
    (hp : c.proxyAt p = some r) (hk : ¬ (r.isArray = true ∧ k = Key.length)) :
    pset E p k v c = some (psetTail E p k v c) := by
  have hk' : (r.isArray && decide (k = Key.length)) = false := by
    cases h : r.isArray <;> simp_all
  unfold pset
  simp only [hp, hk']
  rfl

/-- **Assignment of a present property** (sec-stateproxyset, steps 7 and 10): when the key has a
  source whose value is not `~missing~`, and the value is not an ordinary object or array (it is
  stored as is), the assignment is exactly one Set of the source of the key: it notifies the
  reactions that read that property, and no reaction that only enumerates the keys
  (state.proxy.set-notify). -/
theorem pset_present (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (s : Nat) (v : JV P)
    (hp : c.proxyAt p = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = Key.length)) (hv : proxify E v c = (v, c))
    (hpres : c.val E s ≠ .missing) :
    pset E p k v c = some { c with acts := c.acts ++ [.set s (.js v)] } := by
  rw [pset_tail E c p r k v hp hk]
  simp only [psetTail, hp, hs, hv, Ctx.write]
  simp [hpres]

/-- **Assignment of a property that is absent** but has a source (it was deleted, or read before
  it existed): one Set of the source of the key, then, for a key of an array whose Number is an
  integral `n` at or beyond the length (step 10.a: an index, or another String such as `"01"`), a
  Set of `length` to `n + 1`, then a Set of [[Version]] (steps 7 and 10 of sec-stateproxyset):
  the reactions that read the property, the length or the keys are notified
  (state.proxy.set-notify, state.array.length). -/
theorem pset_absent (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (s : Nat) (v : JV P)
    (hp : c.proxyAt p = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = Key.length)) (hv : proxify E v c = (v, c))
    (hmiss : c.val E s = .missing) :
    ∃ l, pset E p k v c = some { c with acts := c.acts ++ ([.set s (.js v)] ++ l ++
      [.set r.version (bump (applyσ E.O (c.val E) ([.set s (.js v)] ++ l) r.version))]) } ∧
      (∀ a ∈ l, ∃ ls n, a = .set ls (.js (.prim (E.O.ofNat (n + 1)))) ∧
        srcOf r.sources Key.length = some ls ∧ k.num E.O = some n ∧ r.isArray = true) := by
  rw [pset_tail E c p r k v hp hk]
  simp only [psetTail, hp, hs, hv, Ctx.write, hmiss]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Option.some.injEq]
  split
  · rename_i n ls hn hls
    by_cases hc : (r.isArray && decide (n ≥ lenOf E (Ctx.val { c with acts := c.acts ++ [Act.set s (Val.js v)] } E) ls)) = true
    · simp only [hc, ↓reduceIte]
      refine ⟨[.set ls (.js (.prim (E.O.ofNat (n + 1))))], ?_, ?_⟩
      · simp [Ctx.val, applyσ_append]
      · intro a ha; simp at ha; subst ha
        refine ⟨ls, n, rfl, hls, hn, ?_⟩
        simp at hc; exact hc.1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨[], ?_, by simp⟩
      simp [Ctx.val, applyσ_append]
  · refine ⟨[], ?_, by simp⟩
    simp [Ctx.val, applyσ_append]

/-- **Deletion of a property that has a source** (sec-stateproxydelete, step 4): a Set of the
  source to `~missing~`, then a Set of [[Version]]: the reactions that read the property, tested
  it with `in` or enumerated the keys are notified (state.proxy.delete). The target object is
  not changed (state.proxy.target-unchanged): no object of the memory changes. -/
theorem pdelete_src (c : Ctx P) (p : Nat) (r : PRec) (k : Key) (s : Nat)
    (hp : c.proxyAt p = some r) (hs : srcOf r.sources k = some s) :
    pdelete E p k c = { c with acts := c.acts ++ [.set s .missing,
      .set r.version (bump (σset E.O (c.val E) s .missing r.version))] } := by
  simp [pdelete, hp, hs, Ctx.write, Ctx.val, applyσ, stepσ]

/-- **Enumeration of the keys** (sec-stateproxyownkeys): [[OwnPropertyKeys]] performs one Get,
  of [[Version]], and nothing else (state.proxy.ownkeys). -/
theorem pownKeys_gets (c : Ctx P) (p : Nat) (r : PRec) (hp : c.proxyAt p = some r) :
    (pownKeys E p c).2 = { c with acts := c.acts ++ [.get r.version] } := by
  simp [pownKeys, hp, Ctx.read]

/-! ### State fields (sec-state-fields-runtime-client) -/

/-- The getter of a state field performs one Get, of the source of the field of this instance
  (state.field.reactive, state.field.per-instance). -/
theorem fget_src (c : Ctx P) (a : Nat) (fs : List (String × Nat × Bool)) (f : String) (s : Nat)
    (raw : Bool) (ha : c.heap[a]? = some (.inst fs)) (hf : fieldOf fs f = some (s, raw)) :
    fget E a f c = (decode (c.val E s), { c with acts := c.acts ++ [.get s] }) := by
  simp [fget, ha, hf, Ctx.read]

/-- The setter of a `$state.raw` field is one Set of its source with the value as is; the setter
  of a `$state` field is one Set of its source with CreateStateProxy of the value, after the
  CreateSource operations of the new proxy (state.field.proxy, state.field.reactive). -/
theorem fieldSet_src (c : Ctx P) (a : Nat) (fs : List (String × Nat × Bool)) (f : String) (s : Nat)
    (raw : Bool) (v : JV P) (ha : c.heap[a]? = some (.inst fs)) (hf : fieldOf fs f = some (s, raw)) :
    (raw = true → fieldSet E a f v c = { c with acts := c.acts ++ [.set s (.js v)] }) ∧
    (raw = false → ∃ l, fieldSet E a f v c =
      { (proxify E v c).2 with acts := c.acts ++ l ++ [.set s (.js (proxify E v c).1)] } ∧ Creates c.nsrc l) := by
  constructor
  · intro hr; subst hr; simp [fieldSet, ha, hf, Ctx.write]
  · intro hr; subst hr
    obtain ⟨l, hl, hc⟩ := proxify_acts E v c
    refine ⟨l, ?_, hc⟩
    simp only [fieldSet, ha, hf, Ctx.write]
    rcases hpx : proxify E v c with ⟨pv, c1⟩
    rw [hpx] at hl
    simp only at hl
    simp [hl]

/-! ### Snapshots (sec-snapshot) -/

/-- The snapshot of a primitive or of `undefined` is the value itself, and reads nothing
  (state.snapshot.structured-clone for primitives). -/
theorem snapshot_prim (c : Ctx P) (inR warn : Bool) (v : JV P) (hv : ∀ a, v ≠ .obj a) :
    snapshot E inR warn v c = ((v, false), c) := by
  cases v with
  | undef => simp [snapshot, clone]
  | prim _ => simp [snapshot, clone]
  | obj a => exact absurd rfl (hv a)

/-! ### Proxies on the machine -/

section machine
variable {g : Graph (Val P)} {O : PrimOracle P}

theorem set_live (st : St (Val P)) (i : Nat) (v : Val P) (e : Nat) :
    (set g st i v).live e = st.live e ∧ (set g st i v).held = st.held := by
  refine ⟨?_, set_held g st i v⟩
  unfold set; split <;> rfl

theorem set_effDependsOn (st : St (Val P)) (i : Nat) (v : Val P) (s : Sig) (e : Nat) :
    EffDependsOn (set g st i v) s e ↔ EffDependsOn st s e := by
  obtain ⟨_, _, _, hdeps, _, heff, _, _⟩ := set_ds g st i v
  unfold EffDependsOn
  rw [heff]
  constructor
  · rintro ⟨d, hd, h | ⟨j, hj, hdj⟩⟩
    · exact ⟨d, hd, Or.inl h⟩
    · refine ⟨d, hd, Or.inr ⟨j, hj, ?_⟩⟩
      have : ∀ {k}, DependsOn (set g st i v).ds s k → DependsOn st.ds s k := by
        intro k h
        induction h with
        | direct hm hs => exact .direct (by rwa [hdeps] at hm) hs
        | trans hm hs _ ih => exact .trans (by rwa [hdeps] at hm) hs ih
      exact this hdj
  · rintro ⟨d, hd, h | ⟨j, hj, hdj⟩⟩
    · exact ⟨d, hd, Or.inl h⟩
    · refine ⟨d, hd, Or.inr ⟨j, hj, ?_⟩⟩
      have : ∀ {k}, DependsOn st.ds s k → DependsOn (set g st i v).ds s k := by
        intro k h
        induction h with
        | direct hm hs => exact .direct (by rwa [hdeps]) hs
        | trans hm hs _ ih => exact .trans (by rwa [hdeps]) hs ih
      exact this hdj

/-- The operation `p[k] = v` at the top level, on a key with a present source, is one Set. -/
theorem perform_set_present (x : XSt P) (p : Nat) (r : PRec) (k : Key)
    (s : Nat) (v : JV P) (hp : x.ctx.proxyAt p = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = Key.length)) (hv : proxify (x.env O) v x.ctx = (v, x.ctx))
    (hpres : x.base.src.val s ≠ .missing) :
    (x.perform g O (fun E => (TopOp.set p k v).run E)).base = set g x.base s (.js v) := by
  have hval : x.ctx.val (x.env O) s = x.base.src.val s := rfl
  have := pset_present (x.env O) x.ctx p r k s v hp hs hk hv (by rw [hval]; exact hpres)
  simp only [XSt.perform, TopOp.run, this, Option.getD_some]
  rfl

/-- **Theorem P (assignment notifies the readers of the property).** In a state of the extended
  system, assigning `p[k] = v` from outside any reaction, where `k` is present and has a source
  `s`, and `v` is a value that changes it, leaves every live effect that depends on `s` (directly
  or through deriveds), and that no dropped batch holds, not clean and scheduled
  (state.proxy.set-notify, through Theorem E'). -/
theorem xset_schedules (hgr : g.Acyclic) (hrm : g.Std) (hO : ValEq O g) {x : XSt P}
    (hx : XReach g O x) (p : Nat) (r : PRec) (k : Key) (s : Nat) (v : JV P)
    (hp : x.ctx.proxyAt p = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = Key.length)) (hv : proxify (x.env O) v x.ctx = (v, x.ctx))
    (hpres : x.base.src.val s ≠ .missing) (hch : valEq O (.js v) (x.base.src.val s) = false)
    (e : Nat) (he : e < g.nEff) (hl : x.base.live e = true) (hh : e ∉ x.base.held)
    (hd : EffDependsOn x.base (.src s) e) :
    let y := x.perform g O (fun E => (TopOp.set p k v).run E)
    y.base.effStatus e ≠ .clean ∧ e ∈ y.base.sched := by
  simp only
  rw [perform_set_present x p r k s v hp hs hk hv hpres]
  refine propagation_effects hgr hrm (xreach_base hx) s (.js v) ?_ e he hl hh hd
  simp [Graph.srcEquals, show g.srcEq = _ from hO, hch]

/-- **Theorem P' (assignment notifies no other reaction).** Assigning `p[k] = v` as in Theorem P
  changes the status of no effect that does not depend on the source of `k`, and schedules none:
  a reaction that read other properties of the proxy, or enumerated its keys, does not re-run
  (state.proxy.get-tracking, through Theorem E''). -/
theorem xset_exact (x : XSt P) (p : Nat) (r : PRec) (k : Key) (s : Nat)
    (v : JV P) (hp : x.ctx.proxyAt p = some r) (hs : srcOf r.sources k = some s)
    (hk : ¬ (r.isArray = true ∧ k = Key.length)) (hv : proxify (x.env O) v x.ctx = (v, x.ctx))
    (hpres : x.base.src.val s ≠ .missing) (e : Nat) (hd : ¬ EffDependsOn x.base (.src s) e) :
    let y := x.perform g O (fun E => (TopOp.set p k v).run E)
    y.base.effStatus e = x.base.effStatus e ∧ (e ∈ y.base.sched → e ∈ x.base.sched) := by
  simp only
  rw [perform_set_present x p r k s v hp hs hk hv hpres]
  exact (propagation_exact x.base s (.js v)).2 e hd

/-- The operation `delete p[k]` at the top level, on a key with a source, is a Set of the source
  to `~missing~` and a Set of [[Version]]. -/
theorem perform_delete (x : XSt P) (p : Nat) (r : PRec) (k : Key) (s : Nat)
    (hp : x.ctx.proxyAt p = some r) (hs : srcOf r.sources k = some s) :
    (x.perform g O (fun E => (TopOp.delete p k).run E)).base =
      set g (set g x.base s .missing) r.version (bump (σset O x.base.src.val s .missing r.version)) := by
  simp only [XSt.perform, TopOp.run, pdelete_src (x.env O) x.ctx p r k s hp hs]
  rfl

/-- **Theorem P'' (deletion notifies the readers of the keys).** In a state of the extended
  system, `delete p[k]` for a key with a source leaves every live effect that depends on the
  [[Version]] of `p` (a reaction that enumerated its keys, sec-stateproxyownkeys) not clean and
  scheduled, unless a dropped batch holds it (state.proxy.delete, state.proxy.ownkeys). -/
theorem xdelete_schedules_keys (hgr : g.Acyclic) (hrm : g.Std) (hO : ValEq O g) {x : XSt P}
    (hx : XReach g O x) (p : Nat) (r : PRec) (k : Key) (s : Nat)
    (hp : x.ctx.proxyAt p = some r) (hs : srcOf r.sources k = some s)
    (e : Nat) (he : e < g.nEff) (hl : x.base.live e = true) (hh : e ∉ x.base.held)
    (hd : EffDependsOn x.base (.src r.version) e) :
    let y := x.perform g O (fun E => (TopOp.delete p k).run E)
    y.base.effStatus e ≠ .clean ∧ e ∈ y.base.sched := by
  simp only
  rw [perform_delete x p r k s hp hs]
  have hr1 : Reachable g (set g x.base s .missing) := .set s .missing (xreach_base hx)
  obtain ⟨hl1, hh1⟩ := set_live (g := g) x.base s .missing e
  refine propagation_effects hgr hrm hr1 r.version _ ?_ e he (by rw [hl1]; exact hl)
    (by rw [hh1]; exact hh) ((set_effDependsOn x.base s .missing _ e).2 hd)
  have hv : (set g x.base s .missing).src.val r.version = σset O x.base.src.val s .missing r.version := by
    rw [set_src_val O g hO]
  simp only [Graph.srcEquals, show g.srcEq = _ from hO, hv]
  cases σset O x.base.src.val s .missing r.version <;> simp [bump, valEq]

/-- The sources that a list of operations writes: the Sets (sec-internalset) and the
  CreateSource operations (sec-createsource), in order. -/
def written : List (Act P) → List Nat
  | [] => []
  | .get _ :: l => written l
  | .set i _ :: l => i :: written l
  | .create i _ :: l => i :: written l

@[simp] theorem written_append (l l' : List (Act P)) : written (l ++ l') = written l ++ written l' := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [written, ih]

/-- One operation on sources that writes no source the effect depends on changes neither its
  status nor whether it is scheduled, nor what it depends on (Theorem E'' of Annex D.1 for each
  Set; a Get outside a reaction changes nothing, step 1 of sec-get). -/
theorem runAct_exact (st : St (Val P)) (a : Act P) (e : Nat)
    (h : ∀ i ∈ written [a], ¬ EffDependsOn st (.src i) e) :
    (runAct g st a).effStatus e = st.effStatus e ∧ (e ∈ (runAct g st a).sched → e ∈ st.sched) ∧
    (∀ s, EffDependsOn (runAct g st a) s e ↔ EffDependsOn st s e) := by
  cases a with
  | get i => exact ⟨rfl, id, fun _ => Iff.rfl⟩
  | set i v =>
    have hd := h i (by simp [written])
    obtain ⟨h1, h2⟩ := (propagation_exact (g := g) st i v).2 e hd
    exact ⟨h1, h2, fun s => set_effDependsOn st i v s e⟩
  | create i v =>
    have hd := h i (by simp [written])
    obtain ⟨h1, h2⟩ := (propagation_exact (g := g) st i .missing).2 e hd
    have hd' : ¬ EffDependsOn (set g st i .missing) (.src i) e :=
      fun h' => hd ((set_effDependsOn st i .missing _ e).1 h')
    obtain ⟨h3, h4⟩ := (propagation_exact (g := g) (set g st i .missing) i v).2 e hd'
    refine ⟨h3.trans h1, fun hm => h2 (h4 hm), fun s => ?_⟩
    exact (set_effDependsOn (set g st i .missing) i v s e).trans (set_effDependsOn st i .missing s e)

/-- A list of operations on sources that writes no source the effect depends on changes neither
  its status nor whether it is scheduled (Theorem E'' of Annex D.1, for each Set in turn). -/
theorem runActs_exact (e : Nat) : ∀ (l : List (Act P)) (st : St (Val P)),
    (∀ i ∈ written l, ¬ EffDependsOn st (.src i) e) →
    (runActs g st l).effStatus e = st.effStatus e ∧ (e ∈ (runActs g st l).sched → e ∈ st.sched)
  | [], _, _ => ⟨rfl, id⟩
  | a :: l, st, h => by
    have ha := runAct_exact (g := g) st a e (fun i hi => h i (by
      cases a <;> simp_all [written]))
    have hl : ∀ i ∈ written l, ¬ EffDependsOn (runAct g st a) (.src i) e := by
      intro i hi hd
      refine h i ?_ ((ha.2.2 _).1 hd)
      cases a <;> simp [written, hi]
    obtain ⟨h1, h2⟩ := runActs_exact e l (runAct g st a) hl
    exact ⟨h1.trans ha.1, fun hm => ha.2.1 (h2 hm)⟩

/-- **Theorem P' for every operation.** An operation of the reactive layer performed at the top
  level (any function on contexts, among them those of `TopOp`) that writes no source an effect
  depends on (directly or through deriveds) changes neither the status of that effect nor
  whether it is scheduled (sec-markreactions: only the reactions of a written source are
  marked). In particular a CreateSource of a source that no effect depends on schedules nothing
  (`runAct` performs it as two Sets). -/
theorem xperform_exact (x : XSt P) (f : Env P → Ctx P → Ctx P) (e : Nat)
    (h : ∀ i ∈ written (f (x.env O) x.ctx).acts, ¬ EffDependsOn x.base (.src i) e) :
    let y := x.perform g O f
    y.base.effStatus e = x.base.effStatus e ∧ (e ∈ y.base.sched → e ∈ x.base.sched) :=
  runActs_exact e _ x.base h

/-- An effect whose dependencies are all one source `w` (for example an effect whose only read of
  a state proxy is `Reflect.ownKeys`, which reads [[Version]] only, `pownKeys_gets`) depends on no
  other source. -/
theorem effDependsOn_only (st : St (Val P)) (e w i : Nat)
    (honly : ∀ d ∈ st.effDeps e, d.sig = .src w) (hi : i ≠ w) : ¬ EffDependsOn st (.src i) e := by
  rintro ⟨d, hd, h | ⟨j, hj, _⟩⟩
  · rw [honly d hd] at h; cases h; exact hi rfl
  · rw [honly d hd] at hj; cases hj

end machine

end SvelteReactivity.Values
