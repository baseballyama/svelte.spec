/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): further properties of the internal
  methods of a state proxy and of Clone: enumerating the keys depends only on [[Version]]
  (state.proxy.ownkeys), an object assigned to `length` is converted by calling ToPrimitive twice
  (ToUint32, then ToNumber), descriptors that are not plain writable data are rejected before
  anything is written (state.proxy.define-fixed), and a `Map` is copied shallowly by Clone, so
  that a snapshot can contain a state proxy.

  Clause references: sec-stateproxyownkeys, sec-stateproxyset, sec-stateproxydefineownproperty,
  sec-snapshot-clone, sec-snapshot, sec-state-snapshot.
-/
import SvelteReactivity.StateExtWF
import SvelteReactivity.StateExtSnapshot

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### Operations that perform no Get -/

/-- A program that performs no Get on any path: it adds no dependency (sec-get). -/
def Prg.NoGet {S α : Type} : Prg S α → Prop
  | .ret _ => True
  | .get _ _ => False
  | .peek _ k => ∀ v, Prg.NoGet (k v)
  | .set _ _ k => Prg.NoGet k

theorem Prg.NoGet.bind {S α β : Type} {f : α → Prg S β} (hf : ∀ a, (f a).NoGet) :
    ∀ (p : Prg S α), p.NoGet → (p.bind f).NoGet
  | .ret _, _ => hf _
  | .get _ _, h => h.elim
  | .peek _ k, h => fun v => Prg.NoGet.bind hf (k v) (h v)
  | .set _ _ k, h => Prg.NoGet.bind hf k h

theorem Prg.NoGet.tracked {S α : Type} (eq : Nat → S → S → Bool) :
    ∀ (σ : Nat → S) (p : Prg S α), p.NoGet → Prg.Act.tracked (p.exec eq σ).2.1 = []
  | _, .ret _, _ => rfl
  | _, .get _ _, h => h.elim
  | σ, .peek s k, h => by simp only [Prg.exec, Prg.Act.tracked]; exact Prg.NoGet.tracked eq σ (k (σ s)) (h _)
  | σ, .set s v k, h => by simp only [Prg.exec, Prg.Act.tracked]; exact Prg.NoGet.tracked eq _ k h

/-- An operation that performs no Get, from any memory (sec-get). -/
def NoGet {α : Type} (m : M P α) : Prop := ∀ h, (m h).NoGet

theorem NoGet.pure {α : Type} (a : α) : NoGet (M.pure a : M P α) := fun _ => trivial
theorem NoGet.throw {α : Type} (e : Err) : NoGet (M.throw e : M P α) := fun _ => trivial
theorem NoGet.peekS (s : Nat) : NoGet (M.peekS s : M P (SV P)) := fun _ _ => trivial

theorem NoGet.bind {α β : Type} {m : M P α} {f : α → M P β} (hm : NoGet m) (hf : ∀ a, NoGet (f a)) :
    NoGet (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.NoGet.bind (fun r => ?_) (m h) (hm h)
  cases r with
  | ok a h' => exact hf a h'
  | err e h' => trivial

theorem NoGet.presentKeys (r : PR P) (h : H P) : ∀ ks, NoGet (presentKeys r h ks : M P (List PKey))
  | [] => NoGet.pure _
  | k :: ks => by
    unfold StateExt.presentKeys
    cases hs : srcOf r.sources k with
    | none =>
      exact NoGet.bind (NoGet.pure _) (fun keep => NoGet.bind (NoGet.presentKeys r h ks) (fun _ => NoGet.pure _))
    | some s =>
      exact NoGet.bind (NoGet.peekS s) (fun _ => NoGet.bind (NoGet.pure _)
        (fun keep => NoGet.bind (NoGet.presentKeys r h ks) (fun _ => NoGet.pure _)))

theorem NoGet.addedKeys (E : Env P) (h : H P) (t : XJ P) : ∀ l, NoGet (addedKeys E h t l : M P (List PKey))
  | [] => NoGet.pure _
  | (k, s) :: l => by
    unfold StateExt.addedKeys
    simp only [M.bind_eq, M.pure_eq]
    exact NoGet.bind (NoGet.peekS s) (fun _ => NoGet.bind (NoGet.addedKeys E h t l) (fun _ => NoGet.pure _))

/-- **Enumerating the keys (state.proxy.ownkeys, sec-stateproxyownkeys).** The [[OwnPropertyKeys]]
  trap of a state proxy (`Reflect.ownKeys`), evaluated by a reaction outside `untrack` on a proxy
  that the run did not create, reads [[Version]] with Get and nothing else: with Theorem D
  (`react_run_deps`) the reaction depends on [[Version]] only, so adding or deleting a key (which
  increments it) re-runs it and assigning an existing key does not. `Object.keys` (`vKeys`) also
  calls [[GetOwnProperty]] for each String key, which reads the source of that key; this theorem
  is not about it. -/
theorem pownKeys_tracked (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P) (h : H P)
    (i : Nat) (r : PR P) (hr : prxAt h i = some r) (hu : h.untrack = false) (ho : r.version ∉ h.owned) :
    Prg.Act.tracked ((pownKeys E i h).exec eq σ).2.1 = [r.version] := by
  have hng : NoGet (fun h' : H P =>
      M.bind (presentKeys r h (tKeys E h.objs r.target)) (fun tk =>
        M.bind (addedKeys E h r.target r.sources) (fun ak =>
          if E.inv.keys (tExt E r.target) (tDescs E h.objs r.target) (tk ++ ak) then M.pure (tk ++ ak)
          else M.throw .typeError)) h') :=
    fun h' => NoGet.bind (NoGet.presentKeys r h _) (fun tk => NoGet.bind (NoGet.addedKeys E h _ _)
      (fun ak => by
        intro h''
        by_cases hc : E.inv.keys (tExt E r.target) (tDescs E h.objs r.target) (tk ++ ak) = true
        · simp only [hc, ↓reduceIte]; trivial
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; trivial)) h'
  have hpk : pownKeys E i h = Prg.get r.version (fun v =>
      M.bind (presentKeys r h (tKeys E h.objs r.target)) (fun tk =>
        M.bind (addedKeys E h r.target r.sources) (fun ak =>
          if E.inv.keys (tExt E r.target) (tDescs E h.objs r.target) (tk ++ ak) then M.pure (tk ++ ak)
          else M.throw .typeError)) h) := by
    simp only [pownKeys, hr, M.bind_eq, M.pure_eq, M.bind, getS, hu, ho, Bool.false_eq_true, false_or,
      ↓reduceIte, Prg.bind]
    rfl
  rw [hpk]
  simp only [Prg.exec, Prg.Act.tracked]
  rw [Prg.NoGet.tracked eq σ _ (hng h)]

/-! ### ToPrimitive of an object assigned to `length` -/

/-- **An object assigned to `length` is converted (sec-stateproxyset steps 5.a to 5.d,
  state.array.length-coercion).** When ToPrimitive of the object returns the primitive `q` (its
  `valueOf`, say, which records a call in the log), the conversion calls it exactly twice (once by
  ToUint32 and once by ToNumber) and, when the two agree, the result is ToUint32(q). That step 5
  then stores this number and not the object is not part of the statement. -/
theorem toLen_obj (E : Env P) (v : XJ P) (hv : ∀ p, v ≠ .prim p) (hu : v ≠ .undef) (q : P) (x : String)
    (hp : ∀ h : H P, E.toPrim v h = .ret (.ok q { h with log := h.log ++ [x] }))
    (hn : E.O.numIs q (E.O.toU32 q) = true) (h : H P) :
    toLen E v h = .ret (.ok (E.O.toU32 q) { h with log := h.log ++ [x, x] }) := by
  have : toLen E v = (do
      let p1 ← E.toPrim v
      let p2 ← E.toPrim v
      if E.O.numIs p2 (E.O.toU32 p1) then pure (E.O.toU32 p1) else M.throw .rangeError) := by
    unfold toLen
    cases v with
    | prim p => exact absurd rfl (hv p)
    | undef => exact absurd rfl hu
    | _ => rfl
  rw [this]
  simp [M.bind, hp, Prg.bind, hn, M.pure, pure]

/-- If ToNumber and ToUint32 of the primitive disagree (for example `1.5` or `-1`), the assignment
  throws a RangeError after the two calls (step 5.c). -/
theorem toLen_obj_range (E : Env P) (v : XJ P) (hv : ∀ p, v ≠ .prim p) (hu : v ≠ .undef) (q : P) (x : String)
    (hp : ∀ h : H P, E.toPrim v h = .ret (.ok q { h with log := h.log ++ [x] }))
    (hn : E.O.numIs q (E.O.toU32 q) = false) (h : H P) :
    toLen E v h = .ret (.err .rangeError { h with log := h.log ++ [x, x] }) := by
  have : toLen E v = (do
      let p1 ← E.toPrim v
      let p2 ← E.toPrim v
      if E.O.numIs p2 (E.O.toU32 p1) then pure (E.O.toU32 p1) else M.throw .rangeError) := by
    unfold toLen
    cases v with
    | prim p => exact absurd rfl (hv p)
    | undef => exact absurd rfl hu
    | _ => rfl
  rw [this]
  simp [M.bind, hp, Prg.bind, hn, M.throw, pure]

/-! ### Descriptors -/

/-- **Fixed descriptors (state.proxy.define-fixed, step 1 of
  sec-stateproxydefineownproperty).** `Object.defineProperty` on a state proxy with an accessor
  descriptor, a descriptor without a value, or one whose `writable`, `enumerable` or `configurable`
  is false throws `state_descriptors_fixed` before anything is read or written: the program is a
  bare result, and the memory is unchanged. -/
theorem pdefine_fixed (E : Env P) (h : H P) (i : Nat) (r : PR P) (k : PKey) (d : DIn P)
    (hr : prxAt h i = some r)
    (hd : d.value = none ∨ d.accessor = true ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false) :
    pdefine E i k d h = .ret (.err (.rt "state_descriptors_fixed") h) := by
  unfold pdefine
  rw [hr]
  cases hv : d.value with
  | none => rfl
  | some v =>
    have : d.accessor = true ∨ d.c = some false ∨ d.e = some false ∨ d.w = some false := by
      rcases hd with hd | hd
      · rw [hv] at hd; exact absurd hd (by simp)
      · exact hd
    simp only [this, ↓reduceIte, M.throw_app]

/-! ### Snapshots of Map and Set -/

/-- **Clone copies a `Map` shallowly (step 1.b of sec-snapshot-clone).** The copy of a value whose
  kind is `Map` (not yet cloned) is a new object whose entries are those of the original value,
  unchanged: Clone is not applied to them. Consequently, if the original `Map` holds a state proxy,
  so does the snapshot: `$state.snapshot(new Map([[1, p.inner]])).get(1) === p.inner`. -/
theorem clone_map (E : Env P) (fuel : Nat) (v orig : XJ P) (cl : List (XJ P × XJ P)) (unc : Nat) (h : H P)
    (hu : v ≠ .undef) (hp : ∀ q, v ≠ .prim q) (hc : clLookup cl v = none) (hk : vKind E h v = some .map) :
    clone E (fuel + 1) v orig (cl, unc) h =
      .ret (.ok (.ho h.objs.length, (cl, unc)) { h with objs := h.objs ++ [.mapOf v] }) := by
  cases v with
  | undef => exact absurd rfl hu
  | prim q => exact absurd rfl (hp q)
  | _ => simp [clone, hc, hk, M.bind, allocObj, M.pure, Prg.bind]

/-- The same for `Set` (step 1.c of sec-snapshot-clone). -/
theorem clone_set (E : Env P) (fuel : Nat) (v orig : XJ P) (cl : List (XJ P × XJ P)) (unc : Nat) (h : H P)
    (hu : v ≠ .undef) (hp : ∀ q, v ≠ .prim q) (hc : clLookup cl v = none) (hk : vKind E h v = some .set) :
    clone E (fuel + 1) v orig (cl, unc) h =
      .ret (.ok (.ho h.objs.length, (cl, unc)) { h with objs := h.objs ++ [.setOf v] }) := by
  cases v with
  | undef => exact absurd rfl hu
  | prim q => exact absurd rfl (hp q)
  | _ => simp [clone, hc, hk, M.bind, allocObj, M.pure, Prg.bind]

/-! ### Nested proxies created by a reaction (spec defect) -/

/-- **The defect of step 4.a of sec-stateproxyget, as written.** CreateStateProxy evaluated by the
  running reaction (`own` true: step 3 of sec-createsource applies to every running reaction when
  experimental async mode is off) creates an array proxy whose `length` source is an owned source of
  that reaction; Get of an owned source records no dependency (sec-reactivity-owned-sources). So,
  as the spec is written, `$effect(() => p.a.length)` with `p.a` first read in the effect never
  depends on the length and is not re-run by `p.a.push(4)`; the reference implementation re-runs
  it. -/
theorem nested_length_owned (E : Env P) (t : XJ P) (h : H P) :
    ∃ h', mkProxyO E true t true h = .ret (.ok (.prx h.prx.length) h') ∧ h.nsrc + 1 ∈ h'.owned := by
  simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, ↓reduceIte]
  exact ⟨_, rfl, by simp⟩

/-- With the correction the model makes (CreateStateProxy of step 4.a evaluated as if by the
  reaction in which `P` was created, as CreatePropertySource already does), a nested proxy read for
  the first time by a reaction that did not create `P` has no owned source, so the reaction depends
  on what it reads through it. -/
theorem nested_length_unowned (E : Env P) (t : XJ P) (h : H P) (born : Nat) (hb : born ≠ h.run) :
    ∃ h', mkProxyO E (ownAs h born) t true h = .ret (.ok (.prx h.prx.length) h') ∧ h'.owned = h.owned := by
  have : ownAs h born = false := by simp [ownAs, hb]
  rw [this]
  simp only [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, ↓reduceIte,
    Bool.false_eq_true]
  exact ⟨_, rfl, rfl⟩

end SvelteReactivity.StateExt
