/-
  Annex D.1, state extension, internal methods (sec-annex-d-lean-state-int): the well-formedness of
  the memory (`WF`, `StateExtWF.lean`) is kept by every internal method of a state proxy, by the
  operations of the language on values, by `untrack`, and by Clone and Snapshot, on every path and
  for all values of the sources, provided that the user functions they call do (`EnvGood`).

  `StateExtWF.lean` proved it for CreateSource, CreatePropertySource and CreateStateProxy only. A
  well-formed memory is one in which every state proxy has a target that CreateStateProxy proxies
  (an ordinary object or array of the kind of [[IsArray]]), whose [[Version]] and [[Sources]] are
  sources of the runtime, pairwise distinct; `Mono` says that no proxy record and no object is
  lost or changes its kind, [[Sources]] only grows and the next source never decreases.

  Clause references: sec-state-proxy-records, sec-createstateproxy, sec-createpropertysource,
  sec-createsource, sec-checkmutation, sec-stateproxyget, sec-stateproxyset,
  sec-inheritedwriteignored, sec-stateproxyhas, sec-stateproxygetownproperty,
  sec-stateproxydefineownproperty, sec-stateproxydelete, sec-stateproxyownkeys,
  sec-stateproxysetprototypeof, sec-state-variables, sec-untrack, sec-snapshot, sec-snapshot-clone.
-/
import SvelteReactivity.StateExtFresh

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- `pure a` of the monad of operations, applied to a memory, returns `a` and the memory (the
  instance path of `do` blocks) (sec-annex-d-lean-state-int). -/
@[simp] theorem M.pureStd_app {α : Type} (a : α) (h : H P) :
    @Pure.pure (M P) (@Applicative.toPure _ (@Monad.toApplicative _ M.instMonad)) α a h = .ret (.ok a h) :=
  rfl

/-- The run of an operation satisfies what every path of it satisfies (sec-annex-d-lean-state-int). -/
theorem Prg.All.exec {S α : Type} {Q : α → Prop} (eq : Nat → S → S → Bool) :
    ∀ (σ : Nat → S) (p : Prg S α), p.All Q → Q (p.exec eq σ).1
  | _, .ret _, h => h
  | σ, .get s k, h => Prg.All.exec eq σ (k (σ s)) (h _)
  | σ, .peek s k, h => Prg.All.exec eq σ (k (σ s)) (h _)
  | σ, .set s v k, h => Prg.All.exec eq _ k h

/-- The user functions that the internal methods call (getters, setters, `toJSON`, ToPrimitive)
  keep the memory well formed and only make it grow. A hypothesis about the program, never an
  axiom (sec-state-proxy-records). -/
structure EnvGood (E : Env P) : Prop where
  fns : ∀ f t args, Good E (E.fns f t args)
  toPrim : ∀ v, Good E (E.toPrim v)

namespace Good
variable {E : Env P}

theorem app {α : Type} {m : M P α} (hm : Good E m) {h : H P} (hw : WF E h) :
    (m h).All (fun r => WF E r.mem ∧ Mono E h r.mem) := hm h hw

theorem bindR {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Good E (f a)) (hm : Good E m) :
    Good E (M.bind m f) := Good.bind hm hf

theorem bindR' {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, Good E (f a)) (hm : Good E m) :
    Good E (m >>= f) := Good.bind hm hf

/-- An operation that changes neither the proxy records, nor the objects, nor the next source
  (sec-state-proxy-records). -/
theorem keep {α : Type} {m : M P α}
    (hm : ∀ h, (m h).All (fun r => r.mem.prx = h.prx ∧ r.mem.objs = h.objs ∧ r.mem.nsrc = h.nsrc)) :
    Good E m := by
  intro h hw
  apply Prg.All.imp _ _ (hm h)
  intro r ⟨h1, h2, h3⟩
  refine ⟨⟨by rw [h3]; exact hw.pos, fun j r' hj => ?_, fun s hs => ?_, ?_⟩,
    ⟨fun j r' hj => ⟨r', by simp only [prxAt, h1]; exact hj, rfl, rfl, rfl, fun _ hk => hk⟩,
     fun j o ho => ⟨o, by rw [h2]; exact ho, by rw [h2]⟩, by rw [h3]; exact Nat.le_refl _⟩⟩
  · simp only [prxAt, h1] at hj; rw [h2]; exact hw.prx j r' hj
  · rw [h1] at hs; rw [h3]; exact hw.srcs s hs
  · rw [h1]; exact hw.nodup

end Good

/-- Closes `Good` of a composite operation from the lemmas given: sequencing, branches, and the
  primitives (sec-state-proxy-records). -/
syntax "good_auto" : tactic
macro_rules
  | `(tactic| good_auto) => `(tactic| repeat' (first
      | with_reducible exact Good.pure _
      | with_reducible exact Good.pure' _
      | with_reducible exact Good.throw _
      | with_reducible exact Good.getH
      | with_reducible exact Good.getS _
      | with_reducible exact Good.peekS _
      | with_reducible exact Good.setS _ _
      | with_reducible exact Good.newSrc _ _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply Good.bindR; intro _)
      | (with_reducible apply Good.bindR'; intro _)
      | split))

/-- The same for a goal about the run of an operation from a well-formed memory, after the branches
  on that memory (sec-state-proxy-records). -/
syntax "good_here" : tactic
macro_rules
  | `(tactic| good_here) => `(tactic| repeat' (first
      | (refine Good.app ?_ ‹WF _ _›; good_auto; done)
      | split))

section ops
variable (E : Env P)

/-- CheckMutation (sec-checkmutation) changes nothing. -/
theorem good_checkMutation (s : Nat) : Good E (checkMutation s : M P Unit) :=
  Good.keep (fun h => by
    unfold checkMutation; split <;> (try split) <;> (try split) <;> simp [Prg.All, Res.mem])

/-- CreatePropertySource (sec-createpropertysource). -/
theorem good_createProp (i : Nat) (k : PKey) (v : SV P) : Good E (createProp i k v : M P Nat) :=
  Good.createProp E i k v

/-- CreateStateProxy (sec-createstateproxy). -/
theorem good_proxifyO (own : Bool) (v : XJ P) : Good E (proxifyO E own v) := Good.proxifyO E own v

theorem good_proxify (v : XJ P) : Good E (proxify E v) := Good.proxify E v

/-- Set(P.[[Version]], ...) (sec-stateproxyset). -/
theorem good_bumpVersion (r : PR P) : Good E (bumpVersion r : M P Unit) := by
  unfold bumpVersion
  good_auto

/-- Step 10.a of sec-stateproxyset. -/
theorem good_extendLen (r : PR P) (k : PKey) : Good E (extendLen E r k) := by
  unfold extendLen
  good_auto

variable {E} (hE : EnvGood E)
include hE

/-- OrdinaryGet with a receiver: a getter is a user function (state.proxy.get-accessor). -/
theorem good_tGet (t : XJ P) (k : PKey) (recv : XJ P) : Good E (tGet E t k recv) := by
  intro h hw
  have hc : ∀ d : Option (Desc P), Good E (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact Good.pure _
    · exact Good.pure _
    · exact Good.pure _
    · exact hE.fns _ _ _
  simp only [tGet]
  split
  · exact (hc _).app hw
  · exact (hc _).app hw

/-- The initial value of a property source (step 4.a of sec-stateproxyget). -/
theorem good_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) :
    Good E (initial E born t k has) := by
  simp only [initial, M.bind_eq, M.pure_eq]
  split
  · refine Good.bind (good_tGet hE _ _ _) (fun x => Good.bind ?_ (fun _ => Good.pure _))
    exact fun h hw => (good_proxifyO E _ x).app hw
  · exact Good.pure _

/-- StateProxyGet (sec-stateproxyget). -/
theorem good_pget (i : Nat) (k : PKey) : Good E (pget E i k) := by
  intro h hw
  simp only [pget]
  have := good_initial hE; have := good_createProp E; have := good_tGet hE
  good_here

/-- Steps 5.a to 5.d of StateProxySet: ToPrimitive is a user function (state.array.length-coercion). -/
theorem good_toLen (v : XJ P) : Good E (toLen E v) := by
  have := hE.toPrim
  unfold toLen
  good_auto

/-- One iteration of step 5.g of sec-stateproxyset. -/
theorem good_truncOne (i n : Nat) : Good E (truncOne E i n) := by
  intro h hw
  simp only [truncOne]
  have := good_createProp E
  good_here

/-- Step 5.g of sec-stateproxyset. -/
theorem good_truncate (i : Nat) : ∀ ns : List Nat, Good E (truncate E i ns)
  | [] => Good.pure' _
  | n :: ns => by
    have := good_truncOne hE i n; have := good_truncate i ns
    simp only [truncate]
    good_auto

/-- Steps 6 to 11 of StateProxySet (sec-stateproxyset). -/
theorem good_psetTail (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (has0 : Bool) :
    Good E (psetTail E i r k v has0) := by
  have := good_createProp E; have := good_proxify E; have := hE.fns
  have := good_extendLen E; have := good_bumpVersion E
  unfold psetTail
  try dsimp only
  good_auto

/-- StateProxySet (sec-stateproxyset). -/
theorem good_pset (i : Nat) (k : PKey) (v : XJ P) : Good E (pset E i k v) := by
  intro h hw
  simp only [pset]
  have := good_checkMutation E; have := good_toLen hE; have := good_truncate hE
  have := good_bumpVersion E; have := good_psetTail hE
  good_here

/-- The [[Set]] of a Proxy object: the trap, then the invariant of ECMA-262 10.5.9
  (state.proxy.set-non-writable). -/
theorem good_proxySet (i : Nat) (k : PKey) (v : XJ P) : Good E (proxySet E i k v) := by
  have := good_pset hE i k v
  unfold proxySet
  simp only [M.bind_eq]
  good_auto

/-- StateProxyHas (sec-stateproxyhas). -/
theorem good_phas (i : Nat) (k : PKey) : Good E (phas E i k) := by
  intro h hw
  simp only [phas]
  have := good_initial hE; have := good_createProp E
  split
  · exact (Good.pure _).app hw
  · refine Good.app ?_ hw
    refine Good.bind ?_ (fun has => ?_)
    · good_auto
    · intro h' hw'
      try dsimp only
      good_here

/-- StateProxyGetOwnProperty (sec-stateproxygetownproperty). -/
theorem good_pgop (i : Nat) (k : PKey) : Good E (pgop E i k) := by
  have := good_phas hE i k
  unfold pgop
  simp only [M.bind_eq]
  good_auto

/-- StateProxyDefineOwnProperty (sec-stateproxydefineownproperty). -/
theorem good_pdefine (i : Nat) (k : PKey) (d : DIn P) : Good E (pdefine E i k d) := by
  intro h hw
  simp only [pdefine]
  have := good_checkMutation E; have := good_pset hE; have := good_createProp E
  have := good_proxify E; have := good_extendLen E; have := good_bumpVersion E
  split
  · exact (Good.pure _).app hw
  · split
    · exact (Good.throw _).app hw
    · split
      · exact (Good.throw _).app hw
      · refine Good.app ?_ hw
        try dsimp only
        good_auto

/-- StateProxyDelete (sec-stateproxydelete). -/
theorem good_pdelete (i : Nat) (k : PKey) : Good E (pdelete E i k) := by
  intro h hw
  simp only [pdelete]
  have := good_checkMutation E; have := good_createProp E; have := good_bumpVersion E
  split
  · exact (Good.pure _).app hw
  · refine Good.app ?_ hw
    try dsimp only
    good_auto

omit hE in
theorem good_presentKeys (r : PR P) (h0 : H P) : ∀ ks, Good E (presentKeys r h0 ks : M P (List PKey))
  | [] => Good.pure' _
  | k :: ks => by
    have := good_presentKeys r h0 ks
    simp only [presentKeys]
    try dsimp only
    good_auto

omit hE in
theorem good_addedKeys (h0 : H P) (t : XJ P) : ∀ l, Good E (addedKeys E h0 t l)
  | [] => Good.pure' _
  | (k, s) :: l => by
    have := good_addedKeys h0 t l
    simp only [addedKeys]
    try dsimp only
    good_auto

/-- StateProxyOwnKeys (sec-stateproxyownkeys). -/
theorem good_pownKeys (i : Nat) : Good E (pownKeys E i) := by
  intro h hw
  simp only [pownKeys]
  have := good_presentKeys (E := E); have := good_addedKeys (E := E)
  split
  · exact (Good.pure _).app hw
  · refine Good.app ?_ hw
    try dsimp only
    good_auto

omit hE in
/-- StateProxySetPrototypeOf (sec-stateproxysetprototypeof) throws and changes nothing. -/
theorem good_psetProto (i : Nat) : Good E (psetProto i : M P Unit) := Good.throw _

theorem good_vGet (v : XJ P) (k : PKey) : Good E (vGet E v k) := by
  have := good_pget hE; have := good_tGet hE
  unfold vGet
  good_auto

theorem good_vHas (v : XJ P) (k : PKey) : Good E (vHas E v k) := by
  intro h hw
  have := good_phas hE
  simp only [vHas]
  good_here

theorem good_vSet (v : XJ P) (k : PKey) (x : XJ P) : Good E (vSet E v k x) := by
  have := good_proxySet hE
  unfold vSet
  good_auto

theorem good_vDelete (v : XJ P) (k : PKey) : Good E (vDelete E v k) := by
  have := good_pdelete hE
  unfold vDelete
  good_auto

theorem good_vOwnKeys (v : XJ P) : Good E (vOwnKeys E v) := by
  intro h hw
  have := good_pownKeys hE
  simp only [vOwnKeys]
  good_here

theorem good_vGop (v : XJ P) (k : PKey) : Good E (vGop E v k) := by
  intro h hw
  have := good_pgop hE
  simp only [vGop]
  good_here

theorem good_vKeys_go (v : XJ P) : ∀ ks, Good E (vKeys.go E v ks)
  | [] => Good.pure' _
  | k :: ks => by
    have := good_vGop hE v; have := good_vKeys_go v ks
    simp only [vKeys.go]
    good_auto

/-- `Object.keys` (EnumerableOwnProperties) (sec-stateproxyownkeys). -/
theorem good_vKeys (v : XJ P) : Good E (vKeys E v) := by
  have := good_vOwnKeys hE v; have := good_vKeys_go hE v
  unfold vKeys
  good_auto

omit hE in
/-- `$state(v)` and `$state.raw(v)` (sec-state-variables). -/
theorem good_stateVar (raw : Bool) (v : XJ P) : Good E (stateVar E raw v) := by
  have := good_proxify E
  unfold stateVar
  good_auto

omit hE in
/-- An assignment to a state variable (sec-state-variables). -/
theorem good_setVar (s : Nat) (raw : Bool) (v : XJ P) : Good E (setVar E s raw v) := by
  have := good_proxify E; have := good_checkMutation E
  unfold setVar
  good_auto

omit hE in
/-- A read of a state variable (sec-state-variables). -/
theorem good_getVar (s : Nat) : Good E (getVar s : M P (XJ P)) := by
  unfold getVar
  good_auto

omit hE in
/-- `untrack(fn)` (sec-untrack) changes only Untracking. -/
theorem good_untrack {α : Type} (m : M P α) (hm : Good E m) : Good E (untrack m) := by
  intro h hw
  have hw' : WF E { h with untrack := true } := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  have h1 := hm _ hw'
  have hmono : ∀ h' : H P, Mono E { h with untrack := true } h' → Mono E h h' := fun h' m =>
    ⟨m.prx, m.objs, m.nsrc⟩
  simp only [untrack]
  apply Prg.All.bind _ _ h1
  intro r ⟨hw2, hm2⟩
  cases r with
  | ok a h' => exact ⟨⟨hw2.pos, hw2.prx, hw2.srcs, hw2.nodup⟩, ⟨(hmono _ hm2).prx, (hmono _ hm2).objs, (hmono _ hm2).nsrc⟩⟩
  | err e h' => exact ⟨⟨hw2.pos, hw2.prx, hw2.srcs, hw2.nodup⟩, ⟨(hmono _ hm2).prx, (hmono _ hm2).objs, (hmono _ hm2).nsrc⟩⟩

/-! ### Snapshot -/

omit hE in
theorem kindOf_append (os : List (HObj P)) (o : HObj P) (j : Nat) (hj : j < os.length) :
    kindOf E (os ++ [o]) (.ho j) = kindOf E os (.ho j) := by
  simp only [kindOf, List.getElem?_append_left hj]

omit hE in
/-- A new ordinary object (sec-snapshot-clone): the objects grow by one. -/
theorem good_allocObj (o : HObj P) : Good E (allocObj o : M P (XJ P)) := by
  intro h hw
  simp only [allocObj, Prg.All, Res.mem]
  have hk : ∀ t, (∃ k, kindOf E h.objs t = some k ∧ (k = .plain ∨ k = .array)) →
      kindOf E (h.objs ++ [o]) t = kindOf E h.objs t := by
    intro t ⟨k, hk, hk'⟩
    cases t with
    | ho j =>
      by_cases hj : j < h.objs.length
      · exact kindOf_append (E := E) h.objs o j hj
      · simp only [kindOf, List.getElem?_eq_none (Nat.le_of_not_lt hj)] at hk
        cases hk; rcases hk' with hk' | hk' <;> cases hk'
    | _ => rfl
  refine ⟨⟨hw.pos, fun j r hj => ?_, hw.srcs, hw.nodup⟩,
    ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o' ho => ?_, Nat.le_refl _⟩⟩
  · have := hw.prx j r hj
    show kindOf E (h.objs ++ [o]) r.target = _
    rw [hk r.target ⟨_, this, by cases r.isArray <;> simp⟩]; exact this
  · have hj := lt_of_getElem?_some ho
    exact ⟨o', by rw [List.getElem?_append_left hj]; exact ho, kindOf_append (E := E) h.objs o j hj⟩

omit hE in
/-- `kindOf` after the copy `i` is filled (steps 1.d.iii and 1.e.iii of sec-snapshot-clone): the kind
  of every object is unchanged. -/
theorem kindOf_fillObj (os : List (HObj P)) (i : Nat) (o : HObj P) (ho : os[i]? = some o)
    (props : List (PKey × XJ P)) (j : Nat) :
    kindOf E (lset os i (o.fill props)) (.ho j) = kindOf E os (.ho j) := by
  by_cases hji : j = i
  · subst hji
    simp only [kindOf, lset_self os j _ o ho, ho]
    cases o with
    | ord arr _ _ => cases arr <;> rfl
    | _ => rfl
  · simp only [kindOf, lset_getElem?_ne os i j _ hji]

omit hE in
/-- Filling a copy (sec-snapshot-clone) keeps the kind of every object. -/
theorem good_fillObj (i : Nat) (props : List (PKey × XJ P)) : Good E (fillObj i props : M P Unit) := by
  intro h hw
  simp only [fillObj, Prg.All, Res.mem]
  cases ho : h.objs[i]? with
  | none => exact ⟨⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩,
      ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o ho => ⟨o, ho, rfl⟩, Nat.le_refl _⟩⟩
  | some o =>
    have hk : ∀ t, kindOf E (lset h.objs i (o.fill props)) t = kindOf E h.objs t := by
      intro t; cases t with
      | ho j => exact kindOf_fillObj (E := E) h.objs i o ho props j
      | _ => rfl
    refine ⟨⟨hw.pos, fun j r hj => ?_, hw.srcs, hw.nodup⟩,
      ⟨fun j r hr => ⟨r, hr, rfl, rfl, rfl, fun _ hk => hk⟩, fun j o' ho' => ?_, Nat.le_refl _⟩⟩
    · show kindOf E (lset h.objs i (o.fill props)) r.target = _
      rw [hk]; exact hw.prx j r hj
    · by_cases hji : j = i
      · subst hji
        exact ⟨o.fill props, lset_self h.objs j _ o ho, hk _⟩
      · exact ⟨o', by rw [lset_getElem?_ne h.objs i j _ hji]; exact ho', hk _⟩

omit hE in
/-- A runtime warning (sec-snapshot). -/
theorem good_warn (c : String) : Good E (warn c : M P Unit) :=
  Good.keep (fun h => by simp [warn, Prg.All, Res.mem])

theorem good_cloneIdx (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, Good E (rc x st))
    (v : XJ P) : ∀ ns acc st, Good E (cloneIdx E rc v ns acc st)
  | [], _, _ => Good.pure' _
  | n :: ns, acc, st => by
    have := good_vHas hE v; have := good_vGet hE v; have := good_cloneIdx rc hrc v ns
    simp only [cloneIdx]
    good_auto

theorem good_cloneKeys (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, Good E (rc x st))
    (v : XJ P) : ∀ ks acc st, Good E (cloneKeys E rc v ks acc st)
  | [], _, _ => Good.pure' _
  | k :: ks, acc, st => by
    have := good_vGet hE v; have := good_cloneKeys rc hrc v ks
    simp only [cloneKeys]
    good_auto

/-- Clone (sec-snapshot-clone). -/
theorem good_clone : ∀ (fuel : Nat) (v orig : XJ P) (st : CSt P), Good E (clone E fuel v orig st)
  | 0, _, _, _ => Good.pure' _
  | fuel + 1, v, orig, (cl, unc) => by
    intro h hw
    have hrc : ∀ x st, Good E (clone E fuel x .undef st) := fun x st => good_clone fuel x .undef st
    have := good_cloneIdx hE _ hrc; have := good_cloneKeys hE _ hrc; have := good_vGet hE
    have := good_vKeys hE; have := good_allocObj (E := E); have := good_fillObj (E := E)
    have := hE.fns; have := fun x => good_clone fuel x v (cl, unc)
    simp only [clone]
    good_here

/-- Snapshot (sec-snapshot). -/
theorem good_snapshot (fuel : Nat) (w : Bool) (v : XJ P) : Good E (snapshot E fuel w v) := by
  have := good_clone hE; have := good_warn (E := E)
  unfold snapshot
  good_auto

end ops

end SvelteReactivity.StateExt
