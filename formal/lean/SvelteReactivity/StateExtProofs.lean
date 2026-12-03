/-
  Annex D.1, state extension (sec-annex-d-lean-state-ext): what the internal methods of a state
  proxy read and write, for targets with accessors, non-writable, non-configurable and inherited
  keys, non-extensible targets, `defineProperty`, `setPrototypeOf`, owned sources and
  CheckMutation, and ToPrimitive of an object assigned to `length`. With Theorem D
  (`react_run_deps`), what a run reads with Get is what the reaction depends on.

  Every theorem is about `Prg.exec`, the run of an operation on any values of the sources (the
  values of the machine, `execEff_toEff`).

  Clause references: sec-stateproxyget, sec-stateproxyset, sec-inheritedwriteignored,
  sec-istrackedownproperty, sec-stateproxyhas, sec-stateproxydefineownproperty,
  sec-stateproxydelete, sec-stateproxyownkeys, sec-stateproxysetprototypeof, sec-checkmutation,
  sec-reactivity-owned-sources, sec-createpropertysource.
-/
import SvelteReactivity.StateExtMachine

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

namespace Prg
variable {S α β : Type}

theorem exec_bind (eq : Nat → S → S → Bool) : ∀ (σ : Nat → S) (p : Prg S α) (f : α → Prg S β),
    (p.bind f).exec eq σ =
      (((f (p.exec eq σ).1).exec eq (p.exec eq σ).2.2).1,
        (p.exec eq σ).2.1 ++ ((f (p.exec eq σ).1).exec eq (p.exec eq σ).2.2).2.1,
        ((f (p.exec eq σ).1).exec eq (p.exec eq σ).2.2).2.2)
  | σ, .ret a, f => by simp [bind, exec]
  | σ, .get s k, f => by simp [bind, exec, exec_bind eq σ (k (σ s)) f]
  | σ, .peek s k, f => by simp [bind, exec, exec_bind eq σ (k (σ s)) f]
  | σ, .set s v k, f => by simp [bind, exec, exec_bind eq _ k f]

end Prg

@[simp] theorem M.pure_eq {α : Type} (a : α) : (pure a : M P α) = M.pure a := rfl
@[simp] theorem M.bind_eq {α β : Type} (m : M P α) (f : α → M P β) : (m >>= f) = M.bind m f := rfl
@[simp] theorem M.pure_app {α : Type} (a : α) (h : H P) : (pure a : M P α) h = .ret (.ok a h) := rfl
@[simp] theorem M.pure_app' {α : Type} (a : α) (h : H P) : M.pure a h = .ret (.ok a h) := rfl
@[simp] theorem M.getH_app (h : H P) : (getH : M P (H P)) h = .ret (.ok h h) := rfl
@[simp] theorem M.throw_app {α : Type} (e : Err) (h : H P) : (M.throw e : M P α) h = .ret (.err e h) := rfl
@[simp] theorem Prg.bind_ret {S α β : Type} (a : α) (f : α → Prg S β) : (Prg.ret a).bind f = f a := rfl

theorem lset_self {α : Type} : ∀ (l : List α) (i : Nat) (a b : α), l[i]? = some b → (lset l i a)[i]? = some a
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: l, n + 1, a, b, h => by simpa [lset] using lset_self l n a b (by simpa using h)

theorem lset_length {α : Type} : ∀ (l : List α) (i : Nat) (a : α), (lset l i a).length = l.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, a => by simp [lset, lset_length l n a]

/-- The result of an operation with its memory (sec-reactivity-error-operations). -/
def Res.mem {α : Type} : Res P α → H P
  | .ok _ h => h
  | .err _ h => h

section get
variable (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)

/-- **Get of a property with a source (state.proxy.get-tracking).** Reading a key that has a
  source performs exactly one Get, of that source, outside `untrack` and when the source is not
  owned by the running reaction, and returns its value (`undefined` for `~missing~`); it changes
  neither the memory nor any source (steps 2 and 5 of sec-stateproxyget). With Theorem D, a
  reaction that reads it depends on that property only. -/
theorem pget_src (h : H P) (i : Nat) (r : PR P) (k : PKey) (s : Nat) (hr : prxAt h i = some r)
    (hs : srcOf r.sources k = some s) (hu : h.untrack = false) (ho : s ∉ h.owned) :
    (pget E i k h).exec eq σ = (.ok (decode (M.resolve h s (σ s))) h, [.get s], σ) := by
  simp [pget, hr, hs, M.bind, getS, hu, ho, Prg.bind, Prg.exec, M.pure]

/-- **Get of an owned source.** In the run that created the proxy, or inside `untrack`, the same
  read records nothing (reactivity.owned.effect-sync, sec-untrack). -/
theorem pget_src_untracked (h : H P) (i : Nat) (r : PR P) (k : PKey) (s : Nat)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = some s) (hu : h.untrack = true ∨ s ∈ h.owned) :
    (pget E i k h).exec eq σ = (.ok (decode (M.resolve h s (σ s))) h, [.peek s], σ) := by
  have : (h.untrack = true ∨ s ∈ h.owned) := hu
  simp [pget, hr, hs, M.bind, getS, this, Prg.bind, Prg.exec, M.pure]

/-- An own property of a target is a property of it (OrdinaryGetOwnProperty and HasProperty). -/
theorem tHas_of_gop (hT : TLaws E.T) (h : H P) (t : XJ P) (k : PKey) (d : Desc P)
    (hd : tGop E h.objs t k = some d) : tHas E h.objs t k = true := by
  cases t with
  | ext a => exact hT.own_has a k d hd
  | ho j => simp [tHas, hd]
  | _ => simp [tGop] at hd

/-- **Get of an accessor (state.proxy.get-accessor).** Reading a key that has no source and is an
  accessor of the target calls the getter with the proxy as `this` (step 6 of sec-stateproxyget):
  the read is exactly the call of the getter, so the reaction depends on what the getter reads
  (Theorem D), and no source is created for the key. -/
theorem pget_accessor (hT : TLaws E.T) (h : H P) (i : Nat) (r : PR P) (k : PKey) (f : Nat)
    (st : Option Nat) (e c : Bool) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hd : tGop E h.objs r.target k = some (.acc (some f) st e c)) :
    pget E i k h = E.fns f (.prx i) [] h := by
  have hx := tHas_of_gop E hT h r.target k _ hd
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hd]
  simp [pget, hr, hs, hx, htr, tGet, hd]

/-- **Get of a non-writable own data property (sec-istrackedownproperty).** A non-writable data
  property of the target (for example of a frozen object) has no source: reading it returns the
  target's value, performs no Get and creates no source, so it is not reactive. -/
theorem pget_nonwritable (hT : TLaws E.T) (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : XJ P)
    (e c : Bool) (hr : prxAt h i = some r) (hs : srcOf r.sources k = none)
    (hd : tGop E h.objs r.target k = some (.data v false e c)) :
    (pget E i k h).exec eq σ = (.ok v h, [], σ) := by
  have hx := tHas_of_gop E hT h r.target k _ hd
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hd]
  simp [pget, hr, hs, hx, htr, tGet, hd, M.pure, Prg.exec]

/-- **Get of an inherited key (sec-istrackedownproperty).** A key that the target inherits as a
  data property (for example `toString` of an object, `map` of an array) has no source: reading it
  returns the inherited value and performs no Get, until it is assigned. -/
theorem pget_inherited (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : XJ P) (w e c : Bool)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hx : tHas E h.objs r.target k = true)
    (hno : tGop E h.objs r.target k = none) (hd : tInh E h.objs r.target k = some (.data v w e c)) :
    (pget E i k h).exec eq σ = (.ok v h, [], σ) := by
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hno]
  simp [pget, hr, hs, hx, htr, tGet, hno, hd, M.pure, Prg.exec]

/-- The initial value of a source whose number has no entry is the one appended (CreateSource). -/
theorem initOf_append_fresh (l : List (Nat × SV P)) (n : Nat) (v : SV P) (hl : ∀ q ∈ l, q.1 ≠ n) :
    M.initOf (l ++ [(n, v)]) n = v := by
  induction l with
  | nil => simp [M.initOf]
  | cons a l ih =>
    obtain ⟨m, w⟩ := a
    have hm : m ≠ n := hl (m, w) (by simp)
    simp only [List.cons_append, M.initOf, hm, ↓reduceIte]
    exact ih (fun q hq => hl q (by simp [hq]))

/-- **Get of a missing key (state.proxy.get-missing).** Reading a key that neither the proxy nor the
  target has creates its source with `~missing~`, reads it with Get, and returns `undefined`; when
  the proxy was not created by the running reaction the source is not owned, so the reaction
  depends on it and adding the key later re-runs it. The new source has not been written by the
  machine and has no initial value yet (it is fresh). -/
theorem pget_missing (h : H P) (i : Nat) (r : PR P) (k : PKey)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hx : tHas E h.objs r.target k = false)
    (hu : h.untrack = false) (hown : ownAs h r.born = false)
    (hno : h.nsrc ∉ h.owned) (hσ : σ h.nsrc = .unset) (hi : ∀ q ∈ h.inits, q.1 ≠ h.nsrc) :
    Prg.Act.tracked ((pget E i k h).exec eq σ).2.1 = [h.nsrc] ∧
    (match ((pget E i k h).exec eq σ).1 with | .ok v _ => v = .undef | .err _ _ => False) := by
  have hr' : h.prx[i]? = some r := hr
  simp [pget, hs, hx, initial, createProp, pure, bind, M.bind, M.newSrc, addSource, getS, hu, hno,
    Prg.bind, Prg.exec, M.pure, Prg.Act.tracked, prxAt, hr', hown, decode, hσ, M.resolve,
    initOf_append_fresh _ _ _ hi]

end get

section set
variable (E : Env P) (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P)

/-- CheckMutation passes outside reactions and in effects that may write (sec-checkmutation,
  reactivity.set.effects-may-write). -/
theorem checkMutation_ok (h : H P) (s : Nat) (hrx : h.rx = none ∨ h.rx = some .effect) :
    checkMutation s h = .ret (.ok () h) := by
  rcases hrx with hrx | hrx <;> simp [checkMutation, hrx]

/-- **Ownership (reactivity.owned.proxy, reactivity.set.unsafe-mutation.derived).** In a derived, a
  block effect or an eager effect, writing a proxy throws `state_unsafe_mutation` before anything
  is written, unless its [[Version]] is an owned source of the run (the proxy was created by the
  same run) or the write is inside `untrack` (not for an eager effect). -/
theorem checkMutation_unsafe (h : H P) (s : Nat) (k : RK) (hk : k = .derived ∨ k = .block ∨ k = .eager)
    (hrx : h.rx = some k) (hu : h.untrack = false ∨ k = .eager) :
    checkMutation s h = (if s ∈ h.owned then .ret (.ok () h) else .ret (.err (.rt "state_unsafe_mutation") h)) := by
  have hne : ¬ (h.untrack = true ∧ k ≠ .eager) := by
    rintro ⟨h1, h2⟩; rcases hu with hu | hu
    · rw [hu] at h1; exact Bool.false_ne_true h1
    · exact h2 hu
  by_cases ho : s ∈ h.owned
  · simp [checkMutation, hrx, hne, ho]
  · simp [checkMutation, hrx, hne, ho, hk]

/-- **Assigning a non-writable property (state.proxy.set-non-writable).** Assigning a key without a
  source that is a non-writable own data property of the target writes nothing: no source is
  created, no Set is performed, and [[Version]] is unchanged (steps 4, 6, 9 and 10 of
  sec-stateproxyset). Whether the assignment then throws is the invariant of [[Set]]. -/
theorem pset_nonwritable (h : H P) (i : Nat) (r : PR P) (k : PKey) (x v : XJ P) (e c : Bool)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hd : tGop E h.objs r.target k = some (.data x false e c)) (hrx : h.rx = none ∨ h.rx = some .effect) :
    (pset E i k v h).exec eq σ = (.ok () h, [], σ) := by
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hd]
  simp [pset, hr, checkMutation_ok h r.version hrx, hd, hk, psetTail, hs, htr, pure, bind, M.bind, Prg.bind,
    Prg.exec, M.pure, getH]

/-- **Assigning a key that the target inherits and that is not written (sec-inheritedwriteignored).**
  When InheritedWriteIgnored is true (the target is not extensible, or the inherited property is an
  accessor or not writable), the assignment writes nothing. -/
theorem pset_inherited_ignored (h : H P) (i : Nat) (r : PR P) (k : PKey) (v : XJ P)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hno : tGop E h.objs r.target k = none) (hig : inhIgnored E h.objs r.target k = true)
    (hrx : h.rx = none ∨ h.rx = some .effect) :
    (pset E i k v h).exec eq σ = (.ok () h, [], σ) := by
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hno]
  simp [pset, hr, checkMutation_ok h r.version hrx, hno, hig, hk, psetTail, hs, htr, pure, bind, M.bind,
    Prg.bind, Prg.exec, M.pure, getH]

/-- Incrementing [[Version]] always changes its value, so the Set of `bumpVersion` is never skipped. -/
theorem bumpV_ne (v : SV P) : (v = bumpV v) ↔ False := by
  constructor
  · intro hv; cases v with
    | ver n => simp [bumpV] at hv
    | _ => simp [bumpV] at hv
  · intro hf; exact hf.elim

/-- **Assigning an inherited writable key (state.proxy.set-inherited-key).** Assigning a primitive to
  a key that the target inherits as a writable data property, on an extensible target, creates an
  own property of the proxy: the sources written are, in order, a new source (the next source) and
  [[Version]] (steps 4, 6.a and 10.b of sec-stateproxyset). The values written are not part of the
  statement. -/
theorem pset_inherited_creates (h : H P) (i : Nat) (r : PR P) (k : PKey) (p : P)
    (hr : prxAt h i = some r) (hs : srcOf r.sources k = none) (hk : ¬ (r.isArray = true ∧ k = PKey.length))
    (hno : tGop E h.objs r.target k = none) (hig : inhIgnored E h.objs r.target k = false)
    (hrx : h.rx = none ∨ h.rx = some .effect) (hidx : ∀ n, k ≠ .idx n) (hv : r.version < h.nsrc)
    (hσ : σ h.nsrc = .unset) (hi : ∀ q ∈ h.inits, q.1 ≠ h.nsrc) :
    Prg.Act.written ((pset E i k (.prim p) h).exec eq σ).2.1 = [h.nsrc, r.version] := by
  have htr : tracked E h.objs r.target k = false := by simp [tracked, hno]
  have hr' : h.prx[i]? = some r := hr
  have hl := lset_self h.prx i { r with sources := r.sources ++ [(k, h.nsrc)] } r hr'
  have hext : ∀ r' : PR P, extendLen E r' k = M.pure () := by
    intro r'; unfold extendLen; cases k with
    | idx n => exact absurd rfl (hidx n)
    | str _ => rfl
    | sym _ => rfl
  simp [pset, hr, checkMutation_ok h r.version hrx, hno, hig, hk, psetTail, hs, htr, pure, bind, M.bind,
    Prg.bind, Prg.exec, M.pure, getH, createProp, M.newSrc, addSource, proxify, proxifyO, ownAs, isStateProxy, kindOf,
    setS, prxAt, hr', hl, hext, bumpVersion, peekS, Prg.Act.written, hσ, M.resolve,
    initOf_append_fresh _ _ _ hi, bumpV_ne, Nat.lt_succ_of_lt hv]


end set

end SvelteReactivity.StateExt
