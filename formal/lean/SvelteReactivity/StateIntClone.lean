/-
  Annex D.1, state extension, internal methods (sec-annex-d-lean-state-int): Clone and Snapshot.

  * Reading never writes: the internal methods that read (StateProxyGet, StateProxyHas,
    StateProxyGetOwnProperty, StateProxyOwnKeys, `Object.keys`), CreateStateProxy, Clone and
    Snapshot perform no Set on any path, provided that the getters and `toJSON` they call do not
    (`NoSet`). On the machine, a reaction whose body performs no Set (for example one that takes
    snapshots and reads proxies) leaves every source but the memory cell unchanged
    (`react_noset_run`; state.snapshot.copy: a snapshot changes no state).
  * The number of values that could not be cloned only grows along Clone, on every path
    (`clone_unc`), and Snapshot emits the warning at most once, exactly when that count is not zero
    (`snapshot_warn`, close to the definition; state.snapshot.warning,
    state.snapshot.warning-prod). That an uncloneable value at any position makes the count
    non-zero is not proved.
  * The cases of Clone for values that are not proxies, arrays, plain objects, `Map` or `Set`, as
    Snapshot sees them: a `Date` gives a new object with the same time value (`snapshot_date`), an
    `EventTarget` is returned as is and gives no warning (`snapshot_event_target`), an object with a
    callable `toJSON` gives the snapshot of what `toJSON` returns, with the object as `original`
    (`clone_tojson`), an object that StructuredClone copies gives the copy, and one it cannot
    copy is returned as is with exactly one warning (`snapshot_structured`).
    These evaluate one branch of `clone` (`simp [snapshot, clone, ...]`): they restate the
    definition and are not counted as formalization, like the theorems of sec-annex-d-lean-state-ext
    for `Map` and `Set`.

  Clause references: sec-snapshot, sec-snapshot-clone, sec-state-snapshot-runtime, sec-get,
  sec-set, sec-updatereaction, sec-stateproxyget, sec-stateproxyhas, sec-stateproxygetownproperty,
  sec-stateproxyownkeys, sec-createstateproxy, sec-createpropertysource.
-/
import SvelteReactivity.StateIntMut

namespace SvelteReactivity.StateExt

open M (getS peekS setS newSrc getH setH)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-! ### Operations that perform no Set -/

/-- A program that performs no Set on any path (sec-set). -/
def Prg.NoSet {S α : Type} : Prg S α → Prop
  | .ret _ => True
  | .get _ k => ∀ v, Prg.NoSet (k v)
  | .peek _ k => ∀ v, Prg.NoSet (k v)
  | .set _ _ _ => False

theorem Prg.NoSet.bind {S α β : Type} {f : α → Prg S β} (hf : ∀ a, (f a).NoSet) :
    ∀ (p : Prg S α), p.NoSet → (p.bind f).NoSet
  | .ret _, _ => hf _
  | .get _ k, h => fun v => Prg.NoSet.bind hf (k v) (h v)
  | .peek _ k, h => fun v => Prg.NoSet.bind hf (k v) (h v)
  | .set _ _ _, h => h.elim

/-- A program that performs no Set leaves the values of the sources unchanged (sec-set). -/
theorem Prg.NoSet.exec {S α : Type} (eq : Nat → S → S → Bool) :
    ∀ (σ : Nat → S) (p : Prg S α), p.NoSet → (p.exec eq σ).2.2 = σ ∧ Prg.Act.written (p.exec eq σ).2.1 = []
  | _, .ret _, _ => ⟨rfl, rfl⟩
  | σ, .get s k, h => by
    simp only [Prg.exec, Prg.Act.written]; exact Prg.NoSet.exec eq σ (k (σ s)) (h _)
  | σ, .peek s k, h => by
    simp only [Prg.exec, Prg.Act.written]; exact Prg.NoSet.exec eq σ (k (σ s)) (h _)
  | _, .set _ _ _, h => h.elim

/-- An operation that performs no Set, from any memory (sec-set). -/
def NoSet {α : Type} (m : M P α) : Prop := ∀ h, (m h).NoSet

namespace NoSet

theorem app {α : Type} {m : M P α} (hm : NoSet m) (h : H P) : (m h).NoSet := hm h
theorem pure {α : Type} (a : α) : NoSet (M.pure a : M P α) := fun _ => trivial
theorem pure' {α : Type} (a : α) : NoSet (Pure.pure a : M P α) := fun _ => trivial
theorem throw {α : Type} (e : Err) : NoSet (M.throw e : M P α) := fun _ => trivial
theorem getH : NoSet (M.getH : M P (H P)) := fun _ => trivial
theorem getS (s : Nat) : NoSet (M.getS s : M P (SV P)) := by
  intro h; unfold M.getS; split <;> exact fun _ => trivial
theorem peekS (s : Nat) : NoSet (M.peekS s : M P (SV P)) := fun _ _ => trivial
theorem newSrc (v : SV P) (own : Bool) : NoSet (M.newSrc v own : M P Nat) := fun _ => trivial

theorem bind {α β : Type} {m : M P α} {f : α → M P β} (hm : NoSet m) (hf : ∀ a, NoSet (f a)) :
    NoSet (M.bind m f) := by
  intro h
  unfold M.bind
  refine Prg.NoSet.bind (fun r => ?_) (m h) (hm h)
  cases r with
  | ok a h' => exact hf a h'
  | err e h' => trivial

theorem bindR {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, NoSet (f a)) (hm : NoSet m) :
    NoSet (M.bind m f) := bind hm hf

theorem bindR' {α β : Type} {m : M P α} {f : α → M P β} (hf : ∀ a, NoSet (f a)) (hm : NoSet m) :
    NoSet (m >>= f) := bind hm hf

end NoSet

/-- Closes `NoSet` of a composite operation (sec-set). -/
syntax "noset_auto" : tactic
macro_rules
  | `(tactic| noset_auto) => `(tactic| repeat' (first
      | with_reducible exact NoSet.pure _
      | with_reducible exact NoSet.pure' _
      | with_reducible exact NoSet.throw _
      | with_reducible exact NoSet.getH
      | with_reducible exact NoSet.getS _
      | with_reducible exact NoSet.peekS _
      | with_reducible exact NoSet.newSrc _ _
      | with_reducible solve_by_elim -intro -constructor -exfalso -symm (maxDepth := 2) only [*]
      | (with_reducible apply NoSet.bindR; intro _)
      | (with_reducible apply NoSet.bindR'; intro _)
      | split))

/-- The same after the branches on the memory (sec-set). -/
syntax "noset_here" : tactic
macro_rules
  | `(tactic| noset_here) => `(tactic| repeat' (first
      | (refine NoSet.app ?_ _; noset_auto; done)
      | split))

/-- The getters and `toJSON` that reading and Clone call perform no Set (a hypothesis about the
  program, never an axiom) (sec-snapshot-clone). -/
def EnvNoSet (E : Env P) : Prop := ∀ f t args, NoSet (E.fns f t args)

section reads
variable (E : Env P)

theorem noset_addSource (i : Nat) (k : PKey) (s : Nat) : NoSet (addSource i k s : M P Unit) := by
  intro h; rw [addSource_eq]; trivial

theorem noset_createProp (i : Nat) (k : PKey) (v : SV P) : NoSet (createProp i k v : M P Nat) := by
  intro h
  simp only [createProp]
  have := noset_addSource (P := P)
  refine NoSet.app ?_ h
  noset_auto

theorem noset_mkProxyO (own : Bool) (t : XJ P) (arr : Bool) : NoSet (mkProxyO E own t arr) := by
  intro h
  cases arr <;>
    simp [mkProxyO, pure, bind, M.bind, M.pure, M.getH, M.setH, M.newSrc, Prg.bind, Prg.NoSet]

theorem noset_proxifyO (own : Bool) (v : XJ P) : NoSet (proxifyO E own v) := by
  intro h
  unfold proxifyO
  have := noset_mkProxyO E
  noset_here

theorem noset_proxify (v : XJ P) : NoSet (proxify E v) := fun h => noset_proxifyO E (inReaction h) v h

theorem noset_allocObj (o : HObj P) : NoSet (allocObj o : M P (XJ P)) := fun _ => trivial
theorem noset_fillObj (i : Nat) (props : List (PKey × XJ P)) : NoSet (fillObj i props : M P Unit) :=
  fun _ => trivial
theorem noset_warn (c : String) : NoSet (warn c : M P Unit) := fun _ => trivial

variable {E} (hE : EnvNoSet E)
include hE

theorem noset_tGet (t : XJ P) (k : PKey) (recv : XJ P) : NoSet (tGet E t k recv) := by
  intro h
  have hc : ∀ d : Option (Desc P), NoSet (match d with
      | some (.data v _ _ _) => M.pure v
      | some (.acc (some g) _ _ _) => E.fns g recv []
      | _ => M.pure .undef) := by
    intro d
    rcases d with _ | ⟨v, w, e, c⟩ | ⟨_ | g, st, e, c⟩
    · exact NoSet.pure _
    · exact NoSet.pure _
    · exact NoSet.pure _
    · exact hE _ _ _
  simp only [tGet]
  split
  · exact (hc _).app h
  · exact (hc _).app h

theorem noset_initial (born : Nat) (t : XJ P) (k : PKey) (has : Bool) :
    NoSet (initial E born t k has) := by
  simp only [initial, M.bind_eq, M.pure_eq]
  split
  · refine NoSet.bind (noset_tGet hE _ _ _) (fun x => NoSet.bind ?_ (fun _ => NoSet.pure _))
    exact fun h => (noset_proxifyO E _ x).app h
  · exact NoSet.pure _

/-- StateProxyGet performs no Set (sec-stateproxyget). -/
theorem noset_pget (i : Nat) (k : PKey) : NoSet (pget E i k) := by
  intro h
  simp only [pget]
  have := noset_initial hE; have := noset_createProp (P := P); have := noset_tGet hE
  noset_here

/-- StateProxyHas performs no Set (sec-stateproxyhas). -/
theorem noset_phas (i : Nat) (k : PKey) : NoSet (phas E i k) := by
  intro h
  simp only [phas]
  have := noset_initial hE; have := noset_createProp (P := P)
  split
  · exact (NoSet.pure _).app h
  · refine NoSet.app ?_ h
    refine NoSet.bind ?_ (fun has => ?_)
    · noset_auto
    · intro h'
      try dsimp only
      noset_here

/-- StateProxyGetOwnProperty performs no Set (sec-stateproxygetownproperty). -/
theorem noset_pgop (i : Nat) (k : PKey) : NoSet (pgop E i k) := by
  have := noset_phas hE i k
  unfold pgop
  simp only [M.bind_eq]
  noset_auto

omit hE in
theorem noset_presentKeys (r : PR P) (h0 : H P) : ∀ ks, NoSet (presentKeys r h0 ks : M P (List PKey))
  | [] => NoSet.pure' _
  | k :: ks => by
    have := noset_presentKeys r h0 ks
    simp only [presentKeys]
    try dsimp only
    noset_auto

omit hE in
theorem noset_addedKeys (h0 : H P) (t : XJ P) : ∀ l, NoSet (addedKeys E h0 t l)
  | [] => NoSet.pure' _
  | (k, s) :: l => by
    have := noset_addedKeys h0 t l
    simp only [addedKeys]
    try dsimp only
    noset_auto

/-- StateProxyOwnKeys performs no Set (sec-stateproxyownkeys). -/
theorem noset_pownKeys (i : Nat) : NoSet (pownKeys E i) := by
  intro h
  simp only [pownKeys]
  have := noset_presentKeys (P := P); have := noset_addedKeys (E := E)
  split
  · exact (NoSet.pure _).app h
  · refine NoSet.app ?_ h
    try dsimp only
    noset_auto

theorem noset_vGet (v : XJ P) (k : PKey) : NoSet (vGet E v k) := by
  have := noset_pget hE; have := noset_tGet hE
  unfold vGet
  noset_auto

theorem noset_vHas (v : XJ P) (k : PKey) : NoSet (vHas E v k) := by
  intro h
  have := noset_phas hE
  simp only [vHas]
  noset_here

theorem noset_vOwnKeys (v : XJ P) : NoSet (vOwnKeys E v) := by
  intro h
  have := noset_pownKeys hE
  simp only [vOwnKeys]
  noset_here

theorem noset_vGop (v : XJ P) (k : PKey) : NoSet (vGop E v k) := by
  intro h
  have := noset_pgop hE
  simp only [vGop]
  noset_here

theorem noset_vKeys_go (v : XJ P) : ∀ ks, NoSet (vKeys.go E v ks)
  | [] => NoSet.pure' _
  | k :: ks => by
    have := noset_vGop hE v; have := noset_vKeys_go v ks
    simp only [vKeys.go]
    noset_auto

/-- `Object.keys` performs no Set (sec-stateproxyownkeys). -/
theorem noset_vKeys (v : XJ P) : NoSet (vKeys E v) := by
  have := noset_vOwnKeys hE v; have := noset_vKeys_go hE v
  unfold vKeys
  noset_auto

theorem noset_cloneIdx (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, NoSet (rc x st))
    (v : XJ P) : ∀ ns acc st, NoSet (cloneIdx E rc v ns acc st)
  | [], _, _ => NoSet.pure' _
  | n :: ns, acc, st => by
    have := noset_vHas hE v; have := noset_vGet hE v; have := noset_cloneIdx rc hrc v ns
    simp only [cloneIdx]
    noset_auto

theorem noset_cloneKeys (rc : XJ P → CSt P → M P (XJ P × CSt P)) (hrc : ∀ x st, NoSet (rc x st))
    (v : XJ P) : ∀ ks acc st, NoSet (cloneKeys E rc v ks acc st)
  | [], _, _ => NoSet.pure' _
  | k :: ks, acc, st => by
    have := noset_vGet hE v; have := noset_cloneKeys rc hrc v ks
    simp only [cloneKeys]
    noset_auto

/-- Clone performs no Set (sec-snapshot-clone). -/
theorem noset_clone : ∀ (fuel : Nat) (v orig : XJ P) (st : CSt P), NoSet (clone E fuel v orig st)
  | 0, _, _, _ => NoSet.pure' _
  | fuel + 1, v, orig, (cl, unc) => by
    intro h
    have hrc : ∀ x st, NoSet (clone E fuel x .undef st) := fun x st => noset_clone fuel x .undef st
    have := noset_cloneIdx hE _ hrc; have := noset_cloneKeys hE _ hrc; have := noset_vGet hE
    have := noset_vKeys hE; have := noset_allocObj (P := P); have := noset_fillObj (P := P)
    have := hE; have := fun x => noset_clone fuel x v (cl, unc)
    simp only [clone]
    noset_here

/-- Snapshot performs no Set (sec-snapshot). -/
theorem noset_snapshot (fuel : Nat) (w : Bool) (v : XJ P) : NoSet (snapshot E fuel w v) := by
  have := noset_clone hE; have := noset_warn (P := P)
  unfold snapshot
  noset_auto

end reads

/-- **Reactions that do not write leave the state unchanged (state.snapshot.copy).** A run of an
  effect of the machine whose function is a reaction whose body performs no Set (it reads proxies,
  enumerates their keys and takes snapshots, with getters and `toJSON` that do not write) leaves
  every source but the memory cell unchanged, whether it completes or throws, and depends exactly on
  the sources its body read with Get (Theorem D) (sec-updatereaction, sec-snapshot). -/
theorem react_noset_run (g : Graph (SV P)) (e : Nat) (k : RK) (body : M P Unit) (hb : NoSet body)
    (hge : g.eff e = react k body) (st : St (SV P)) (h : H P) (hm : st.src.val cell = .mem h) :
    ∀ s, s ≠ cell → (runEff g e st).src.val s = st.src.val s := by
  intro s hs
  rw [runEff_src, hge]
  simp only [react, execEff, getU]
  have : (runStart e st).src.val cell = .mem h := hm
  rw [this]
  dsimp only
  obtain ⟨acc', ws', st', h1, _, h3, _⟩ := execEff_toEff g e finish (body (startRun k h)) [] []
    { runStart e st with ds := (runStart e st).ds }
  rw [h1]
  have hσ := (Prg.NoSet.exec g.srcEquals (runStart e st).src.val _ (hb (startRun k h))).1
  have hs' : st'.src.val = ((body (startRun k h)).exec g.srcEquals (runStart e st).src.val).2.2 := h3
  rw [hσ] at hs'
  generalize ((body (startRun k h)).exec g.srcEquals (runStart e st).src.val).1 = res
  cases res with
  | ok a h' =>
    simp only [finish, execEff, setBy_src, set_src_val_eq]
    split
    · rw [hs']; rfl
    · rw [fset_ne _ _ hs, hs']; rfl
  | err x h' =>
    simp only [finish, execEff, setBy_src, set_src_val_eq]
    split
    · rw [hs']; rfl
    · rw [fset_ne _ _ hs, hs']; rfl

/-! ### The values that could not be cloned -/

section unc
variable (E : Env P)

/-- The count of values that could not be cloned only grows along the copy of the indices of an
  array (step 1.d.iii of sec-snapshot-clone). -/
theorem cloneIdx_unc (rc : XJ P → CSt P → M P (XJ P × CSt P))
    (hrc : ∀ x st h, (rc x st h).All (fun r => match r with | .ok (_, st') _ => st.2 ≤ st'.2 | .err _ _ => True))
    (v : XJ P) : ∀ ns acc st h, (cloneIdx E rc v ns acc st h).All
      (fun r => match r with | .ok (_, st') _ => st.2 ≤ st'.2 | .err _ _ => True)
  | [], acc, st, h => by simp [cloneIdx, Prg.All]
  | n :: ns, acc, st, h => by
    simp only [cloneIdx, M.bind_eq, M.bind]
    apply Prg.All.bind (Q := fun _ => True) _ _ (Prg.All.imp (fun _ _ => trivial) _ (show (vHas E v (.idx n) h).All (fun _ => True) from all_true _))
    intro r _
    cases r with
    | err => trivial
    | ok b h1 =>
      dsimp only
      split
      · apply Prg.All.bind (Q := fun _ => True) _ _ (all_true _)
        intro r _
        cases r with
        | err => trivial
        | ok x h2 =>
          dsimp only
          apply Prg.All.bind _ _ (hrc x st h2)
          intro r hr
          cases r with
          | err => trivial
          | ok yst h3 =>
            obtain ⟨y, st2⟩ := yst
            dsimp only at hr ⊢
            exact Prg.All.imp (fun r hr' => by
              cases r with
              | err => trivial
              | ok a _ => exact Nat.le_trans hr hr') _ (cloneIdx_unc rc hrc v ns _ st2 h3)
      · exact cloneIdx_unc rc hrc v ns acc st h1
where
  all_true {α : Type} : ∀ (p : Prg (SV P) α), p.All (fun _ => True)
    | .ret _ => trivial
    | .get _ k => fun v => all_true (k v)
    | .peek _ k => fun v => all_true (k v)
    | .set _ _ k => all_true k

/-- The same along the copy of the keys of a plain object (step 1.e.iii of sec-snapshot-clone). -/
theorem cloneKeys_unc (rc : XJ P → CSt P → M P (XJ P × CSt P))
    (hrc : ∀ x st h, (rc x st h).All (fun r => match r with | .ok (_, st') _ => st.2 ≤ st'.2 | .err _ _ => True))
    (v : XJ P) : ∀ ks acc st h, (cloneKeys E rc v ks acc st h).All
      (fun r => match r with | .ok (_, st') _ => st.2 ≤ st'.2 | .err _ _ => True)
  | [], acc, st, h => by simp [cloneKeys, Prg.All]
  | k :: ks, acc, st, h => by
    simp only [cloneKeys, M.bind_eq, M.bind]
    apply Prg.All.bind (Q := fun _ => True) _ _ (cloneIdx_unc.all_true _)
    intro r _
    cases r with
    | err => trivial
    | ok x h2 =>
      dsimp only
      apply Prg.All.bind _ _ (hrc x st h2)
      intro r hr
      cases r with
      | err => trivial
      | ok yst h3 =>
        obtain ⟨y, st2⟩ := yst
        dsimp only at hr ⊢
        exact Prg.All.imp (fun r hr' => by
          cases r with
          | err => trivial
          | ok a _ => exact Nat.le_trans hr hr') _ (cloneKeys_unc rc hrc v ks _ st2 h3)

/-- Sequencing in which the first operation is ignored: if every continuation satisfies `R`, and
  `R` holds of every exception, the sequence satisfies `R` (sec-reactivity-error-operations). -/
theorem all_bind_any {α β : Type} (m : M P α) (f : α → M P β) (R : Res P β → Prop)
    (hR : ∀ e h', R (.err e h')) (hf : ∀ a h', (f a h').All R) (h : H P) : (M.bind m f h).All R := by
  unfold M.bind
  apply Prg.All.bind (Q := fun _ => True) _ _ (cloneIdx_unc.all_true _)
  intro r _
  cases r with
  | ok a h' => exact hf a h'
  | err e h' => exact hR e h'

/-- **The count of uncloned values only grows (sec-snapshot-clone).** On every path of Clone, the
  number of values that could not be cloned at the end is at least the number at the start: a value
  that step 4 could not clone stays counted, whatever the rest of the copy reads or calls. -/
theorem clone_unc : ∀ (fuel : Nat) (v orig : XJ P) (st : CSt P) (h : H P),
    (clone E fuel v orig st h).All (fun r => match r with | .ok (_, st') _ => st.2 ≤ st'.2 | .err _ _ => True)
  | 0, _, _, st, h => by simp [clone, Prg.All]
  | fuel + 1, v, orig, (cl, unc), h => by
    have hrc : ∀ x st h, (clone E fuel x .undef st h).All
        (fun r => match r with | .ok (_, st') _ => st.2 ≤ st'.2 | .err _ _ => True) :=
      fun x st h => clone_unc fuel x .undef st h
    have hR : ∀ (e : Err) (h' : H P), (fun r : Res P (XJ P × CSt P) => match r with
        | .ok (_, st') _ => (cl, unc).2 ≤ st'.2 | .err _ _ => True) (.err e h') := fun _ _ => trivial
    simp only [clone]
    split
    · simp [Prg.All]
    · simp only [M.pure, Prg.All]; split <;> omega
    · split
      · simp [Prg.All]
      · split
        · exact all_bind_any _ _ _ hR (fun _ _ => Nat.le_refl _) h
        · exact all_bind_any _ _ _ hR (fun _ _ => Nat.le_refl _) h
        · split
          · simp only [M.bind_eq, M.pure_eq]
            refine all_bind_any _ _ _ hR (fun l h1 => all_bind_any _ _ _ hR (fun c h2 => ?_) h1) h
            unfold M.bind
            apply Prg.All.bind _ _ (cloneIdx_unc E _ hrc _ _ [] _ h2)
            intro r hr
            cases r with
            | err => trivial
            | ok pst h3 =>
              obtain ⟨props, st2⟩ := pst
              exact all_bind_any _ _ _ hR (fun _ _ => by simpa [M.pureStd_app, Prg.All] using hr) h3
          · split
            · simp only [M.bind_eq, M.pure_eq]
              refine all_bind_any _ _ _ hR (fun c h1 => all_bind_any _ _ _ hR (fun ks h2 => ?_) h1) h
              unfold M.bind
              apply Prg.All.bind _ _ (cloneKeys_unc E _ hrc _ _ [] _ h2)
              intro r hr
              cases r with
              | err => trivial
              | ok pst h3 =>
                obtain ⟨props, st2⟩ := pst
                exact all_bind_any _ _ _ hR (fun _ _ => by simpa [M.pureStd_app, Prg.All] using hr) h3
            · split
              · exact all_bind_any _ _ _ hR (fun _ _ => Nat.le_refl _) h
              · split
                · split
                  · exact all_bind_any _ _ _ hR (fun x h1 => clone_unc fuel x _ (cl, unc) h1) h
                  · split
                    · simp [Prg.All]
                    · split
                      · simp [Prg.All]
                      · simp only [M.pure, Prg.All]; omega
                · simp only [M.pure, Prg.All]; omega

/-- **Snapshot warns at most once, from the count of Clone (state.snapshot.warning,
  state.snapshot.warning-prod).** Step 3 of Snapshot adds the warning `state_snapshot_uncloneable`
  exactly once to the warnings that Clone left when `warn` is true and the count of uncloned values
  that Clone returns is not zero, and adds nothing otherwise; so in production mode (`warn` false)
  Snapshot adds no warning of its own. This is close to the definition of `snapshot`; the count only
  grows along Clone (`clone_unc`). Not proved: that an uncloneable value at any position of the
  value makes the count non-zero (or the converse); at depth `fuel` Clone returns `undefined`
  without counting. -/
theorem snapshot_warn (fuel : Nat) (w : Bool) (v : XJ P) (h : H P) :
    ∀ (eq : Nat → SV P → SV P → Bool) (σ : Nat → SV P),
      match ((clone E fuel v .undef ([], 0) h).exec eq σ).1 with
      | .ok (c, (_, unc)) h1 =>
        ((snapshot E fuel w v h).exec eq σ).1 =
          .ok c { h1 with warns := h1.warns ++ (if w = true ∧ unc ≠ 0 then ["state_snapshot_uncloneable"] else []) }
      | .err e h1 => ((snapshot E fuel w v h).exec eq σ).1 = .err e h1 := by
  intro eq σ
  simp only [snapshot, M.bind_eq, M.bind]
  rw [Prg.exec_bind]
  generalize (clone E fuel v .undef ([], 0) h).exec eq σ = q
  obtain ⟨res, acts, σ1⟩ := q
  cases res with
  | err e h1 => simp [Prg.exec]
  | ok cst h1 =>
    obtain ⟨c, cl, unc⟩ := cst
    dsimp only
    by_cases hc : w = true ∧ unc ≠ 0
    · simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, warn, M.bind, Prg.bind, Prg.exec,
        M.pureStd_app]
    · simp only [hc, ↓reduceIte, M.pureStd_app, Prg.bind, Prg.exec, List.append_nil]
      cases h1; rfl

end unc

/-! ### The kinds of values that Clone does not copy as objects -/

section kinds
variable (E : Env P)

/-- **A `Date` is copied to a new `Date` with the same time value (state.snapshot.date).** The
  snapshot of a `Date` outside the runtime (that is not a `Map`, a `Set`, an array or a plain object)
  is a new ordinary object of the runtime, distinct from the original, holding the time value of
  the original, and the snapshot reads no source, calls no user function and emits no warning
  (step 1.f of sec-snapshot-clone). -/
theorem snapshot_date (fuel : Nat) (w : Bool) (a : Nat) (h : H P) (hk : E.T.kind a = .date) :
    snapshot E (fuel + 1) w (.ext a) h =
      .ret (.ok (.ho h.objs.length) { h with objs := h.objs ++ [.dateOf a] }) := by
  have hv : vKind E h (.ext a) = some .date := by simp [vKind, proxyOf, hk, kindOf]
  have ha : vIsArray E h (.ext a) = false := by simp [vIsArray, proxyOf, hk, kindOf]
  simp [snapshot, clone, clLookup, hv, ha, allocObj, dateAddr, M.bind, Prg.bind, warn]

/-- **An `EventTarget` is returned as is, without a warning (state.snapshot.event-target).** The
  snapshot of an `EventTarget` without a callable `toJSON` is the value itself, and the snapshot
  changes nothing: no source is read, no user function is called, no object is created and no
  warning is emitted (step 2 of sec-snapshot-clone). -/
theorem snapshot_event_target (fuel : Nat) (w : Bool) (a : Nat) (h : H P)
    (hk : E.T.kind a = .eventTarget) (hj : E.T.toJSON a = none) :
    snapshot E (fuel + 1) w (.ext a) h = .ret (.ok (.ext a) h) := by
  have hv : vKind E h (.ext a) = some .eventTarget := by simp [vKind, proxyOf, hk, kindOf]
  have ha : vIsArray E h (.ext a) = false := by simp [vIsArray, proxyOf, hk, kindOf]
  have he : isEventTarget E h (.ext a) = true := by simp [isEventTarget, hk, kindOf]
  simp [snapshot, clone, clLookup, hv, ha, hj, he, M.bind, Prg.bind]

/-- **An object with a callable `toJSON` is replaced by the snapshot of what `toJSON` returns
  (state.snapshot.tojson).** For an object outside the runtime that is not a plain object, an array,
  a `Map`, a `Set` or a `Date`, and whose `toJSON` is callable, Clone calls `toJSON` with the object
  as `this` and no argument, and the copy is the Clone of its result, with the object as
  `original` (so a cycle back to the object gives the copy, step 1.g of sec-snapshot-clone). -/
theorem clone_tojson (fuel : Nat) (a : Nat) (f : Nat) (orig : XJ P) (cl : List (XJ P × XJ P))
    (unc : Nat) (h : H P) (hk : E.T.kind a ≠ .plain ∧ E.T.kind a ≠ .array ∧ E.T.kind a ≠ .map ∧
      E.T.kind a ≠ .set ∧ E.T.kind a ≠ .date ∧ ∀ i, E.T.kind a ≠ .wrapper i)
    (hj : E.T.toJSON a = some f) (hc : clLookup cl (.ext a) = none) :
    clone E (fuel + 1) (.ext a) orig (cl, unc) h =
      M.bind (E.fns f (.ext a) []) (fun x => clone E fuel x (.ext a) (cl, unc)) h := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  have hpx : proxyOf E (.ext a) = none := by
    unfold proxyOf
    dsimp only
    cases hk' : E.T.kind a with
    | wrapper i => exact absurd hk' (h6 i)
    | _ => rfl
  have hv : vKind E h (.ext a) = some (E.T.kind a) := by simp [vKind, hpx, kindOf]
  have ha : vIsArray E h (.ext a) = false := by simp [vIsArray, hpx, kindOf, h2]
  simp only [clone, hc, hv, ha, hj]
  split
  · rename_i hm; exact absurd (Option.some.inj hm) h3
  · rename_i hm; exact absurd (Option.some.inj hm) h4
  · simp [h1, h5]

/-- **Structured clone (state.snapshot.structured-clone, state.snapshot.uncloneable).** For an
  object outside the runtime that is none of the kinds above, has no callable `toJSON` and is not
  an `EventTarget`, the snapshot is the result of StructuredClone if it succeeds, with no warning,
  and otherwise the object itself, with exactly one warning `state_snapshot_uncloneable` in
  development mode and none in production (steps 3 and 4 of sec-snapshot-clone, step 3 of
  sec-snapshot). Nothing else happens: no source is read and no user function is called. -/
theorem snapshot_structured (fuel : Nat) (w : Bool) (a : Nat) (h : H P)
    (hk : E.T.kind a ≠ .plain ∧ E.T.kind a ≠ .array ∧ E.T.kind a ≠ .map ∧ E.T.kind a ≠ .set ∧
      E.T.kind a ≠ .date ∧ E.T.kind a ≠ .eventTarget ∧ ∀ i, E.T.kind a ≠ .wrapper i)
    (hj : E.T.toJSON a = none) :
    snapshot E (fuel + 1) w (.ext a) h =
      if E.T.clone a = true then .ret (.ok (.ext (E.T.cloneOf a)) h)
      else .ret (.ok (.ext a) (if w = true then { h with warns := h.warns ++ ["state_snapshot_uncloneable"] } else h)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk
  have hpx : proxyOf E (.ext a) = none := by
    unfold proxyOf
    dsimp only
    cases hk' : E.T.kind a with
    | wrapper i => exact absurd hk' (h7 i)
    | _ => rfl
  have hv : vKind E h (.ext a) = some (E.T.kind a) := by simp [vKind, hpx, kindOf]
  have ha : vIsArray E h (.ext a) = false := by simp [vIsArray, hpx, kindOf, h2]
  have he : isEventTarget E h (.ext a) = false := by simp [isEventTarget, kindOf, h6]
  simp only [snapshot, M.bind_eq, M.bind, clone, clLookup, hv, ha, hj, he]
  split
  · rename_i hm; exact absurd (Option.some.inj hm) h3
  · rename_i hm; exact absurd (Option.some.inj hm) h4
  · simp only [Option.some.injEq, h1, h5, ↓reduceIte, Bool.false_eq_true]
    by_cases hc : E.T.clone a = true
    · simp [hc, M.pure, Prg.bind]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, M.pure, Prg.bind]
      cases w
      · simp [M.pureStd_app, Prg.bind]
      · simp [warn, M.bind, M.pureStd_app, Prg.bind]

end kinds

end SvelteReactivity.StateExt
