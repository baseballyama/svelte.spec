/-
  Annex D.1, package 07-reactivity-02: versions identify values.

  TeardownValue (sec-teardownvalue) decides by versions whether the value that a derived has now is
  also its value in the teardown view: if each dependency has, in the view, the version that the last
  run of the derived read, the value is kept (step 3.b). That is right only because two writes never
  get the same version (sec-newversion), also when one of them is a write that the view undoes. This
  file states it as an invariant of the machine (`Known`): there is one owner, a signal with a value,
  of every version up to WriteVersion, and the sources, the deriveds, the recorded dependencies, the
  entries of [[Previous]] and those of TeardownView all have the versions of their owners.

  The operations on deriveds (`upd_known`, `getEff_known`, `getU_known`, `checkDepsTop_known`,
  `linkEff_known`) and Set (`set_known`) keep it.

  Clause references: sec-newversion, sec-get, sec-isdirty, sec-updatederived, sec-executederived,
  sec-commitdependencies, sec-setderivedvalue, sec-removereaction, sec-reconnect, sec-internalset,
  sec-recordpreviousvalue, sec-teardownvalue.
-/
import SvelteReactivity.Pkg05DerivedEffects06Teardown

namespace SvelteReactivity.Pkg07Reactivity02

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Owners of versions -/

/-- The version `n` of the signal `s` came with the value `v`: 0 is the version of the initial value
  of a source (`a0`), and every other version up to WriteVersion (`w`) has the owner `H n`
  (sec-newversion). -/
def Own (H : Nat → Sig × V) (a0 : Nat → V) (w : Nat) (s : Sig) (n : Nat) (v : V) : Prop :=
  n ≤ w ∧ if n = 0 then ∃ i, s = .src i ∧ v = a0 i else H n = (s, v)

theorem Own.unique {H : Nat → Sig × V} {a0 : Nat → V} {w : Nat} {s : Sig} {n : Nat} {v v' : V}
    (h : Own H a0 w s n v) (h' : Own H a0 w s n v') : v = v' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  split at h
  · rename_i h0
    rw [ite_eq_left h0] at h'
    obtain ⟨i, rfl, rfl⟩ := h
    obtain ⟨j, hj, rfl⟩ := h'
    cases hj; rfl
  · rename_i h0
    rw [ite_eq_right h0, h] at h'
    exact (Prod.mk.inj h').2

/-- A new version (sec-newversion) does not change the owners of the others. -/
theorem Own.grow {H : Nat → Sig × V} {a0 : Nat → V} {w : Nat} {s : Sig} {n : Nat} {v : V} (o : Sig × V)
    (h : Own H a0 w s n v) : Own (fset H (w + 1) o) a0 (w + 1) s n v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨Nat.le_succ_of_le h1, ?_⟩
  split
  · rename_i h0; rw [ite_eq_left h0] at h2; exact h2
  · rename_i h0; rw [ite_eq_right h0] at h2; rw [fset_ne _ _ (by omega)]; exact h2

theorem Own.new (H : Nat → Sig × V) (a0 : Nat → V) (w : Nat) (s : Sig) (v : V) :
    Own (fset H (w + 1) (s, v)) a0 (w + 1) s (w + 1) v := by
  refine ⟨Nat.le_refl _, ?_⟩
  rw [ite_eq_right (Nat.succ_ne_zero w), fset_same]

/-- **Versions identify values** in the state `ds` of the deriveds: there are owners such that every
  derived with a value, every recorded dependency (its ghost field `val` is the value that the read
  returned) and every triple of `E` (the versions kept elsewhere) has the version of its owner. The
  last clause is about statuses: a clean derived has a value (sec-setderivedvalue). -/
def Vers (E : Sig → Nat → V → Prop) (ds : DSt V) : Prop :=
  ∃ (H : Nat → Sig × V) (a0 : Nat → V),
    (∀ s n v, E s n v → Own H a0 ds.wv s n v) ∧
    (∀ j v, ds.val j = some v → Own H a0 ds.wv (.der j) (ds.ver j) v) ∧
    (∀ x, ∀ d ∈ ds.deps x, Own H a0 ds.wv d.sig d.ver d.val) ∧
    ∀ x, ds.status x = .clean → (ds.val x).isSome

theorem Vers.mono {E E' : Sig → Nat → V → Prop} {ds : DSt V} (h : Vers E ds)
    (hE : ∀ s n v, E' s n v → E s n v) : Vers E' ds := by
  obtain ⟨H, a0, h1, h2, h3, h4⟩ := h
  exact ⟨H, a0, fun s n v e => h1 s n v (hE s n v e), h2, h3, h4⟩

/-- The value of a derived can be added to the versions kept elsewhere: it is recorded as a
  dependency by the run that reads it (step 4 of sec-get). -/
theorem Vers.addDer {E : Sig → Nat → V → Prop} {ds : DSt V} (h : Vers E ds) {j : Nat} {v : V}
    (hj : ds.val j = some v) :
    Vers (fun s n x => E s n x ∨ (s = .der j ∧ n = ds.ver j ∧ x = v)) ds := by
  obtain ⟨H, a0, h1, h2, h3, h4⟩ := h
  refine ⟨H, a0, fun s n x e => ?_, h2, h3, h4⟩
  rcases e with e | ⟨rfl, rfl, rfl⟩
  · exact h1 s n x e
  · exact h2 j x hj

/-- An operation that changes no value, version or dependency of a derived, and that makes only
  deriveds with a value clean: connection and disconnection (sec-reconnect, sec-removereaction),
  marking (sec-markreactions). -/
def Links (ds ds' : DSt V) : Prop :=
  ds'.val = ds.val ∧ ds'.ver = ds.ver ∧ ds'.deps = ds.deps ∧ ds'.wv = ds.wv ∧
  ∀ x, ds'.status x = .clean → ds.status x = .clean ∨ (ds.val x).isSome

theorem Links.refl (ds : DSt V) : Links ds ds := ⟨rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem Links.trans {a b c : DSt V} (h1 : Links a b) (h2 : Links b c) : Links a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  refine ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun x h => ?_⟩
  rcases b5 x h with h | h
  · exact a5 x h
  · rw [a1] at h; exact Or.inr h

theorem Links.vers {E : Sig → Nat → V → Prop} {ds ds' : DSt V} (h : Links ds ds') (hv : Vers E ds) :
    Vers E ds' := by
  obtain ⟨H, a0, h1, h2, h3, h4⟩ := hv
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨H, a0, by rw [a4]; exact h1, by rw [a1, a2, a4]; exact h2, by rw [a3, a4]; exact h3, fun x hx => ?_⟩
  rw [a1]
  rcases a5 x hx with h | h
  · exact h4 x h
  · exact h

theorem Links.foldl {α : Type} (f : DSt V → α → DSt V) (l : List α)
    (hf : ∀ a x, x ∈ l → Links a (f a x)) : ∀ (ds : DSt V), Links ds (l.foldl f ds) := by
  induction l with
  | nil => intro ds; exact Links.refl ds
  | cons x l ih =>
    intro ds
    exact (hf ds x (by simp)).trans (ih (fun a y hy => hf a y (by simp [hy])) _)

theorem addRx_links (ds : DSt V) (s : Sig) (r : Rx) : Links ds (addRx ds s r) := by
  unfold addRx; split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem dropRx_links (ds : DSt V) (s : Sig) (r : Rx) : Links ds (dropRx ds s r) :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem setConn_links (ds : DSt V) (j : Nat) : Links ds { ds with conn := fset ds.conn j true } :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem disconnect_links (ds : DSt V) (j : Nat) : Links ds (disconnect ds j) := by
  refine ⟨rfl, rfl, rfl, rfl, fun x h => ?_⟩
  unfold disconnect at h
  dsimp only at h
  split at h
  · rename_i hs
    by_cases hx : x = j
    · subst hx; exact Or.inr hs
    · rw [fset_ne _ _ hx] at h; exact Or.inl h
  · exact Or.inl h

theorem removeDer_links (rm : Variant) (stk : Stk) : ∀ (j : Nat) (r : Rx) (ds : DSt V),
    Links ds (removeDer rm stk j r ds) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro r ds
  rw [removeDer]
  dsimp only
  split
  · refine ((dropRx_links ds _ r).trans (disconnect_links _ j)).trans (Links.foldl _ _ (fun a d _ => ?_) _)
    split
    · exact dropRx_links _ _ _
    · split
      · rename_i j' _ h; exact ih j' h _ a
      · exact Links.refl a
  · exact dropRx_links ds _ r

theorem removeR_links (rm : Variant) (stk : Stk) (s : Sig) (r : Rx) (ds : DSt V) :
    Links ds (removeR rm stk s r ds) := by
  cases s with
  | src i => exact dropRx_links ds _ r
  | der j => exact removeDer_links rm stk j r ds

theorem recon_links : ∀ (j : Nat) (ds : DSt V), Links ds (recon j ds) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro ds
  rw [recon]
  refine (setConn_links ds j).trans (Links.foldl _ _ (fun a d _ => ?_) _)
  dsimp only
  split
  · exact addRx_links _ _ _
  · split
    · rename_i j' _ h
      split
      · exact addRx_links _ _ _
      · exact (addRx_links _ _ _).trans (ih j' h _)
    · exact addRx_links _ _ _

theorem mark_links (ds : DSt V) (f h : Nat → Bool) :
    Links ds { ds with status := fun k => markStatus (f k) (h k) (ds.status k) } :=
  ⟨rfl, rfl, rfl, rfl, fun _ hx => Or.inl (markStatus_clean hx).2⟩

/-! ### Get and UpdateDerived -/

section
variable (g : Graph V) (σ : Src V)

/-- The versions kept elsewhere contain those of the sources. -/
def HasSrc (E : Sig → Nat → V → Prop) : Prop := ∀ i, E (.src i) (σ.ver i) (σ.val i)

/-- What an operation on deriveds keeps: versions identify values, and a derived that has a value
  still has one. -/
def VStep (E : Sig → Nat → V → Prop) (ds ds' : DSt V) : Prop :=
  Vers E ds' ∧ ∀ x, (ds.val x).isSome → (ds'.val x).isSome

theorem VStep.trans {E : Sig → Nat → V → Prop} {a b c : DSt V} (h1 : VStep E a b) (h2 : VStep E b c) :
    VStep E a c := ⟨h2.1, fun x h => h2.2 x (h1.2 x h)⟩

theorem VStep.ofLinks {E : Sig → Nat → V → Prop} {a b : DSt V} (h : Links a b) (ha : Vers E a) : VStep E a b :=
  ⟨h.vers ha, fun x hx => by rw [h.1]; exact hx⟩

/-- What a handle for UpdateDerived guarantees (sec-updatederived): it keeps the invariant, whatever
  the versions kept elsewhere, and leaves the derived with a value. -/
def RecV (k : Nat) (rec : Rec V k) : Prop :=
  ∀ (E : Sig → Nat → V → Prop) stk j (h : j < k) ds, HasSrc σ E → Vers E ds →
    VStep E ds (rec stk j h ds) ∧ ((rec stk j h ds).val j).isSome

variable {σ}

theorem connGet_vers {E : Sig → Nat → V → Prop} (act : Bool) (j : Nat) (u : DSt V → DSt V)
    (hu : ∀ ds, Vers E ds → VStep E ds (u ds) ∧ ((u ds).val j).isSome) (ds : DSt V) (h : Vers E ds) :
    VStep E ds (connGet act j u ds) ∧ ((connGet act j u ds).val j).isSome := by
  unfold connGet
  dsimp only
  have h1 : Links ds (if (act && !ds.conn j) = true then { ds with conn := fset ds.conn j true } else ds) := by
    split
    · exact setConn_links ds j
    · exact Links.refl ds
  generalize (if (act && !ds.conn j) = true then { ds with conn := fset ds.conn j true } else ds) = ds1 at h1 ⊢
  obtain ⟨h2, h3⟩ := hu ds1 (h1.vers h)
  have h4 := (VStep.ofLinks h1 h).trans h2
  split
  · have h5 := recon_links j (u ds1)
    exact ⟨h4.trans (VStep.ofLinks h5 h4.1), by rw [h5.1]; exact h3⟩
  · exact ⟨h4, h3⟩

theorem getBelow_vers {k : Nat} {rec : Rec V k} (hrec : RecV σ k rec) {E : Sig → Nat → V → Prop}
    (hE : HasSrc σ E) (stk : Stk) (s : Sig) (hs : ∀ j, s = .der j → j < k) (ds : DSt V) (h : Vers E ds) :
    VStep E ds (getBelow σ k rec stk s ds).1 ∧
    Vers (fun s' n x => E s' n x ∨ (s' = s ∧ n = curVer σ (getBelow σ k rec stk s ds).1 s ∧
      x = (getBelow σ k rec stk s ds).2)) (getBelow σ k rec stk s ds).1 := by
  cases s with
  | src i =>
    refine ⟨⟨h, fun _ h => h⟩, h.mono (fun s n x e => ?_)⟩
    rcases e with e | ⟨rfl, rfl, rfl⟩
    · exact e
    · exact hE i
  | der j =>
    have hj := hs j rfl
    simp only [getBelow, hj, dite_true]
    obtain ⟨h1, h2⟩ := connGet_vers (E := E) (ds.conn k) j (rec stk j hj) (fun ds h => hrec E stk j hj ds hE h) ds h
    refine ⟨h1, ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
    rw [hv]
    exact h1.1.addDer hv

theorem runProg_vers {k : Nat} {rec : Rec V k} (hrec : RecV σ k rec) (stk : Stk) :
    ∀ (p : Prog V) (acc : List (Dep V)) (E : Sig → Nat → V → Prop) (ds : DSt V), p.Below k → HasSrc σ E →
    Vers E ds → (∀ d ∈ acc, E d.sig d.ver d.val) →
    let r := runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) p acc ds
    VStep (fun s n x => E s n x ∨ ∃ d ∈ r.2.2, s = d.sig ∧ n = d.ver ∧ x = d.val) ds r.1
  | .pure v, acc, E, ds, _, _, h, ha => by
    refine ⟨h.mono (fun s n x e => ?_), fun _ h => h⟩
    rcases e with e | ⟨d, hd, rfl, rfl, rfl⟩
    · exact e
    · exact ha d hd
  | .read s kp, acc, E, ds, hb, hE, h, ha => by
    obtain ⟨h1, h2⟩ := getBelow_vers hrec hE ((sigs acc ++ [s]) :: stk) s hb.1 ds h
    simp only [runProg]
    generalize getBelow σ k rec ((sigs acc ++ [s]) :: stk) s ds = r at h1 h2
    obtain ⟨ds1, x⟩ := r
    dsimp only at h1 h2 ⊢
    have h3 := runProg_vers hrec stk (kp x) (record acc s (curVer σ ds1 s) x) _ ds1 (hb.2 x)
      (fun i => Or.inl (hE i)) h2 (fun d hd => by
        unfold record at hd
        split at hd
        · exact Or.inl (ha d hd)
        · rcases List.mem_append.mp hd with hd | hd
          · exact Or.inl (ha d hd)
          · rw [List.mem_singleton] at hd; subst hd; exact Or.inr ⟨rfl, rfl, rfl⟩)
    exact ⟨h3.1.mono (fun s n x e => e.imp Or.inl id), fun x hx => h3.2 x (h1.2 x hx)⟩

theorem commitDer_vers {E : Sig → Nat → V → Prop} (stk : Stk) (k : Nat) (acc : List (Dep V)) (v : V)
    (ds : DSt V) (h : Vers (fun s n x => E s n x ∨ ∃ d ∈ acc, s = d.sig ∧ n = d.ver ∧ x = d.val) ds) :
    VStep E ds (commitDer g stk k acc v ds) ∧ ((commitDer g stk k acc v ds).val k).isSome := by
  unfold commitDer
  dsimp only
  -- steps 2 to 4 of CommitDependencies: the dependencies, then only links
  have h1 : Vers E { ds with deps := fset ds.deps k acc } := by
    obtain ⟨H, a0, e1, e2, e3, e4⟩ := h
    refine ⟨H, a0, fun s n x e => e1 s n x (Or.inl e), e2, fun x d hd => ?_, e4⟩
    dsimp only at hd
    by_cases hx : x = k
    · subst hx; rw [fset_same] at hd; exact e1 _ _ _ (Or.inr ⟨d, hd, rfl, rfl, rfl⟩)
    · rw [fset_ne _ _ hx] at hd; exact e3 x d hd
  have h2 : Links ({ ds with deps := fset ds.deps k acc } : DSt V)
      (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }) := by
    split
    · refine Links.trans (Links.foldl _ _ (fun a s _ => ?_) _) (Links.foldl _ _ (fun a s _ => ?_) _)
      · split
        · exact Links.refl a
        · exact addRx_links _ _ _
      · split
        · exact Links.refl a
        · exact removeR_links _ _ _ _ _
    · exact Links.refl _
  generalize (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }) = ds2 at h2 ⊢
  have h3 := h2.vers h1
  have hval : ds2.val = ds.val := h2.1
  -- SetDerivedValue: the value and its new version, or the value that was there
  have fin : ∀ ds3 : DSt V, Vers E ds3 → (ds3.val k).isSome → (∀ x, (ds.val x).isSome → (ds3.val x).isSome) →
      VStep E ds { ds3 with
        status := fset ds3.status k (if ds3.conn k || acc.isEmpty then .clean else .maybeDirty),
        runs := fset ds3.runs k (ds3.runs k + 1) } ∧ (ds3.val k).isSome := by
    intro ds3 ⟨H, a0, e1, e2, e3, e4⟩ hk hm
    refine ⟨⟨⟨H, a0, e1, e2, e3, fun x hx => ?_⟩, hm⟩, hk⟩
    dsimp only at hx ⊢
    by_cases hxk : x = k
    · subst hxk; exact hk
    · rw [fset_ne _ _ hxk] at hx; exact e4 x hx
  split
  · rename_i hs
    refine fin ds2 h3 ?_ (fun x hx => by rw [hval]; exact hx)
    cases hv : ds2.val k with
    | none => rw [hv] at hs; simp [derSame] at hs
    | some w => rfl
  · refine fin _ ?_ (by simp) (fun x hx => ?_)
    · obtain ⟨H, a0, e1, e2, e3, e4⟩ := h3
      refine ⟨fset H (ds2.wv + 1) (.der k, v), a0, fun s n x e => (e1 s n x e).grow _, fun j x hx => ?_,
        fun x d hd => (e3 x d hd).grow _, fun x hx => ?_⟩
      · dsimp only at hx ⊢
        by_cases hj : j = k
        · subst hj
          rw [fset_same] at hx ⊢
          cases hx
          exact Own.new H a0 ds2.wv (.der j) v
        · rw [fset_ne _ _ hj] at hx ⊢
          exact (e2 j x hx).grow _
      · dsimp only at hx ⊢
        by_cases hxk : x = k
        · subst hxk; simp
        · rw [fset_ne _ _ hxk]; exact e4 x hx
    · dsimp only
      by_cases hxk : x = k
      · subst hxk; simp
      · rw [fset_ne _ _ hxk, hval]; exact hx

theorem checkDeps_vers {k : Nat} {rec : Rec V k} (hrec : RecV σ k rec) {E : Sig → Nat → V → Prop}
    (hE : HasSrc σ E) (stk : Stk) : ∀ (l : List (Dep V)) (ds : DSt V), Vers E ds →
    VStep E ds (checkDeps σ k rec stk l ds).2
  | [], ds, h => ⟨h, fun _ h => h⟩
  | d :: rest, ds, h => by
    unfold checkDeps
    split
    · split
      · exact checkDeps_vers hrec hE stk rest ds h
      · exact ⟨h, fun _ h => h⟩
    · split
      · rename_i j _ hj
        obtain ⟨h1, _⟩ := hrec E stk j hj ds hE h
        dsimp only
        split
        · exact h1.trans (checkDeps_vers hrec hE stk rest _ h1.1)
        · exact h1
      · exact ⟨h, fun _ h => h⟩

theorem isDirtyDer_vers {k : Nat} {rec : Rec V k} (hrec : RecV σ k rec) {E : Sig → Nat → V → Prop}
    (hE : HasSrc σ E) (stk : Stk) (ds : DSt V) (h : Vers E ds) :
    VStep E ds (isDirtyDer σ k rec stk ds).2 ∧
    ((isDirtyDer σ k rec stk ds).1 = false → ((isDirtyDer σ k rec stk ds).2.val k).isSome) := by
  unfold isDirtyDer
  split
  · rename_i hs
    have h' := h
    obtain ⟨_, _, _, _, _, h4⟩ := h'
    exact ⟨⟨h, fun _ h => h⟩, fun _ => h4 k hs⟩
  · exact ⟨⟨h, fun _ h => h⟩, fun h => by simp at h⟩
  · split
    · exact ⟨⟨h, fun _ h => h⟩, fun h => by simp at h⟩
    · rename_i hn
      have hk : (ds.val k).isSome := by cases hv : ds.val k <;> simp_all
      have h1 := checkDeps_vers hrec hE stk (ds.deps k) ds h
      dsimp only
      split
      · exact ⟨h1, fun h => by simp at h⟩
      · have h2 : Links (checkDeps σ k rec stk (ds.deps k) ds).2
            { (checkDeps σ k rec stk (ds.deps k) ds).2 with
              status := if (checkDeps σ k rec stk (ds.deps k) ds).2.conn k = true then
                fset (checkDeps σ k rec stk (ds.deps k) ds).2.status k .clean
                else (checkDeps σ k rec stk (ds.deps k) ds).2.status } := by
          refine ⟨rfl, rfl, rfl, rfl, fun x hx => ?_⟩
          dsimp only at hx
          split at hx
          · by_cases hxk : x = k
            · subst hxk; exact Or.inr (h1.2 x hk)
            · rw [fset_ne _ _ hxk] at hx; exact Or.inl hx
          · exact Or.inl hx
        exact ⟨h1.trans (VStep.ofLinks h2 h1.1), fun _ => h1.2 k hk⟩

variable (σ)

/-- **UpdateDerived keeps the versions unique** (sec-updatederived, sec-newversion), and leaves the
  derived with a value. -/
theorem upd_vers (hgr : g.Acyclic) {E : Sig → Nat → V → Prop} (hE : HasSrc σ E) (stk : Stk) (k : Nat)
    (ds : DSt V) (h : Vers E ds) :
    VStep E ds (upd g σ stk k ds) ∧ ((upd g σ stk k ds).val k).isSome := by
  rw [upd_eq]
  have hrec : RecV σ k (fun stk' j _ ds' => upd g σ stk' j ds') :=
    fun E stk' j hj ds' hE' h' => upd_vers hgr hE' stk' j ds' h'
  unfold updStep
  obtain ⟨h1, h2⟩ := isDirtyDer_vers hrec hE stk ds h
  dsimp only
  split
  · have h3 := runProg_vers hrec stk (g.fn k) [] E _ (hgr k) hE h1.1 (fun d hd => by simp at hd)
    unfold executeDer
    dsimp only at h3 ⊢
    obtain ⟨h4, h5⟩ := commitDer_vers g (E := E) stk k _ _ _ h3.1
    exact ⟨⟨h4.1, fun x hx => h4.2 x (h3.2 x (h1.2 x hx))⟩, h5⟩
  · rename_i hb; exact ⟨h1, h2 (by simpa using hb)⟩
termination_by k

theorem getEff_vers (hgr : g.Acyclic) {E : Sig → Nat → V → Prop} (hE : HasSrc σ E) (stk : Stk) (s : Sig)
    (ds : DSt V) (h : Vers E ds) : Vers E (getEff g σ stk s ds).1 := by
  cases s with
  | src i => exact h
  | der j => exact (connGet_vers true j (upd g σ stk j) (fun ds h => upd_vers g σ hgr hE stk j ds h) ds h).1.1

theorem getU_vers (hgr : g.Acyclic) {E : Sig → Nat → V → Prop} (hE : HasSrc σ E) (stk : Stk) (s : Sig)
    (ds : DSt V) (h : Vers E ds) : Vers E (getU g σ stk s ds).1 := by
  cases s with
  | src i => exact h
  | der j => exact (upd_vers g σ hgr hE stk j ds h).1.1

theorem get_vers (hgr : g.Acyclic) {E : Sig → Nat → V → Prop} (hE : HasSrc σ E) (s : Sig)
    (ds : DSt V) (h : Vers E ds) : Vers E (get g σ s ds).1 := by
  cases s with
  | src i => exact h
  | der j => exact (upd_vers g σ hgr hE [] j ds h).1.1

theorem checkDepsTop_vers (hgr : g.Acyclic) {E : Sig → Nat → V → Prop} (hE : HasSrc σ E) :
    ∀ (l : List (Dep V)) (ds : DSt V), Vers E ds → Vers E (checkDepsTop g σ l ds).2
  | [], _, h => h
  | d :: rest, ds, h => by
    unfold checkDepsTop
    split
    · split
      · exact checkDepsTop_vers hgr hE rest ds h
      · exact h
    · rename_i j _
      have h1 := (upd_vers g σ hgr hE [] j ds h).1.1
      dsimp only
      split
      · exact checkDepsTop_vers hgr hE rest _ h1
      · exact h1

end

/-! ### The invariant of the machine -/

section
variable (g : Graph V)

/-- The versions that the machine keeps outside the deriveds: those of the sources, of the entries of
  [[Previous]] of the current batch (sec-recordpreviousvalue) and of the entries of TeardownView
  (sec-teardown-view). -/
def Kept (st : St V) (s : Sig) (n : Nat) (v : V) : Prop :=
  ∃ i, s = .src i ∧ ((n = st.src.ver i ∧ v = st.src.val i) ∨ st.prev i = some (v, n) ∨ st.tview i = some (v, n))

/-- **The invariant**: the invariants of the deriveds and of connection of the base machine, and
  versions identify values, those of the undone writes included. -/
def Known (st : St V) : Prop :=
  Good g st.src st.ds ∧ ConnP NoP st.ds ∧ Vers (Kept st) st.ds

theorem kept_src (st : St V) : HasSrc st.src (Kept st) := fun i => ⟨i, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem set_known {st : St V} (h : Known g st) (i : Nat) (v : V) : Known g (set g st i v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨set_good g h1 h2 i v, set_connP g h2 i v, ?_⟩
  by_cases he : g.srcEquals i v (st.src.val i) = true
  · rw [set_eq_self g st i v he]; exact h3
  · unfold set
    rw [ite_eq_right he]
    dsimp only
    obtain ⟨H, a0, e1, e2, e3, e4⟩ := h3
    refine (mark_links _ _ _).vers (E := _) ?_
    refine ⟨fset H (st.ds.wv + 1) (.src i, v), a0, fun s n x e => ?_, fun j x hx => (e2 j x hx).grow _,
      fun x d hd => (e3 x d hd).grow _, e4⟩
    have hold : ∀ j n x, recPrev st i j = some (x, n) → Kept st (.src j) n x := by
      intro j n x hj
      rw [TView.recPrev_apply] at hj
      split at hj
      · rename_i hc; obtain ⟨_, rfl⟩ := hc
        cases hj; exact ⟨j, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, rfl, Or.inr (Or.inl hj)⟩
    obtain ⟨j, rfl, e | e | e⟩ := e
    · obtain ⟨rfl, rfl⟩ := e
      show Own _ _ _ _ (fset st.src.ver i (st.ds.wv + 1) j) (fset st.src.val i v j)
      by_cases hj : j = i
      · subst hj; rw [fset_same, fset_same]; exact Own.new H a0 st.ds.wv (.src j) v
      · rw [fset_ne _ _ hj, fset_ne _ _ hj]; exact (e1 _ _ _ ⟨j, rfl, Or.inl ⟨rfl, rfl⟩⟩).grow _
    · exact (e1 _ _ _ (hold j n x e)).grow _
    · have : recView st i j = some (x, n) := e
      unfold recView at this
      split at this
      · by_cases hj : j = i
        · subst hj; rw [fset_same] at this; exact (e1 _ _ _ (hold j n x this)).grow _
        · rw [fset_ne _ _ hj] at this; exact (e1 _ _ _ ⟨j, rfl, Or.inr (Or.inr this)⟩).grow _
      · exact (e1 _ _ _ ⟨j, rfl, Or.inr (Or.inr this)⟩).grow _

/-- A state with the same sources, [[Previous]] and TeardownView, or with fewer entries, and other
  deriveds that satisfy the invariant. -/
theorem Known.of {st st' : St V} (h : Known g st) (hs : st'.src = st.src)
    (hp : ∀ i e, st'.prev i = some e → st.prev i = some e ∨ st.tview i = some e)
    (ht : ∀ i e, st'.tview i = some e → st.prev i = some e ∨ st.tview i = some e)
    (hd : st'.ds = st.ds) : Known g st' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [hs, hd]; exact h1, by rw [hd]; exact h2, ?_⟩
  rw [hd]
  refine h3.mono (fun s n v e => ?_)
  obtain ⟨i, rfl, e | e | e⟩ := e
  · rw [hs] at e; exact ⟨i, rfl, Or.inl e⟩
  · exact ⟨i, rfl, Or.inr (hp i _ e)⟩
  · exact ⟨i, rfl, Or.inr (ht i _ e)⟩

theorem tdw_known {st : St V} (h : Known g st) (i : Nat) (v : V) : Known g (TView.tdw g st i v) := by
  refine (set_known g h i v).of g rfl (fun j e he => Or.inl he) (fun j e he => ?_) rfl
  have he : fset (set g st i v).tview i none j = some e := he
  by_cases hj : j = i
  · subst hj; rw [fset_same] at he; cases he
  · rw [fset_ne _ _ hj] at he; exact Or.inr he

theorem getEff_known (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Known g st) (stk : Stk) (s : Sig) :
    Known g { st with ds := (getEff g st.src stk s st.ds).1 } := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, _⟩ := getEff_ok g hgr hrm st.src stk s st.ds h1 h2
  exact ⟨a, b, getEff_vers g st.src hgr (kept_src st) stk s st.ds h3⟩

theorem getU_known (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Known g st) (stk : Stk) (s : Sig) :
    Known g { st with ds := (getU g st.src stk s st.ds).1 } := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, _⟩ := getU_ok g hgr hrm st.src stk s st.ds h1 h2
  exact ⟨a, b, getU_vers g st.src hgr (kept_src st) stk s st.ds h3⟩

theorem get_known (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Known g st) (s : Sig) :
    Known g { st with ds := (get g st.src s st.ds).1 } := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, _⟩ := get_ok g hgr hrm h1 h2 s
  exact ⟨a, b, get_vers g st.src hgr (kept_src st) s st.ds h3⟩

theorem isDirtyEff_known (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Known g st) (e : Nat) :
    Known g (isDirtyEff g st e).2 := by
  unfold isDirtyEff
  split
  · exact h
  · exact h
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨a, b, _⟩ := checkDepsTop_ok g hgr hrm st.src (st.effDeps e) st.ds h1 h2
    have c := checkDepsTop_vers g st.src hgr (kept_src st) (st.effDeps e) st.ds h3
    dsimp only
    split <;> exact ⟨a, b, c⟩

/-- Step 4 of CommitDependencies for an effect (sec-commitdependencies) and step 3 of DestroyEffect
  (sec-destroyeffect) keep the invariant: they only change links. -/
theorem linkEff_known (hrm : g.Std) {st : St V} (h : Known g st) (e : Nat) (old new : List Sig) :
    Known g { st with ds := linkEff g e old new st.ds } := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : Links st.ds (linkEff g e old new st.ds) := by
    unfold linkEff
    refine Links.trans (Links.foldl _ _ (fun a s _ => ?_) _) (Links.foldl _ _ (fun a s _ => ?_) _)
    · split
      · exact Links.refl a
      · exact addRx_links _ _ _
    · split
      · exact Links.refl a
      · exact removeR_links _ _ _ _ _
  have hgc : Good g st.src (linkEff g e old new st.ds) ∧ ConnP NoP (linkEff g e old new st.ds) := by
    unfold linkEff
    rw [hrm.1]
    obtain ⟨e1, w1, c1, s1, _⟩ := addsEff_spec e old new st.ds
    generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) st.ds = ds1 at e1 w1 c1 s1
    obtain ⟨B, hB⟩ := exists_bound old
    have hr := removesEff_spec e new B old ds1 hB
    generalize old.foldl (fun a s => if s ∈ new then a else removeR .spec [new] s (.eff e) a) ds1 = ds2 at hr
    have conn1 : ∀ m, st.ds.conn m = true → ds1.conn m = true := fun m h => by rw [c1]; exact h
    refine ⟨hr.good (h1.keep_all (fun x => (e1 x).1) w1 (fun x => (e1 x).2) conn1), ?_⟩
    have hc1 : ∀ x, ds1.conn x = true → ¬ NoP x → Rx.der x ≠ Rx.eff e → C1 ds1 x := by
      intro x hx hP _
      rw [c1] at hx
      exact C1.mono (h2 x hx hP) (e1 x).1.2.2.1 (fun _ _ h => s1 _ _ h) (fun _ _ _ _ h => conn1 _ h)
    intro x hx hP
    exact hr.connP NoP hc1 x hx hP (by simp)
  exact ⟨hgc.1, hgc.2, hl.vers h3⟩

theorem init_known (vals : Nat → V) : Known g (init g vals) := by
  obtain ⟨h1, h2, _⟩ := init_ok g vals
  refine ⟨h1, h2, fun _ => (.src 0, default), vals, fun s n v e => ?_, fun j v hj => ?_, fun x d hd => ?_,
    fun x hx => ?_⟩
  · obtain ⟨i, rfl, ⟨rfl, rfl⟩ | e | e⟩ := e
    · exact ⟨Nat.zero_le _, by simp [init]⟩
    · simp [init] at e
    · simp [init] at e
  · simp [init] at hj
  · simp [init] at hd
  · simp [init] at hx

end

end SvelteReactivity.Pkg07Reactivity02
