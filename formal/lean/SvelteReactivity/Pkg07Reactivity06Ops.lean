/-
  Annex D.1, package 07-reactivity-06: what the operations on deriveds keep.

  `Tidy`: the [[Reactions]] lists hold exactly the recorded dependencies, each once, and every derived
  has recorded the first reads of its last evaluation in their order. `Cut`: a derived whose current
  value is equal, by its equality function, to the value it has keeps its value and its version
  (reactivity.version.derived-keeps-version). `Op` puts them together, and holds for Get, for the check
  of the dependencies of a reaction and for steps 4.a and 4.b of CommitDependencies.

  Clause references: sec-get, sec-adddependency, sec-isdirty, sec-updatederived, sec-executederived,
  sec-commitdependencies, sec-setderivedvalue, sec-removereaction, sec-reconnect, sec-destroyeffect.
-/
import SvelteReactivity.Pkg07Reactivity06Upd

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- **The [[Reactions]] lists are exactly the recorded dependencies.** For the effects, `E e s` says
  that `e` exists and recorded `s`. -/
structure Tidy (g : Graph V) (E : Nat → Sig → Prop) (ds : DSt V) : Prop where
  /-- An element of a list is a connected derived, or an effect, that recorded the signal. -/
  ex : Ex E None2 ds
  /-- No list has an element twice (step 4.a of sec-commitdependencies). -/
  uniq : Uniq ds
  /-- A derived has recorded each signal that its last evaluation read, once, in the order of the
    first reads (sec-adddependency). -/
  order : ∀ x, ds.deps x = [] ∨ sigs (ds.deps x) = firsts ((g.fn x).reads (oracle (ds.deps x)))
  /-- Finitely many deriveds are connected (so MarkReactions, which follows the lists, ends). -/
  bound : ∃ B, ∀ k, ds.conn k = true → k < B

/-- A change of fields that `Tidy` does not mention. -/
theorem Tidy.same {g : Graph V} {E : Nat → Sig → Prop} {ds ds' : DSt V} (h : Tidy g E ds) (hr : ds'.rx = ds.rx)
    (hc : ds'.conn = ds.conn) (hd : ds'.deps = ds.deps) : Tidy g E ds' := by
  refine ⟨fun s r hm => ?_, fun s => by rw [hr]; exact h.uniq s, by rw [hd]; exact h.order, by rw [hc]; exact h.bound⟩
  rw [hr] at hm
  rcases h.ex s r hm with e | e
  · left
    cases r with
    | eff _ => exact e
    | der k => exact ⟨by rw [hc]; exact e.1, by rw [hd]; exact e.2⟩
  · exact e.elim

section
variable (g : Graph V) (σ : Src V)

theorem LinkStep.tidy {E : Nat → Sig → Prop} {a b : DSt V} (h : LinkStep σ a b) (ht : Tidy g E a) : Tidy g E b := by
  obtain ⟨_, _, hd, _⟩ := h.links
  cases h with
  | conn j =>
    obtain ⟨B, hB⟩ := ht.bound
    refine ⟨setConn_ex ht.ex j, ht.uniq, ht.order, max B (j + 1), fun k hk => ?_⟩
    have hk' : fset a.conn j true k = true := hk
    rw [fset_apply] at hk'; split at hk'
    · omega
    · have := hB k hk'; omega
  | recon j =>
    obtain ⟨B, hB⟩ := ht.bound
    refine ⟨(recon_ex E None2 j a ht.ex).1, recon_uniq j a ht.uniq, by rw [hd]; exact ht.order, max B (j + 1), fun k hk => ?_⟩
    rcases recon_conn j a k hk with h | h
    · have := hB k h; omega
    · omega
  | clean k _ => exact ht.same rfl rfl rfl

/-- Steps 4.a and 4.b of CommitDependencies connect nothing (sec-commitdependencies). -/
theorem links_conn (l old : List Sig) (r : Rx) (rm : Variant) (st : Stk) (d : DSt V) (m : Nat)
    (h : (old.foldl (fun a s => if s ∈ l then a else removeR rm st s r a)
      (l.foldl (fun a s => if s ∈ old then a else addRx a s r) d)).conn m = true) : d.conn m = true := by
  revert h
  refine foldl_induct (I := fun a : DSt V => a.conn m = true → d.conn m = true) _ _ ?_ (fun a s _ ha => ?_)
  · refine foldl_induct (I := fun a : DSt V => a.conn m = true → d.conn m = true) _ _ id (fun a s _ ha => ?_)
    split
    · exact ha
    · rw [addRx_conn]; exact ha
  · split
    · exact ha
    · exact fun h => ha (removeR_conn _ _ _ _ _ m h)

theorem sigs_nodup {E : Nat → Sig → Prop} {ds : DSt V} (h : Tidy g E ds) (x : Nat) : (sigs (ds.deps x)).Nodup := by
  rcases h.order x with e | e
  · rw [e]; exact List.nodup_nil
  · rw [e]; exact nodup_firsts _

/-- CommitDependencies for a derived (sec-commitdependencies). -/
theorem commitDer_tidy {E : Nat → Sig → Prop} (stk : Stk) (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V)
    (hc : CommitAt g σ k acc v ds) (ht : Tidy g E ds) : Tidy g E (commitDer g stk k acc v ds) := by
  unfold commitDer
  dsimp only
  have topo1 : Topo ({ ds with deps := fset ds.deps k acc } : DSt V) := by
    intro x d hd j hj
    dsimp only at hd
    by_cases hx : x = k
    · subst hx; rw [fset_same] at hd; exact hc.below d hd j hj
    · rw [fset_ne _ _ hx] at hd; exact hc.good.below x d hd j hj
  have ord1 : ∀ x, fset ds.deps k acc x = [] ∨
      sigs (fset ds.deps k acc x) = firsts ((g.fn x).reads (oracle (fset ds.deps k acc x))) := by
    intro x
    by_cases hx : x = k
    · subst hx; rw [fset_same]; exact Or.inr hc.order
    · rw [fset_ne _ _ hx]; exact ht.order x
  -- the edges that are left from the old dependencies
  have ex1 : Ex E (fun s' r' => None2 s' r' ∨ (r' = .der k ∧ s' ∈ sigs (ds.deps k) ∧ s' ∉ sigs acc))
      ({ ds with deps := fset ds.deps k acc } : DSt V) ∧
      (ds.conn k ≠ true → Ex E None2 ({ ds with deps := fset ds.deps k acc } : DSt V)) := by
    refine ⟨fun s r hr => ?_, fun hck s r hr => ?_⟩
    · rcases ht.ex s r hr with e | e
      · cases r with
        | eff _ => exact Or.inl e
        | der m =>
          by_cases hm : m = k
          · subst hm
            by_cases hs : s ∈ sigs acc
            · exact Or.inl ⟨e.1, by show s ∈ sigs (fset ds.deps m acc m); rw [fset_same]; exact hs⟩
            · exact Or.inr (Or.inr ⟨rfl, e.2, hs⟩)
          · exact Or.inl ⟨e.1, by show s ∈ sigs (fset ds.deps k acc m); rw [fset_ne _ _ hm]; exact e.2⟩
      · exact e.elim
    · rcases ht.ex s r hr with e | e
      · cases r with
        | eff _ => exact Or.inl e
        | der m =>
          by_cases hm : m = k
          · subst hm; exact absurd e.1 hck
          · exact Or.inl ⟨e.1, by show s ∈ sigs (fset ds.deps k acc m); rw [fset_ne _ _ hm]; exact e.2⟩
      · exact e.elim
  have key : Tidy g E (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }) := by
    split
    · rename_i hck
      have hbd := links_conn (sigs acc) (sigs (ds.deps k)) (.der k) g.variant (sigs acc :: stk)
        ({ ds with deps := fset ds.deps k acc } : DSt V)
      obtain ⟨a1, a2, a3⟩ := adds_ex (E := E) (.der k) (sigs (ds.deps k)) (sigs acc)
        ({ ds with deps := fset ds.deps k acc } : DSt V) ht.uniq (fun s hs => by
        exact ⟨hck, by show s ∈ sigs (fset ds.deps k acc k); rw [fset_same]; exact hs⟩) ex1.1
      generalize (sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc } = ds2 at a1 a2 a3 hbd
      obtain ⟨b1, b2⟩ := removes_ex g.variant (sigs acc :: stk) (.der k) (sigs acc) (sigs (ds.deps k)) ds2
        (by unfold Topo; rw [a3]; exact topo1) a2 a1
      refine ⟨b1, b2, ?_, ht.bound.imp fun B hB m hm => hB m (hbd m hm)⟩
      have hl := Pkg07Reactivity02.Links.foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
        (sigs (ds.deps k)) (fun a s _ => by
          split
          · exact Pkg07Reactivity02.Links.refl a
          · exact Pkg07Reactivity02.removeR_links _ _ _ _ _) ds2
      rw [hl.2.2.1, a3]
      exact ord1
    · rename_i hck
      exact ⟨ex1.2 hck, ht.uniq, ord1, ht.bound⟩
  generalize (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }) = ds2 at key ⊢
  split <;> exact key.same rfl rfl rfl

/-- What a commit does to the values and versions (sec-setderivedvalue): the other deriveds keep
  theirs, and `k` keeps its own if the result is equal to it. -/
theorem commitDer_value (stk : Stk) (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V) :
    (∀ x, x ≠ k → (commitDer g stk k acc v ds).val x = ds.val x ∧ (commitDer g stk k acc v ds).ver x = ds.ver x) ∧
    (derSame g k v (ds.val k) = true →
      (commitDer g stk k acc v ds).val k = ds.val k ∧ (commitDer g stk k acc v ds).ver k = ds.ver k) ∧
    (derSame g k v (ds.val k) = false →
      (commitDer g stk k acc v ds).val k = some v ∧ (commitDer g stk k acc v ds).ver k = ds.wv + 1) ∧
    (commitDer g stk k acc v ds).runs = fset ds.runs k (ds.runs k + 1) ∧
    (commitDer g stk k acc v ds).deps = fset ds.deps k acc := by
  unfold commitDer
  dsimp only
  have hl : (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }).val = ds.val ∧
      (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }).ver = ds.ver ∧
      (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }).wv = ds.wv ∧
      (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }).runs = ds.runs ∧
      (if ({ ds with deps := fset ds.deps k acc } : DSt V).conn k = true then
        (sigs (ds.deps k)).foldl (fun a s => if s ∈ sigs acc then a else removeR g.variant (sigs acc :: stk) s (.der k) a)
          ((sigs acc).foldl (fun a s => if s ∈ sigs (ds.deps k) then a else addRx a s (.der k))
            { ds with deps := fset ds.deps k acc })
        else { ds with deps := fset ds.deps k acc }).deps = fset ds.deps k acc := by
    split
    · refine foldl_induct (I := fun d : DSt V => d.val = ds.val ∧ d.ver = ds.ver ∧ d.wv = ds.wv ∧
        d.runs = ds.runs ∧ d.deps = fset ds.deps k acc) _ _ ?_ (fun a s _ ha => ?_)
      · refine foldl_induct (I := fun d : DSt V => d.val = ds.val ∧ d.ver = ds.ver ∧ d.wv = ds.wv ∧
          d.runs = ds.runs ∧ d.deps = fset ds.deps k acc) _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun a s _ ha => ?_)
        split
        · exact ha
        · unfold addRx; split
          · exact ha
          · exact ha
      · split
        · exact ha
        · have h1 := Pkg07Reactivity02.removeR_links g.variant (sigs acc :: stk) s (.der k) a
          refine ⟨h1.1.trans ha.1, h1.2.1.trans ha.2.1, h1.2.2.2.1.trans ha.2.2.1, ?_, h1.2.2.1.trans ha.2.2.2.2⟩
          rw [removeR_runs]; exact ha.2.2.2.1
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl
  rw [h1, h2, h3, h4]
  refine ⟨fun x hx => ?_, fun hs => ?_, fun hs => ?_, ?_, ?_⟩
  · split
    · exact ⟨by rw [h1], by rw [h2]⟩
    · exact ⟨by simp [fset_ne _ _ hx], by simp [fset_ne _ _ hx]⟩
  · rw [ite_eq_left hs]; exact ⟨by rw [h1], by rw [h2]⟩
  · rw [ite_eq_right (by simp [hs])]; simp
  · split <;> simp [h4]
  · split <;> simp [h5]

/-- What an operation on the deriveds keeps, for the current values of the sources. -/
structure Op (ds ds' : DSt V) : Prop where
  /-- The [[Reactions]] lists stay the recorded dependencies. -/
  tidy : ∀ E, Tidy g E ds → Tidy g E ds'
  /-- **The equality cutoff.** A derived whose value for the current sources is equal, by its equality
    function, to the value it has keeps its value and its version, evaluated or not
    (step 2 of sec-setderivedvalue). -/
  cut : ∀ k v, ds.val k = some v → g.derEquals k (trueDer g σ k) v = true →
    ds'.val k = ds.val k ∧ ds'.ver k = ds.ver k
  /-- Every version is kept or new (sec-newversion). -/
  ver : ∀ x, ds'.ver x = ds.ver x ∨ ds.wv < ds'.ver x
  wv : ds.wv ≤ ds'.wv
  /-- A derived that is not evaluated keeps its dependencies, its value and its version. -/
  runs : ∀ x, ds.runs x ≤ ds'.runs x ∧ (ds'.runs x = ds.runs x → Keep ds ds' x)

variable {g σ}

theorem Op.refl (ds : DSt V) : Op g σ ds ds :=
  ⟨fun _ h => h, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ => Or.inl rfl, Nat.le_refl _,
    fun _ => ⟨Nat.le_refl _, fun _ => Keep.refl _ _⟩⟩

theorem Op.trans {a b c : DSt V} (h1 : Op g σ a b) (h2 : Op g σ b c) : Op g σ a c := by
  refine ⟨fun E h => h2.tidy E (h1.tidy E h), fun k v hv he => ?_, fun x => ?_, Nat.le_trans h1.wv h2.wv,
    fun x => ⟨Nat.le_trans (h1.runs x).1 (h2.runs x).1, fun h => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := h1.cut k v hv he
    obtain ⟨b1, b2⟩ := h2.cut k v (a1.trans hv) he
    exact ⟨b1.trans a1, b2.trans a2⟩
  · rcases h2.ver x with h | h
    · rcases h1.ver x with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (by rw [h]; exact h')
    · exact Or.inr (Nat.lt_of_le_of_lt h1.wv h)
  · have l1 := (h1.runs x).1
    have l2 := (h2.runs x).1
    exact ((h1.runs x).2 (by omega)).trans ((h2.runs x).2 (by omega))

/-- The version of any signal is kept or new. -/
theorem Op.cur {a b : DSt V} (h : Op g σ a b) (s : Sig) : curVer σ b s = curVer σ a s ∨ a.wv < curVer σ b s := by
  cases s with
  | src i => exact Or.inl rfl
  | der j => exact h.ver j

theorem LinkStep.op {a b : DSt V} (h : LinkStep σ a b) : Op g σ a b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.links
  exact ⟨fun E => h.tidy g σ, fun k _ _ _ => ⟨by rw [h1], by rw [h2]⟩, fun x => Or.inl (by rw [h2]),
    by rw [h4]; exact Nat.le_refl _, fun x => ⟨by rw [h5]; exact Nat.le_refl _,
      fun _ => ⟨by rw [h1], by rw [h2], by rw [h3], by rw [h5]⟩⟩⟩

theorem commitDer_op (stk : Stk) (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V) (h : CommitAt g σ k acc v ds) :
    Op g σ ds (commitDer g stk k acc v ds) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := commitDer_value g stk k acc v ds
  refine ⟨fun E => commitDer_tidy g σ stk k acc v ds h, fun x w hw he => ?_, fun x => ?_,
    Pkg05DerivedEffects06.commitDer_wv g stk k acc v ds, fun x => ?_⟩
  · by_cases hx : x = k
    · subst hx
      refine h2 ?_
      rw [hw, h.value]; exact he
    · exact h1 x hx
  · by_cases hx : x = k
    · subst hx
      cases hs : derSame g x v (ds.val x)
      · right; rw [(h3 hs).2]; exact Nat.lt_succ_self _
      · exact Or.inl (h2 hs).2
    · exact Or.inl (h1 x hx).2
  · by_cases hx : x = k
    · subst hx
      rw [h4, fset_same]
      exact ⟨Nat.le_succ _, fun h => by omega⟩
    · rw [h4, fset_ne _ _ hx]
      exact ⟨Nat.le_refl _, fun _ => ⟨(h1 x hx).1, (h1 x hx).2, by rw [h5, fset_ne _ _ hx], by rw [h4, fset_ne _ _ hx]⟩⟩

variable (g σ)
variable (hgr : g.Acyclic) (hrm : g.Std)
include hgr hrm

/-- UpdateDerived (sec-updatederived). -/
theorem upd_op (stk : Stk) (k : Nat) (ds : DSt V) (P : Nat → Prop) (hg : Good g σ ds) (hp : ConnP P ds)
    (hP : ∀ p, P p → k ≤ p) : Op g σ ds (upd g σ stk k ds) :=
  upd_rel g σ hgr hrm (Op g σ) Op.refl (fun _ _ _ => Op.trans) (fun _ _ h => h.op)
    (fun stk k acc v ds h => commitDer_op stk k acc v ds h) stk k ds P hg hp hP

/-- Get for a read of an effect (sec-get). -/
theorem getEff_op (stk : Stk) (s : Sig) (ds : DSt V) (hg : Good g σ ds) (hp : ConnP NoP ds) :
    Op g σ ds (getEff g σ stk s ds).1 := by
  cases s with
  | src i => exact Op.refl ds
  | der j =>
    simp only [getEff, connGet_eq]
    split
    · have h1 : Op g σ ds (setConn ds j) := (LinkStep.conn ds j).op
      have h2 := upd_op g σ hgr hrm stk j (setConn ds j) (fun x => NoP x ∨ x = j) (setConn_good hg j)
        (setConn_connP hp j) (fun p h => h.elim (fun h => h.elim) (fun e => Nat.le_of_eq e.symm))
      split
      · exact (h1.trans h2).trans (LinkStep.recon _ j).op
      · exact h1.trans h2
    · exact upd_op g σ hgr hrm stk j ds NoP hg hp (fun _ h => h.elim)

/-- Get inside `untrack` (sec-get). -/
theorem getU_op (stk : Stk) (s : Sig) (ds : DSt V) (hg : Good g σ ds) (hp : ConnP NoP ds) :
    Op g σ ds (getU g σ stk s ds).1 := by
  cases s with
  | src i => exact Op.refl ds
  | der j => exact upd_op g σ hgr hrm stk j ds NoP hg hp (fun _ h => h.elim)

/-- Get from outside any reaction (sec-get). -/
theorem get_op (s : Sig) (ds : DSt V) (hg : Good g σ ds) (hp : ConnP NoP ds) : Op g σ ds (get g σ s ds).1 := by
  cases s with
  | src i => exact Op.refl ds
  | der j => exact upd_op g σ hgr hrm [] j ds NoP hg hp (fun _ h => h.elim)

/-- The check of the dependencies of an effect (step 4.b of sec-isdirty). -/
theorem checkDepsTop_op : ∀ (l : List (Dep V)) (ds : DSt V), Good g σ ds → ConnP NoP ds →
    Op g σ ds (checkDepsTop g σ l ds).2
  | [], ds, _, _ => Op.refl ds
  | d :: rest, ds, hg, hp => by
    unfold checkDepsTop
    split
    · split
      · exact checkDepsTop_op rest ds hg hp
      · exact Op.refl ds
    · rename_i j _
      have h1 := upd_op g σ hgr hrm [] j ds NoP hg hp (fun _ h => h.elim)
      obtain ⟨g1, _, _, _, _, _, p1, _⟩ := upd_ok hgr hrm [] j ds NoP hg hp (fun _ h => h.elim)
      dsimp only
      split
      · exact h1.trans (checkDepsTop_op rest _ g1 p1)
      · exact h1

end

/-- Step 4 of CommitDependencies for effect `e` (sec-commitdependencies), and step 3 of DestroyEffect
  (sec-destroyeffect), after which `E'` says which signals the effects have recorded: `e` leaves the
  lists of the signals that it no longer depends on, and only those. -/
theorem linkEff_tidy (g : Graph V) {E E' : Nat → Sig → Prop} (e : Nat) (old new : List Sig) (ds : DSt V)
    (hb : Topo ds) (h : Tidy g E ds) (hold : ∀ s, E e s → s ∈ old) (hnew : ∀ s, s ∈ new → E' e s)
    (ho : ∀ x, x ≠ e → ∀ s, E x s → E' x s) : Tidy g E' (linkEff g e old new ds) := by
  unfold linkEff
  dsimp only
  have ex1 : Ex E' (fun s' r' => None2 s' r' ∨ (r' = .eff e ∧ s' ∈ old ∧ s' ∉ new)) ds := by
    intro s r hr
    rcases h.ex s r hr with c | c
    · cases r with
      | der m => exact Or.inl c
      | eff x =>
        by_cases hx : x = e
        · subst hx
          by_cases hs : s ∈ new
          · exact Or.inl (hnew s hs)
          · exact Or.inr (Or.inr ⟨rfl, hold s c, hs⟩)
        · exact Or.inl (ho x hx s c)
    · exact c.elim
  have hbd : ∃ B, ∀ k, (old.foldl (fun a s => if s ∈ new then a else removeR g.variant [new] s (.eff e) a)
      (new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds)).conn k = true → k < B :=
    h.bound.imp fun B hB k hk => hB k (links_conn new old (.eff e) g.variant [new] ds k hk)
  obtain ⟨a1, a2, a3⟩ := adds_ex (E := E') (.eff e) old new ds h.uniq (fun s hs => hnew s hs) ex1
  generalize new.foldl (fun a s => if s ∈ old then a else addRx a s (.eff e)) ds = ds2 at a1 a2 a3 hbd
  obtain ⟨b1, b2⟩ := removes_ex g.variant [new] (.eff e) new old ds2 (by unfold Topo; rw [a3]; exact hb) a2 a1
  refine ⟨b1, b2, ?_, hbd⟩
  have hl := Pkg07Reactivity02.Links.foldl (fun a s => if s ∈ new then a else removeR g.variant [new] s (.eff e) a)
    old (fun a s _ => by
      split
      · exact Pkg07Reactivity02.Links.refl a
      · exact Pkg07Reactivity02.removeR_links _ _ _ _ _) ds2
  rw [hl.2.2.1, a3]
  exact h.order

end SvelteReactivity.Pkg07Reactivity06
