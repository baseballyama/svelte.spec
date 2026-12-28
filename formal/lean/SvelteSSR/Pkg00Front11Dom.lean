/-
  Annex D.7 (SvelteSSR), work package 00-front-11: the DOM of a component on the client
  (conformance.runtime.client, sec-instantiatefragment, sec-processbatch).

  `trav_ok`: the traversal of a batch, which runs only the effects whose dependencies changed, makes the DOM
  that `view` gives for the current sources. `client_mount` and `client_flush` state it for `mount` and for a
  flush in any state that a component reaches, and `client_seen` for the document that a user effect sees.
-/
import SvelteSSR.Pkg00Front11Rep

namespace SvelteSSR.Pkg00Front11

open SvelteSSR SvelteRender

set_option autoImplicit false

/-! ## The tree after a traversal -/

/-- No condition. -/
def any (_ : ENode) : Prop := True

/-- A template effect after its turn in the traversal. -/
theorem seen_now {S S' : Store} (g : ENode → Prop) {e : CE} {ds : List Dep} {v : Val} (h : (before S g).e ds e v)
    
    (hv : e.eval S = e.eval S' ∧ core (e.reads S) = core (e.reads S')) :
    (sett S' g).e (if stale S ds then e.reads S else ds) e (if stale S ds then e.eval S else v) := by
  obtain ⟨S0, h0, h1, rfl⟩ := h
  rw [stale_core h1]
  by_cases hd : stale S (e.reads S0) = true
  · simp only [hd, ite_true]
    exact ⟨hv.2, hv.1⟩
  · simp only [hd, Bool.false_eq_true, ite_false]
    have hd : stale S (e.reads S0) = false := by simpa using hd
    exact ⟨h1.trans ((reads_clean h0 hd).trans hv.2), (eval_clean h0 hd).trans hv.1⟩

/-- The value and the reads of an expression are the same after changes elsewhere. -/
theorem eval_core {P : Src → Prop} {S S' : Store} (hs : Same P S S') {e : CE} (h : e.In P) :
    e.eval S = e.eval S' ∧ core (e.reads S) = core (e.reads S') :=
  ⟨(eval_same hs h).1, congrArg core (eval_same hs h).2.2⟩

/-! ## Visiting the items of an each block -/

/-- `visit` when every item is new, or visited by a function that works on its part of the content at `L`. -/
theorem visit_ok (L : Path) (I : Store → Nat → Node → Prop)
    (hI : ∀ k n S S', Same (Near (L ++ [k])) S S' → Ext S S' → I S k n → I S' k n) :
    ∀ (ks : List Nat) (xs : List (Option Node × Option Trav)), ks.Nodup → ∀ S : Store,
      All2 (fun k x => (∃ n, x.1 = some n ∧ I S k n) ∨ (x.1 = none ∧ ∃ f, x.2 = some f ∧ ∀ S', Ext S S' →
        Within (L ++ [k]) S' (f S').1 ∧ I (f S').1 k (f S').2.2)) ks xs →
      Parts L (· ∈ ks) S (visit xs S).1 ∧ All2 (I (visit xs S).1) ks (visit xs S).2.2
  | [], [], _, S, _ => ⟨.refl _ _ _, .nil⟩
  | k :: ks, x :: xs, hn, S, h => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    cases h with
    | cons h hs =>
      have key : ∃ n S1 ev, visit (x :: xs) S = ((visit xs S1).1, ev ++ (visit xs S1).2.1, n :: (visit xs S1).2.2) ∧
          Within (L ++ [k]) S S1 ∧ I S1 k n := by
        obtain ⟨o, f⟩ := x
        rcases h with ⟨n, rfl, hi⟩ | ⟨rfl, f, rfl, hf⟩
        · exact ⟨n, S, [], rfl, .refl _ _, hi⟩
        · exact ⟨_, _, _, rfl, (hf S (.refl S)).1, (hf S (.refl S)).2⟩
      obtain ⟨n, S1, ev, e, hw, hi⟩ := key
      have hs' := hs.imp (Q := fun k x => (∃ n, x.1 = some n ∧ I S1 k n) ∨ (x.1 = none ∧ ∃ f, x.2 = some f ∧
          ∀ S', Ext S1 S' → Within (L ++ [k]) S' (f S').1 ∧ I (f S').1 k (f S').2.2)) fun k' hk' x' _ hx => by
        rcases hx with ⟨n, hn, hi⟩ | ⟨hx, f, hf, hx'⟩
        · exact .inl ⟨n, hn, hI k' n S S1 (hw.parts.near (by rintro rfl; exact hk hk')) hw.1 hi⟩
        · exact .inr ⟨hx, f, hf, fun S' he => hx' S' (hw.1.trans he)⟩
      obtain ⟨g1, g2⟩ := visit_ok L I hI ks xs hn S1 hs'
      rw [e]
      refine ⟨(hw.parts.mono ?_).trans (g1.mono fun _ => List.mem_cons_of_mem _),
        .cons (hI k n _ _ (g1.near hk) g1.1 hi) g2⟩
      rintro _ rfl; exact List.mem_cons_self
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem visit_all : ∀ (ns : List Node) (S : Store),
    visit (ns.map fun n => (none, some (trav n))) S = travL ns S
  | [], _ => by simp [visit, travL]
  | n :: ns, S => by simp [visit, travL, visit_all ns]

/-- The function that visits the item with a given key. -/
theorem lookup_travI {R : Nat → Node → Prop} (hR : ∀ k n, R k n → n.key = k) {ks : List Nat} {ns : List Node}
    (h : All2 R ks ns) (k : Nat) :
    (k ∈ ks ∧ ∃ n ∈ ns, R k n ∧ List.lookup k (travI ns) = some (trav n)) ∨
      (k ∉ ks ∧ List.lookup k (travI ns) = none) := by
  induction h with
  | nil => exact .inr ⟨by simp, rfl⟩
  | @cons a b as bs hab _ ih =>
    simp only [travI, List.lookup, hR a b hab]
    by_cases e : k = a
    · subst e
      exact .inl ⟨List.mem_cons_self, b, List.mem_cons_self, hab, by simp⟩
    · have : (k == a) = false := by simpa using e
      simp only [this]
      rcases ih with ⟨h1, n, h2, h3⟩ | ⟨h1, h2⟩
      · exact .inl ⟨List.mem_cons_of_mem _ h1, n, List.mem_cons_of_mem _ h2, h3⟩
      · exact .inr ⟨by simp [e, h1], h2⟩

theorem all2_zip {β γ : Type} {R : Nat → β → Prop} (f : Nat → γ) {ks : List Nat} {bs : List β} (h : All2 R ks bs) :
    All2 (fun k (x : β × γ) => R k x.1 ∧ x.2 = f k) ks (bs.zip (ks.map f)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h, rfl⟩ ih

theorem all2_map {α β γ : Type} {R : α → γ → Prop} (f : β → γ) {as : List α} {bs : List β}
    (h : All2 (fun a b => R a (f b)) as bs) : All2 R as (bs.map f) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- The items that an each block creates in a run: none for a key that has one. -/
def newItem (keyed : Bool) (e : CE) (body : List Tm) (L : Path) (env : Env) (old : List (Nat × Trav)) (k : Nat)
    (S : Store) : Made (Option Node) :=
  if (List.lookup k old).isSome then (S, [], none)
  else let r := instItem keyed e body L env k S; (r.1, r.2.1, some r.2.2)

/-- `newItem` creates the content of an item as `mount` does. -/
theorem newItem_ok (keyed : Bool) (e : CE) (body : List Tm) (L : Path) (env : Env) (old : List (Nat × Trav))
    (he : EnvIn (Up L) env) (hc : e.In (Up L)) {ks : List Nat} (hn : ks.Nodup) (S : Store) :
    let r := forKeys (newItem keyed e body L env old) ks S
    Parts L (· ∈ ks) S r.1 ∧
      All2 (fun k o => ((List.lookup k old).isSome = true ∧ o = none) ∨ ((List.lookup k old).isSome = false ∧
        ∃ n, o = some n ∧ RepItem (now r.1 Fresh) body L env keyed e k n ∧
          ∀ I ∈ instsL r.1 body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]), InitOk r.1 I)) ks r.2.2 ∧
      (r.2.1 = ks.flatMap fun k => if (List.lookup k old).isSome then []
        else logOf r.1 (instsL r.1 body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]))) ∧
      Same (fun s => ∀ k ∈ ks, (List.lookup k old).isSome = false →
        ∀ I ∈ instsL r.1 body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]), s.1 ≠ I.L) S r.1 := by
  have hi : ∀ k, EnvIn (Up (L ++ [k])) (env ++ [itemOf L keyed e k]) := fun k => envIn_item he keyed hc k
  refine forKeys_ok L (newItem keyed e body L env old)
    (fun S' k o => ((List.lookup k old).isSome = true ∧ o = none) ∨ ((List.lookup k old).isSome = false ∧
        ∃ n, o = some n ∧ RepItem (now S' Fresh) body L env keyed e k n ∧
          ∀ I ∈ instsL S' body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]), InitOk S' I))
    (fun S' k => if (List.lookup k old).isSome then []
        else logOf S' (instsL S' body (L ++ [k]) 0 (env ++ [itemOf L keyed e k])))
    (fun S' k s => (List.lookup k old).isSome = false →
        ∀ I ∈ instsL S' body (L ++ [k]) 0 (env ++ [itemOf L keyed e k]), s.1 ≠ I.L)
    (fun k o S1 S2 hs => ⟨?_, ?_⟩) (fun k S1 S2 hs s h => by rwa [insts_sameL body _ 0 _ (hi k) hs])
    ks hn S (fun k _ S' _ => ?_)
  · rw [← insts_sameL body _ 0 _ (hi k) hs, (logOf_same hs (insts_atL S1 body _ 0 _ (hi k))).1]
  · rintro (h | ⟨h, n, rfl, ⟨m, kids, rfl, h'⟩, h''⟩)
    · exact .inl h
    · refine .inr ⟨h, _, rfl, ⟨m, kids, rfl, rep_movesL body _ 0 _ _ (hi k) (now_same hs fun _ => id) h'⟩, ?_⟩
      rw [← insts_sameL body _ 0 _ (hi k) hs]
      exact (logOf_same hs (insts_atL S1 body _ 0 _ (hi k))).2 h''
  · by_cases hk : (List.lookup k old).isSome = true
    · simp only [newItem, hk, ite_true]
      exact ⟨.refl _ _, .inl ⟨trivial, trivial⟩, trivial, .refl _ _⟩
    · have hk : (List.lookup k old).isSome = false := Bool.eq_false_iff.mpr hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := inst_okL body (L ++ [k]) 0 _ S' (hi k)
      simp only [newItem, hk, Bool.false_eq_true, ite_false]
      exact ⟨h1.within, .inr ⟨trivial, _, rfl, ⟨(true, []), _, rfl, h2⟩, h4⟩, h3, h5.mono fun s hs => hs trivial⟩

/-! ## The traversal -/

set_option linter.unusedSectionVars false

section trav
variable {g : ENode → Prop} (hg : ∀ x, Fresh x → g x)
include hg

omit hg in
/-- A `pre` effect after its turn in the traversal. -/
theorem travP_ok {S : Store} {x : Spec} {n : ENode} (h : RepP (before S g) x n) : RepP (sett S g) x (travP S n).2 := by
  obtain ⟨rfl, h2, h3, S0, h0, h4⟩ := h
  unfold travP
  split
  · simp only [runPre, runActs_quiet]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i hd
    rw [stale_core h4] at hd
    exact ⟨rfl, h2, h3, h4.trans (fn_clean h0 (by simpa using hd))⟩

omit hg in
theorem travPs_ok {S : Store} {xs : List Spec} {ns : List ENode} (h : All2 (RepP (before S g)) xs ns) :
    All2 (RepP (sett S g)) xs (travPs S ns).2 :=
  all2_map (fun x => (travP S x).2) (h.imp fun _ _ _ _ => travP_ok)

mutual
/-- **The traversal of a batch makes the DOM for the current sources** (sec-traverseeffecttree,
    conformance.runtime.client): the effects of the node ran with the sources `S` or with earlier ones; after
    the traversal every template effect shows the value for the sources that are left, whether it ran again or
    not, every block has the content that they select, and only sources of instances in the node changed. -/
theorem trav_ok : ∀ (t : Tm) (L : Path) (env : Env) (n : Node) (S : Store), EnvIn (Out L) env →
    Rep (before S g) t L env n → Within L S (trav n S).1 ∧ Rep (sett (trav n S).1 g) t L env (trav n S).2.2
  | .text e, L, env, n, S, he, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, w, h1, h2⟩ := h
    have := seen_now g h1 ⟨rfl, rfl⟩
    simp only [trav]
    split
    · rename_i hd; simp only [hd, ite_true] at this
      exact ⟨.refl _ _, rfl, _, this, rfl⟩
    · rename_i hd; simp only [hd, Bool.false_eq_true, ite_false] at this
      exact ⟨.refl _ _, rfl, _, this, h2⟩
  | .el tag as click kids, L, env, n, S, he, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, rfl, h3, h4⟩ := h
    have ih := trav_okL kids L 0 env _ S (he.mono fun _ => out_up) h4
    simp only [trav, Rep]
    refine ⟨ih.1.within, trivial, trivial, all2_map _ (h3.imp fun a _ x _ hx => ?_), ih.2⟩
    obtain ⟨h5, h6, h7⟩ := hx
    have hv := eval_core ih.1.up (h6 ▸ close_in (he.mono fun _ => out_up) a.2)
    have := seen_now g h7 hv
    unfold travA
    split <;> rename_i hd
    · simp only [hd, ite_true] at this; exact ⟨h5, h6, this⟩
    · simp only [hd, Bool.false_eq_true, ite_false] at this; exact ⟨h5, h6, this⟩
  | .ifb c a b, L, env, n, S, he, h => by
    cases n <;> simp only [Rep] at h
    rename_i o c' L' env' e a' b' deps on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    have hu : ∀ i, EnvIn (Up (L ++ [i])) env := fun i => he.mono fun _ hs => (up_out_snoc i hs.1).1
    have hc := close_in (he.mono fun _ => out_not) c
    simp only [trav]
    by_cases hs : (stale S deps && ((c.close env).eval S).truthy != on) = true
    · -- the other branch
      simp only [hs, ite_true]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
      simp only [hs.1, ite_true]
      cases on
      · have ht : ((c.close env).eval S).truthy = true := by simpa using hs.2
        obtain ⟨i1, i2, -⟩ := inst_okL a (L ++ [0]) 0 env S (hu 0)
        have i1 := i1.within.snoc
        have hv := eval_core i1.2 hc
        simp only [instBranch, Bool.not_false, ite_true, Rep, true_and]
        refine ⟨i1, ⟨_, ⟨hv.2, hv.1⟩, ht.symm⟩, ?_, by simp⟩
        exact fun _ => rep_movesL a _ 0 env _ (hu 0) (now_sett _ hg) i2
      · have ht : ((c.close env).eval S).truthy = false := by simpa using hs.2
        obtain ⟨i1, i2, -⟩ := inst_okL b (L ++ [1]) 0 env S (hu 1)
        have i1 := i1.within.snoc
        have hv := eval_core i1.2 hc
        simp only [instBranch, Bool.not_true, Bool.false_eq_true, ite_false, Rep, true_and]
        refine ⟨i1, ⟨_, ⟨hv.2, hv.1⟩, ht.symm⟩, by simp, ?_⟩
        exact fun _ => rep_movesL b _ 0 env _ (hu 1) (now_sett _ hg) i2
    · -- the same branch
      simp only [hs, Bool.false_eq_true, ite_false]
      have ih : Within L S (travL kids S).1 ∧
          (on = true → RepL (sett (travL kids S).1 g) a (L ++ [0]) 0 env (travL kids S).2.2) ∧
          (on = false → RepL (sett (travL kids S).1 g) b (L ++ [1]) 0 env (travL kids S).2.2) := by
        cases on
        · have := trav_okL b (L ++ [1]) 0 env kids S (hu 1) (h4 rfl)
          exact ⟨this.1.within.snoc, by simp, fun _ => this.2⟩
        · have := trav_okL a (L ++ [0]) 0 env kids S (hu 0) (h3 rfl)
          exact ⟨this.1.within.snoc, fun _ => this.2, by simp⟩
      have hv := eval_core ih.1.2 hc
      have := seen_now g h1 hv
      refine ⟨ih.1, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨_, this, ?_⟩, ih.2⟩
      by_cases hd : stale S deps = true
      · simp only [hd, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hs
        simp only [hd, ite_true, hs]
      · simp only [hd, Bool.false_eq_true, ite_false, h2]
  | .each keyed c body, L, env, n, S, he, h => by
    cases n <;> simp only [Rep] at h
    rename_i o c' L' env' keyed' e body' deps items
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    have he' : EnvIn (Up L) env := he.mono fun _ => out_up
    have hc' := close_in he' c
    have hi : ∀ k, EnvIn (Up (L ++ [k])) (env ++ [itemOf L keyed (c.close env) k]) := fun k => envIn_item he' keyed hc' k
    have hI : ∀ k n S S', Same (Near (L ++ [k])) S S' → Ext S S' →
        RepItem (sett S g) body L env keyed (c.close env) k n → RepItem (sett S' g) body L env keyed (c.close env) k n := by
      rintro k n S S' hs hx ⟨m, kids, rfl, h⟩
      exact ⟨m, kids, rfl, rep_movesL body _ 0 _ _ (hi k) (sett_same hs fun _ => id) h⟩
    -- the visit of an item that stays
    have hold : ∀ k n, RepItem (before S g) body L env keyed (c.close env) k n → ∀ S', Ext S S' →
        Within (L ++ [k]) S' (trav n S').1 ∧ RepItem (sett (trav n S').1 g) body L env keyed (c.close env) k (trav n S').2.2 := by
      rintro k _ ⟨m, kids, rfl, h⟩ S' hx
      have := trav_okL body (L ++ [k]) 0 _ kids S' (hi k) (rep_movesL body _ 0 _ _ (hi k) (before_ext hx g) h)
      simp only [trav]
      exact ⟨this.1.within, (false, m.2), _, rfl, this.2⟩
    simp only [trav]
    by_cases hd : stale S deps = true
    · simp only [hd, ite_true]
      have hn := keysOf_nodup keyed ((c.close env).eval S)
      obtain ⟨n1, n2, -, -⟩ := newItem_ok keyed (c.close env) body L env (travI items) he' hc' hn S
      have hv := visit_ok L (fun S k n => RepItem (sett S g) body L env keyed (c.close env) k n) hI _
        ((forKeys (newItem keyed (c.close env) body L env (travI items)) (keysOf keyed ((c.close env).eval S)) S).2.2.zip
          ((keysOf keyed ((c.close env).eval S)).map (List.lookup · (travI items)))) hn
        (forKeys (newItem keyed (c.close env) body L env (travI items)) (keysOf keyed ((c.close env).eval S)) S).1
        ((all2_zip (List.lookup · (travI items)) n2).imp fun k _ x _ hx => by
          obtain ⟨hx, hx2⟩ := hx
          rcases hx with ⟨hl, hx⟩ | ⟨_, n, hx, ⟨m, kids, rfl, hr⟩, _⟩
          · right
            refine ⟨hx, ?_⟩
            have := lookup_travI (R := fun k n => RepItem (before S g) body L env keyed (c.close env) k n)
              (by rintro k _ ⟨m, kids, rfl, _⟩; rfl) h2 k
            rcases this with ⟨_, n, _, hr, hf⟩ | ⟨_, hf⟩
            · exact ⟨trav n, hx2.trans hf, fun S' hS => hold k n hr S' (n1.1.trans hS)⟩
            · rw [hf] at hl; cases hl
          · left
            exact ⟨_, hx, m, kids, rfl, rep_movesL body _ 0 _ _ (hi k) (now_sett _ hg) hr⟩)
      have hp := n1.trans hv.1
      have hu := eval_core hp.up hc'
      refine ⟨hp.within, ⟨rfl, rfl, rfl, rfl, rfl⟩, _, ⟨hu.2, hu.1⟩, hv.2⟩
    · simp only [hd, Bool.false_eq_true, ite_false]
      have hv := visit_ok L (fun S k n => RepItem (sett S g) body L env keyed (c.close env) k n) hI _
        (items.map fun n => (none, some (trav n))) (keysOf_nodup keyed w) S
        (all2_map _ (h2.imp fun k _ n _ hr => .inr ⟨rfl, trav n, rfl, hold k n hr⟩))
      rw [visit_all] at hv
      have hu := eval_core hv.1.up hc'
      have := seen_now g h1 hu
      simp only [hd, Bool.false_eq_true, ite_false] at this
      exact ⟨hv.1.within, ⟨rfl, rfl, rfl, rfl, rfl⟩, w, this, hv.2⟩
  | .comp props script body, L, env, n, S, he, h => by
    cases n <;> simp only [Rep] at h
    rename_i o c pres tpl lates
    have hp := propEnv_in he props
    obtain ⟨h1, h2, h3⟩ := h
    have ih := trav_okL body L 0 _ tpl S (body_env hp script) h2
    simp only [trav, Rep]
    refine ⟨ih.1.within, (travPs_ok h1).imp fun x hx n _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, ?_⟩, ih.2, h3⟩
    have := (logs_same ih.1.up none (effs_in true (hp.mono fun _ => .inl) (fun _ => id) x hx)).2
    exact hn.2.2.2.trans (congrArg core this)

/-- `trav_ok` for a fragment. -/
theorem trav_okL : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node) (S : Store), EnvIn (Up L) env →
    RepL (before S g) ts L i env ns → Parts L (i ≤ ·) S (travL ns S).1 ∧ RepL (sett (travL ns S).1 g) ts L i env (travL ns S).2.2
  | [], L, i, env, ns, S, _, h => by
    simp only [RepL] at h; subst h; exact ⟨.refl _ _ _, by simp [travL, RepL]⟩
  | t :: ts, L, i, env, ns, S, he, h => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    have ho := envIn_snoc i he
    obtain ⟨a1, a2⟩ := trav_ok t (L ++ [i]) env x S ho h1
    obtain ⟨b1, b2⟩ := trav_okL ts L (i + 1) env xs (trav x S).1 he (rep_movesL ts L (i + 1) env xs he (before_ext a1.1 g) h2)
    simp only [travL, RepL]
    refine ⟨(a1.parts.mono ?_).trans (b1.mono fun _ h => Nat.le_of_succ_le h), _, _, rfl,
      rep_moves t _ env _ ho (sett_same (b1.near (by omega)) fun _ => id) a2, b2⟩
    rintro _ rfl; exact Nat.le_refl _
end

end trav

/-! ## What a tree shows -/

theorem strip_comments (cs : List Str) : stripList (cs.map fun c => (.comment c : DNode Unit)) = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [stripList, stripNode] using ih

mutual
/-- A tree whose template effects show the values for `S` shows `view S`. -/
theorem rep_view {K : Seen} {S : Store} (hK : ∀ ds e v, K.e ds e v → v = e.eval S) :
    ∀ (t : Tm) (L : Path) (env : Env) (n : Node), Rep K t L env n → stripList (domN n) = view S t L env
  | .text e, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, w, h1, rfl⟩ := h
    simp [domN, view, hK _ _ _ h1]
  | .el tag as click kids, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨rfl, rfl, h3, h4⟩ := h
    have ha : ∀ {as : List (String × Exp)} {ns : List ANode}, All2 (RepA K env) as ns →
        ns.map (fun a => (a.name, a.v)) = as.map fun a => (a.1, (a.2.close env).eval S) := by
      intro as ns h
      induction h with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.1, hK _ _ _ h.2.2, h.2.1]
    simp [domN, view, stripList, stripNode, ha h3, rep_viewL hK kids L 0 env _ h4]
  | .ifb c a b, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    rename_i on kids
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨w, h1, h2⟩, h3, h4⟩ := h
    rw [hK _ _ _ h1] at h2
    simp only [domN, view, stripList_append, strip_comments, List.nil_append, List.append_nil, ← h2]
    cases on
    · simpa using rep_viewL hK b _ 0 env _ (h4 rfl)
    · simpa using rep_viewL hK a _ 0 env _ (h3 rfl)
  | .each keyed c body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, w, h1, h2⟩ := h
    simp only [domN, view, stripList_append, strip_comments, List.nil_append, List.append_nil, ← hK _ _ _ h1]
    generalize keysOf keyed w = ks at h2
    induction h2 with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨m, kids, rfl, h⟩ := h
      simp only [domL, domN, stripList_append, strip_comments, List.append_nil, ih, List.flatMap_cons,
        rep_viewL hK body _ 0 _ _ h]
  | .comp props script body, L, env, n, h => by
    cases n <;> simp only [Rep] at h
    simp only [domN, view, stripList_append, strip_comments, List.nil_append, List.append_nil,
      rep_viewL hK body L 0 _ _ h.2.1]

theorem rep_viewL {K : Seen} {S : Store} (hK : ∀ ds e v, K.e ds e v → v = e.eval S) :
    ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node), RepL K ts L i env ns →
      stripList (domL ns) = viewL S ts L i env
  | [], _, _, _, ns, h => by simp only [RepL] at h; subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    simp only [RepL] at h
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    simp only [domL, viewL, stripList_append, rep_view hK t _ env x h1, rep_viewL hK ts L (i + 1) env xs h2]
end

/-! ## A tree in which nothing waits -/

theorem before_clean {S : Store} {g : ENode → Prop} {ds : List Dep} {e : CE} {v : Val} (h : (before S g).e ds e v)
    (hd : stale S ds = false) : (sett S g).e ds e v := by
  have := seen_now (S' := S) g h ⟨rfl, rfl⟩
  simpa only [hd, Bool.false_eq_true, ite_false] using this

mutual
theorem rep_clean {S : Store} {g : ENode → Prop} : ∀ (t : Tm) (L : Path) (env : Env) (n : Node),
    Rep (before S g) t L env n → waits S n = false → Rep (sett S g) t L env n
  | .text e, L, env, n, h, hw => by
    cases n <;> simp only [Rep] at h ⊢
    obtain ⟨rfl, w, h1, h2⟩ := h
    exact ⟨rfl, _, before_clean h1 hw, h2⟩
  | .el tag as click kids, L, env, n, h, hw => by
    cases n <;> simp only [Rep] at h ⊢
    simp only [waits, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at hw
    refine ⟨h.1, h.2.1, h.2.2.1.imp fun a _ x hx hr => ⟨hr.1, hr.2.1, before_clean hr.2.2 (hw.1 x hx)⟩, rep_cleanL kids L 0 env _ h.2.2.2 hw.2⟩
  | .ifb c a b, L, env, n, h, hw => by
    cases n <;> simp only [Rep] at h ⊢
    simp only [waits, Bool.or_eq_false_iff] at hw
    obtain ⟨h1, ⟨w, h0, h2⟩, h3, h4⟩ := h
    exact ⟨h1, ⟨_, before_clean h0 hw.1, h2⟩, fun ho => rep_cleanL a _ 0 env _ (h3 ho) hw.2,
      fun ho => rep_cleanL b _ 0 env _ (h4 ho) hw.2⟩
  | .each keyed c body, L, env, n, h, hw => by
    cases n <;> simp only [Rep] at h ⊢
    simp only [waits, Bool.or_eq_false_iff] at hw
    obtain ⟨h1, w, h0, h2⟩ := h
    refine ⟨h1, _, before_clean h0 hw.1, ?_⟩
    replace hw := hw.2
    clear h0
    generalize keysOf keyed _ = ks at h2
    induction h2 with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨m, kids, rfl, h⟩ := h
      simp only [waitsL, waits, Bool.or_eq_false_iff] at hw
      exact .cons ⟨m, kids, rfl, rep_cleanL body _ 0 _ _ h hw.1⟩ (ih hw.2)
  | .comp props script body, L, env, n, h, hw => by
    cases n <;> simp only [Rep] at h ⊢
    simp only [waits, Bool.or_eq_false_iff] at hw
    refine ⟨h.1.imp fun x _ y hy hr => ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩, rep_cleanL body L 0 _ _ h.2.1 hw.1.2, h.2.2⟩
    obtain ⟨S0, h0, h4⟩ := hr.2.2.2
    have := List.any_eq_false.mp hw.1.1 y hy
    simp only [ENode.waits, Bool.or_eq_true, not_or, Bool.not_eq_true] at this
    rw [stale_core h4] at this
    exact h4.trans (fn_clean h0 this.2)

theorem rep_cleanL {S : Store} {g : ENode → Prop} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node),
    RepL (before S g) ts L i env ns → waitsL S ns = false → RepL (sett S g) ts L i env ns
  | [], _, _, _, _, h, _ => h
  | t :: ts, L, i, env, ns, h, hw => by
    simp only [RepL] at h ⊢
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    simp only [waitsL, Bool.or_eq_false_iff] at hw
    exact ⟨x, xs, rfl, rep_clean t _ env x h1 hw.1, rep_cleanL ts L (i + 1) env xs h2 hw.2⟩
end

/-! ## The user effects leave the DOM as it is -/

theorem userE_ext (S1 : Store) (d : List (DNode Unit)) (x : ENode) (S : Store) : Ext S (userE S1 d x S).1 := by
  unfold userE
  split
  · split
    · exact .refl S
    · exact runActs_ext _ _ _ _
  · exact .refl S

theorem userE_spec (S1 : Store) (d : List (DNode Unit)) (x : ENode) (S : Store) : (userE S1 d x S).2.2.spec = x.spec := by
  unfold userE
  split
  · split <;> rfl
  · rfl

theorem userEs_ext (S1 : Store) (d : List (DNode Unit)) : ∀ (xs : List ENode) (S : Store), Ext S (userEs S1 d xs S).1
  | [], S => .refl S
  | x :: xs, S => (userE_ext S1 d x S).trans (userEs_ext S1 d xs _)

theorem userEs_rep {K : Seen} (hK : ∀ x, K.g x) (S1 : Store) (d : List (DNode Unit)) {xs : List Spec} {ns : List ENode}
    (h : All2 (RepE K) xs ns) : ∀ S : Store, All2 (RepE K) xs (userEs S1 d ns S).2.2 := by
  induction h with
  | nil => exact fun _ => .nil
  | cons h _ ih => exact fun S => .cons ⟨(userE_spec S1 d _ S).trans h.1, hK _⟩ (ih _)

mutual
theorem user_ext (S1 : Store) (d : List (DNode Unit)) : ∀ (n : Node) (S : Store), Ext S (user S1 d n S).1
  | .text .., S => .refl S
  | .el _ _ _ kids, S => user_extL S1 d kids S
  | .ifb _ _ _ _ _ _ _ _ _ kids, S => user_extL S1 d kids S
  | .each _ _ _ _ _ _ _ _ items, S => (user_extI S1 d true items S).trans (user_extI S1 d false items _)
  | .item _ _ _ kids, S => user_extL S1 d kids S
  | .inst _ _ _ tpl lates, S => (user_extL S1 d tpl S).trans (userEs_ext S1 d lates _)

theorem user_extL (S1 : Store) (d : List (DNode Unit)) : ∀ (ns : List Node) (S : Store), Ext S (userL S1 d ns S).1
  | [], S => .refl S
  | n :: ns, S => (user_ext S1 d n S).trans (user_extL S1 d ns _)

theorem user_extI (S1 : Store) (d : List (DNode Unit)) (b : Bool) : ∀ (ns : List Node) (S : Store),
    Ext S (userI S1 d b ns S).1
  | [], S => .refl S
  | n :: ns, S => by
    simp only [userI]
    split
    · exact (user_ext S1 d n S).trans (user_extI S1 d b ns _)
    · exact user_extI S1 d b ns S
end

theorem all2_merge {R : Nat → Node → Prop} : ∀ {ks : List Nat} {as bs : List Node}, All2 R ks as → All2 R ks bs →
    All2 R ks (mergeI as bs)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons g gs => .cons (by dsimp only; split <;> assumption) (all2_merge hs gs)

mutual
theorem user_rep {K : Seen} (hK : ∀ x, K.g x) (S1 : Store) (d : List (DNode Unit)) : ∀ (t : Tm) (L : Path) (env : Env)
    (n : Node) (S : Store), Rep K t L env n → Rep K t L env (user S1 d n S).2.2
  | .text e, L, env, n, S, h => by cases n <;> simp only [Rep, user] at h ⊢; exact h
  | .el tag as click kids, L, env, n, S, h => by
    cases n <;> simp only [Rep, user] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, user_repL hK S1 d kids L 0 env _ S h.2.2.2⟩
  | .ifb c a b, L, env, n, S, h => by
    cases n <;> simp only [Rep, user] at h ⊢
    exact ⟨h.1, h.2.1, fun ho => user_repL hK S1 d a _ 0 env _ S (h.2.2.1 ho),
      fun ho => user_repL hK S1 d b _ 0 env _ S (h.2.2.2 ho)⟩
  | .each keyed c body, L, env, n, S, h => by
    cases n <;> simp only [Rep, user] at h ⊢
    obtain ⟨h1, w, h2, h3⟩ := h
    refine ⟨h1, w, h2, ?_⟩
    clear h1 h2
    rename_i items
    generalize keysOf keyed w = ks at h3
    have hi : ∀ (b : Bool) (S : Store), All2 (fun k n => ∃ (m : Bool × List Str) (kids : List Node),
        n = .item m.1 m.2 k kids ∧ RepL K body (L ++ [k]) 0 (env ++ [itemOf L keyed (c.close env) k]) kids) ks
        (userI S1 d b items S).2.2 := by
      intro b
      induction h3 with
      | nil => exact fun _ => .nil
      | cons h _ ih =>
        intro S
        obtain ⟨m, kids, rfl, h⟩ := h
        simp only [userI]
        split
        · exact .cons ⟨m, _, rfl, user_repL hK S1 d body _ 0 _ _ S h⟩ (ih _)
        · exact .cons ⟨m, _, rfl, h⟩ (ih _)
    exact all2_merge (hi _ _) (hi _ _)
  | .comp props script body, L, env, n, S, h => by
    cases n <;> simp only [Rep, user] at h ⊢
    exact ⟨h.1, user_repL hK S1 d body L 0 _ _ S h.2.1, userEs_rep hK S1 d h.2.2 _⟩

theorem user_repL {K : Seen} (hK : ∀ x, K.g x) (S1 : Store) (d : List (DNode Unit)) : ∀ (ts : List Tm) (L : Path)
    (i : Nat) (env : Env) (ns : List Node) (S : Store), RepL K ts L i env ns → RepL K ts L i env (userL S1 d ns S).2.2
  | [], _, _, _, _, S, h => by simp only [RepL] at h ⊢; subst h; rfl
  | t :: ts, L, i, env, ns, S, h => by
    simp only [RepL] at h ⊢
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, user_rep hK S1 d t _ env x S h1, user_repL hK S1 d ts L (i + 1) env xs _ h2⟩
end

/-! ## A tree without new items -/

mutual
theorem calm_dom : ∀ n : Node, domN (calm n) = domN n
  | .text .. => rfl
  | .el _ _ _ kids => by simp only [calm, domN, calm_domL kids]
  | .ifb _ _ _ _ _ _ _ _ _ kids => by simp only [calm, domN, calm_domL kids]
  | .each _ _ _ _ _ _ _ _ items => by simp only [calm, domN, calm_domL items]
  | .item _ _ _ kids => by simp only [calm, domN, calm_domL kids]
  | .inst _ _ _ tpl _ => by simp only [calm, domN, calm_domL tpl]

theorem calm_domL : ∀ ns : List Node, domL (calmL ns) = domL ns
  | [] => rfl
  | n :: ns => by simp only [calmL, domL, calm_dom n, calm_domL ns]
end

mutual
theorem calm_rep {K : Seen} : ∀ (t : Tm) (L : Path) (env : Env) (n : Node), Rep K t L env n → Rep K t L env (calm n)
  | .text e, L, env, n, h => by cases n <;> simp only [Rep, calm] at h ⊢; exact h
  | .el tag as click kids, L, env, n, h => by
    cases n <;> simp only [Rep, calm] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, calm_repL kids L 0 env _ h.2.2.2⟩
  | .ifb c a b, L, env, n, h => by
    cases n <;> simp only [Rep, calm] at h ⊢
    exact ⟨h.1, h.2.1, fun ho => calm_repL a _ 0 env _ (h.2.2.1 ho), fun ho => calm_repL b _ 0 env _ (h.2.2.2 ho)⟩
  | .each keyed c body, L, env, n, h => by
    cases n <;> simp only [Rep, calm] at h ⊢
    obtain ⟨h0, w, h1, h2⟩ := h
    refine ⟨h0, w, h1, ?_⟩
    clear h1
    generalize keysOf keyed w = ks at h2 ⊢
    induction h2 with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨m, kids, rfl, h⟩ := h
      exact .cons ⟨(false, m.2), _, rfl, calm_repL body _ 0 _ _ h⟩ ih
  | .comp props script body, L, env, n, h => by
    cases n <;> simp only [Rep, calm] at h ⊢
    exact ⟨h.1, calm_repL body L 0 _ _ h.2.1, h.2.2⟩

theorem calm_repL {K : Seen} : ∀ (ts : List Tm) (L : Path) (i : Nat) (env : Env) (ns : List Node),
    RepL K ts L i env ns → RepL K ts L i env (calmL ns)
  | [], _, _, _, _, h => by simp only [RepL] at h ⊢; subst h; rfl
  | t :: ts, L, i, env, ns, h => by
    simp only [RepL] at h ⊢
    obtain ⟨x, xs, rfl, h1, h2⟩ := h
    exact ⟨_, _, rfl, calm_rep t _ env x h1, calm_repL ts L (i + 1) env xs h2⟩
end

theorem calm_if_rep {K : Seen} (re : Bool) {t : Tm} {L : Path} {env : Env} {n : Node} (h : Rep K t L env n) :
    Rep K t L env (if re then calm n else n) := by
  split
  · exact calm_rep _ _ _ _ h
  · exact h

/-! ## Flushes and reachable states -/

/-- The scope of the root is empty. -/
theorem root_env : EnvIn (Out []) [] := fun _ h => by cases h

/-- The tree of a component whose effects saw the sources `S` or earlier ones. -/
abbrev Mounted (p : App) (S : Store) (n : Node) : Prop := Rep (before S any) p.tm [] [] n

/-- A batch: the traversal shows the current sources, and the user effects see that document. -/
theorem batch_ok {p : App} {S : Store} {n : Node} (h : Mounted p S n) :
    Mounted p (batch S n).1 (batch S n).2.2 ∧ Ext S (trav n S).1 ∧ Ext (trav n S).1 (batch S n).1 ∧
      stripList (domN (trav n S).2.2) = view (trav n S).1 p.tm [] [] := by
  obtain ⟨h1, h2⟩ := trav_ok (g := any) (fun _ _ => trivial) p.tm [] [] n S root_env h
  have he := user_ext (trav n S).1 (stripList (domN (trav n S).2.2)) (if again S n then calm (trav n S).2.2 else (trav n S).2.2)
    (trav n S).1
  refine ⟨?_, h1.1, he, rep_view (K := sett _ any) (fun _ _ _ h => h.2) _ _ _ _ h2⟩
  exact rep_moves _ _ _ _ root_env (sett_before he fun _ => id) (user_rep (fun _ => trivial) _ _ _ _ _ _ _ (calm_if_rep _ h2))

theorem flush_ok {p : App} : ∀ (k : Nat) {S : Store} {n : Node}, Mounted p S n →
    Mounted p (flushN k S n).1.1 (flushN k S n).1.2.2 ∧ Ext S (flushN k S n).1.1 ∧
      ((flushN k S n).2 = true → waits (flushN k S n).1.1 (flushN k S n).1.2.2 = false)
  | 0, S, n, h => ⟨h, .refl S, by simp [flushN]⟩
  | k + 1, S, n, h => by
    simp only [flushN]
    split
    · obtain ⟨h1, h2, h3, -⟩ := batch_ok h
      obtain ⟨g1, g2, g3⟩ := flush_ok k h1
      exact ⟨g1, (h2.trans h3).trans g2, g3⟩
    · rename_i hw; exact ⟨h, .refl S, fun _ => by simpa using hw⟩

/-- The states that a component reaches after `mount` by any events, writes, flushes and `unmount`. -/
inductive Reach (p : App) : St → Prop
  | mount : Reach p (mountApp p).1
  | op {st : St} (o : Op) : Reach p st → Reach p (o.run st).1

theorem mounted_start (p : App) : Mounted p (mountApp p).1.S (inst p.tm [] [] .empty).2.2 :=
  rep_moves _ _ _ _ root_env (now_before (.refl _) fun _ _ => trivial) (inst_ok p.tm [] [] .empty root_env).rep

theorem mounted_ext {p : App} {S S' : Store} {n : Node} (h : Mounted p S n) (he : Ext S S') : Mounted p S' n :=
  rep_moves _ _ _ _ root_env (before_ext he any) h

theorem reach_ok {p : App} {st : St} (h : Reach p st) : (∀ n, st.tree = some n → Mounted p st.S n) ∧
    st.before = [] ∧ st.after = [] := by
  induction h with
  | mount => exact ⟨fun n hn => by cases hn; exact mounted_start p, rfl, rfl⟩
  | @op st o _ ih =>
    obtain ⟨ih, i1, i2⟩ := ih
    unfold Op.run
    split
    · split <;> exact ⟨fun n hn => by simp_all, i1, i2⟩
    · rename_i n hn
      cases o with
      | click i => exact ⟨fun m hm => mounted_ext (ih m hm) (runActs_ext _ _ _ _), i1, i2⟩
      | event e => exact ⟨fun m hm => mounted_ext (ih m hm) (runActs_ext _ _ _ _), i1, i2⟩
      | write s v => exact ⟨fun m hm => mounted_ext (ih m hm) (ext_set _ _ _), i1, i2⟩
      | flush k => exact ⟨fun m hm => by cases hm; exact (flush_ok k (ih n hn)).1, i1, i2⟩
      | unmount => exact ⟨fun m hm => (by cases hm), i1, i2⟩

/-! ## The theorems about the DOM -/

/-- **The DOM after `mount`** (conformance.runtime.client, sec-mount): the target contains the DOM of the
    component for the first values of its sources, before any flush. -/
theorem client_mount (p : App) : stripList (mountApp p).1.dom = view (mountApp p).1.S p.tm [] [] := by
  have h := rep_view (K := now _ Fresh) (S := (mountApp p).1.S) (fun _ _ _ h => h.2) _ _ _ _ (inst_ok p.tm [] [] .empty root_env).rep
  simpa [St.dom, mountApp] using h

/-- **The DOM after a flush** (conformance.runtime.client, batch.flushsync.applies): in every state that the
    component reaches, after a flush that ends the target contains the DOM of the component for the current values
    of its sources, although only the effects whose dependencies changed ran. After `unmount` it is empty. -/
theorem client_flush {p : App} {st : St} (h : Reach p st) (k : Nat) (n : Node) (hn : st.tree = some n)
    (he : (flushN k st.S n).2 = true) :
    stripList ((Op.flush k).run st).1.dom = view ((Op.flush k).run st).1.S p.tm [] [] := by
  obtain ⟨h1, h2, h3⟩ := reach_ok h
  obtain ⟨g1, -, g3⟩ := flush_ok k (h1 n hn)
  have := rep_view (K := sett _ any) (S := (flushN k st.S n).1.1) (fun _ _ _ h => h.2) _ _ _ _ (rep_clean _ _ _ _ g1 (g3 he))
  simpa [St.dom, Op.run, hn, h2, h3] using this

/-- **`unmount` empties the target** (sec-unmount). -/
theorem client_unmount {p : App} {st : St} (h : Reach p st) : (Op.unmount.run st).1.dom = [] := by
  obtain ⟨-, h2, h3⟩ := reach_ok h
  unfold Op.run
  split <;> simp_all [St.dom]

/-- A write or an event changes no DOM before the flush (batch.coalesce). -/
theorem client_waits (st : St) (o : Op) (h : (∃ e, o.fires = some e) ∨ ∃ s v, o = .write s v) :
    (o.run st).1.dom = st.dom := by
  rcases h with ⟨e, h⟩ | ⟨s, v, rfl⟩
  · cases o <;> simp only [Op.fires, reduceCtorEq] at h <;> unfold Op.run <;> split <;> rfl
  · unfold Op.run; split <;> rfl

theorem runActs_noRun (t : Option Tag) (w : Bool) : ∀ (fn : List CAct) (S : Store) (t' : Tag) (l : Nat) (d : List (DNode Unit)),
    .run t' l d ∉ (runActs t w fn S).2.1
  | [], _, _, _, _ => by simp [runActs]
  | .log _ _ :: as, S, t', l, d => by simpa [runActs] using runActs_noRun t w as S t' l d
  | .set s e :: as, S, t', l, d => runActs_noRun t w as _ t' l d
  | .skip :: as, S, t', l, d => runActs_noRun t w as S t' l d

theorem userE_dom {S1 S : Store} {d d' : List (DNode Unit)} {x : ENode} {t : Tag} {l : Nat}
    (h : .run t l d' ∈ (userE S1 d x S).2.1) : d' = d := by
  unfold userE at h
  split at h
  · split at h
    · cases h
    · simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · unfold ENode.stop at h; split at h <;> simp at h
      · cases h; rfl
      · exact absurd h (runActs_noRun _ _ _ _ _ _ _)
  · cases h

theorem userEs_dom {S1 : Store} {d d' : List (DNode Unit)} {t : Tag} {l : Nat} : ∀ {xs : List ENode} {S : Store},
    .run t l d' ∈ (userEs S1 d xs S).2.1 → d' = d
  | [], _, h => by cases h
  | x :: xs, S, h => by
    simp only [userEs, List.mem_append] at h
    rcases h with h | h
    · exact userE_dom h
    · exact userEs_dom h

mutual
theorem user_dom {S1 : Store} {d d' : List (DNode Unit)} {t : Tag} {l : Nat} : ∀ {n : Node} {S : Store},
    .run t l d' ∈ (user S1 d n S).2.1 → d' = d
  | .text .., _, h => by cases h
  | .el _ _ _ kids, S, h => user_domL (ns := kids) h
  | .ifb _ _ _ _ _ _ _ _ _ kids, S, h => user_domL (ns := kids) h
  | .each _ _ _ _ _ _ _ _ items, S, h => by
    simp only [user, List.mem_append] at h
    rcases h with h | h
    · exact user_domI (ns := items) h
    · exact user_domI (ns := items) h
  | .item _ _ _ kids, S, h => user_domL (ns := kids) h
  | .inst _ _ _ tpl lates, S, h => by
    simp only [user, List.mem_append] at h
    rcases h with h | h
    · exact user_domL (ns := tpl) h
    · exact userEs_dom h

theorem user_domL {S1 : Store} {d d' : List (DNode Unit)} {t : Tag} {l : Nat} : ∀ {ns : List Node} {S : Store},
    .run t l d' ∈ (userL S1 d ns S).2.1 → d' = d
  | [], _, h => by cases h
  | n :: ns, S, h => by
    simp only [userL, List.mem_append] at h
    rcases h with h | h
    · exact user_dom (n := n) h
    · exact user_domL (ns := ns) h

theorem user_domI {S1 : Store} {d d' : List (DNode Unit)} {t : Tag} {l : Nat} {b : Bool} : ∀ {ns : List Node}
    {S : Store}, .run t l d' ∈ (userI S1 d b ns S).2.1 → d' = d
  | [], _, h => by cases h
  | n :: ns, S, h => by
    simp only [userI, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact user_dom (n := n) h
      · cases h
    · exact user_domI (ns := ns) h
end

end SvelteSSR.Pkg00Front11
