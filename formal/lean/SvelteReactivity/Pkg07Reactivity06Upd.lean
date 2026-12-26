/-
  Annex D.1, package 07-reactivity-06: an induction principle for UpdateDerived.

  `upd_rel`: a relation between states of the deriveds that is kept by the elementary changes that
  UpdateDerived makes (a derived is connected, Reconnect, IsDirty makes a derived clean, and the
  evaluation of a derived commits its dependencies and its value) is kept by UpdateDerived, by Get and
  by the check of the dependencies of a reaction. What is known when a derived is committed is in
  `CommitAt`: the evaluation read `acc`, the first reads of its signals in the order of the reads.

  Clause references: sec-get, sec-adddependency, sec-isdirty, sec-updatederived, sec-executederived,
  sec-commitdependencies, sec-setderivedvalue, sec-reconnect.
-/
import SvelteReactivity.Pkg07Reactivity06Edges

namespace SvelteReactivity.Pkg07Reactivity06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### The first occurrences of a list of reads -/

/-- `s` is recorded unless it is already (sec-adddependency). -/
def addNew (l : List Sig) (s : Sig) : List Sig := if s ∈ l then l else l ++ [s]

/-- The signals of `l` in the order of their first occurrences, each once: what a run that reads `l`
  outside `untrack` records (reactivity.get.dynamic, reactivity.get.dedupe). -/
def firsts (l : List Sig) : List Sig := l.foldl addNew []

theorem mem_addNew {l : List Sig} {s x : Sig} : x ∈ addNew l s ↔ x ∈ l ∨ x = s := by
  unfold addNew; split
  · rename_i h
    exact ⟨Or.inl, fun h' => h'.elim id (fun e => e ▸ h)⟩
  · simp

theorem mem_foldl_addNew (r : List Sig) : ∀ (l : List Sig) (x : Sig), x ∈ r.foldl addNew l ↔ x ∈ l ∨ x ∈ r := by
  induction r with
  | nil => simp
  | cons s r ih =>
    intro l x
    rw [List.foldl_cons, ih, mem_addNew, List.mem_cons, or_assoc]

/-- The recorded signals are exactly the signals read. -/
theorem mem_firsts {l : List Sig} {x : Sig} : x ∈ firsts l ↔ x ∈ l := by
  unfold firsts; rw [mem_foldl_addNew]; simp

theorem nodup_addNew {l : List Sig} (h : l.Nodup) (s : Sig) : (addNew l s).Nodup := by
  unfold addNew; split
  · exact h
  · rename_i hn
    refine List.nodup_append.mpr ⟨h, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb e
    rw [List.mem_singleton] at hb
    subst hb; subst e; exact hn ha

theorem nodup_foldl_addNew (r : List Sig) : ∀ (l : List Sig), l.Nodup → (r.foldl addNew l).Nodup := by
  induction r with
  | nil => exact fun _ h => h
  | cons s r ih => exact fun l h => ih _ (nodup_addNew h s)

/-- Each signal is recorded once. -/
theorem nodup_firsts (l : List Sig) : (firsts l).Nodup := nodup_foldl_addNew l [] List.nodup_nil

theorem prefix_foldl_addNew (r : List Sig) : ∀ (l : List Sig), ∃ m, r.foldl addNew l = l ++ m := by
  induction r with
  | nil => exact fun l => ⟨[], by simp⟩
  | cons s r ih =>
    intro l
    obtain ⟨m, hm⟩ := ih (addNew l s)
    rw [List.foldl_cons, hm]
    unfold addNew; split
    · exact ⟨m, rfl⟩
    · exact ⟨s :: m, by simp⟩

/-- The order is that of the first reads: if the reads are `a ++ s :: b` with `s` not in `a`, then
  everything that `a` read, and nothing else, comes before `s`. -/
theorem firsts_split {a b : List Sig} {s : Sig} (h : s ∉ a) :
    ∃ m, firsts (a ++ s :: b) = firsts a ++ s :: m := by
  unfold firsts
  rw [List.foldl_append, List.foldl_cons]
  have h' : s ∉ a.foldl addNew [] := fun hm => h (mem_firsts.mp hm)
  obtain ⟨m, hm⟩ := prefix_foldl_addNew b (addNew (a.foldl addNew []) s)
  have e : addNew (a.foldl addNew []) s = a.foldl addNew [] ++ [s] := by
    conv => lhs; unfold addNew
    exact ite_eq_right h'
  rw [hm, e]
  exact ⟨m, by simp⟩

theorem lookup_isSome_iff {acc : List (Dep V)} {s : Sig} : (lookup acc s).isSome ↔ s ∈ sigs acc := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨d, hd, hds, _⟩ := lookup_mem hw
    exact List.mem_map.mpr ⟨d, hd, hds⟩
  · intro h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact lookup_isSome_of_mem hd

theorem sigs_record (acc : List (Dep V)) (s : Sig) (ver : Nat) (x : V) :
    sigs (SvelteReactivity.record acc s ver x) = addNew (sigs acc) s := by
  unfold SvelteReactivity.record addNew
  by_cases h : s ∈ sigs acc
  · rw [ite_eq_left (lookup_isSome_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (lookup_isSome_iff.mp h')), ite_eq_right h]
    simp [sigs]

section
variable {g : Graph V} {σ : Src V}

/-- The signals that an evaluation records are the first occurrences of those that it reads. -/
theorem runProg_firsts {k : Nat} {rec : Rec V k} (hrec : RecOK g σ k rec) (stk : Stk)
    (P : Nat → Prop) (hP : ∀ p, P p → k ≤ p) :
    ∀ (p : Prog V) (acc : List (Dep V)) (ds : DSt V), p.Below k → Good g σ ds → ConnP P ds →
    AccOK σ k ds acc → AccConn k ds acc →
    let r := runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) p acc ds
    sigs r.2.2 = (p.reads (oracle r.2.2)).foldl addNew (sigs acc)
  | .pure v, acc, ds, _, _, _, _, _ => by simp [runProg, Prog.reads]
  | .read s kp, acc, ds, hb, hg, hc, hacc, haccC => by
    -- the value that the read returned is the recorded one
    have full := runProg_ok hrec stk P hP (.read s kp) acc ds hb hg hc hacc haccC
    obtain ⟨hbs, hbk⟩ := hb
    obtain ⟨g1, f1, cf1, p1, v1, o1, n1⟩ :=
      getBelow_ok hrec ((sigs acc ++ [s]) :: stk) P hP s hbs ds hg hc
    simp only [runProg] at full ⊢
    generalize hr : getBelow σ k rec ((sigs acc ++ [s]) :: stk) s ds = r at g1 f1 cf1 p1 v1 o1 n1 full ⊢
    obtain ⟨ds1, x⟩ := r
    simp only at g1 f1 cf1 p1 v1 o1 n1 full ⊢
    have hacc1 : AccOK σ k ds1 acc := hacc.frame f1
    have hck : ds1.conn k = ds.conn k := cf1.connAbove k (Nat.le_refl k)
    have haccC1 : AccConn k ds1 acc := by
      intro hk d hd j hj
      rw [hck] at hk
      have hcj := haccC hk d hd j hj
      refine cf1.prot j hcj (Or.inl (inRuns_head _ _ _ ?_))
      rw [← hj]; exact List.mem_append_left _ (mem_sigs hd)
    have hrecd : AccOK σ k ds1 (SvelteReactivity.record acc s (curVer σ ds1 s) x) := by
      unfold SvelteReactivity.record
      split
      · exact hacc1
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | hd
        · exact hacc1 d hd
        · subst hd
          refine ⟨rfl, v1.symm, fun j hj => ⟨hbs j hj, o1 j hj⟩, ?_⟩
          cases s with
          | src i => exact g1.srcVer i
          | der j => exact g1.derVer j
    have hrecdC : AccConn k ds1 (SvelteReactivity.record acc s (curVer σ ds1 s) x) := by
      unfold SvelteReactivity.record
      split
      · exact haccC1
      · intro hk d hd j hj
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | hd
        · exact haccC1 hk d hd j hj
        · subst hd; rw [hck] at hk; exact n1 j hj hk
    have hlook : lookup (SvelteReactivity.record acc s (curVer σ ds1 s) x) s = some x := by
      unfold SvelteReactivity.record
      split
      · rename_i hsome
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
        have := (hacc1 d hd).2.1
        rw [hw, ← hdv, ← this, hds, v1]
      · rename_i hnone
        rw [lookup_append_of_none _ (by simpa using hnone)]
        simp [lookup]
    have ih := runProg_firsts hrec stk P hP (kp x) _ ds1 (hbk x) g1 p1 hrecd hrecdC
    obtain ⟨_, _, _, _, _, _, ⟨more, hmore⟩, _⟩ :=
      runProg_ok hrec stk P hP (kp x) _ ds1 (hbk x) g1 p1 hrecd hrecdC
    dsimp only at ih hmore
    generalize runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) (kp x)
      (SvelteReactivity.record acc s (curVer σ ds1 s) x) ds1 = rp at ih hmore
    have ho : oracle rp.2.2 s = x := by
      have : lookup rp.2.2 s = some x := by
        rw [hmore, lookup_append_of_isSome _ (by simp [hlook]), hlook]
      simp [oracle, this]
    rw [ih, sigs_record]
    simp only [Prog.reads, ho, List.foldl_cons]

/-! ### The principle -/

/-- The changes that UpdateDerived makes besides the evaluations: step 3.c of sec-get, Reconnect
  (sec-reconnect) and step 5 of IsDirty (sec-isdirty). -/
inductive LinkStep (σ : Src V) : DSt V → DSt V → Prop
  | conn (ds : DSt V) (j : Nat) : LinkStep σ ds (setConn ds j)
  | recon (ds : DSt V) (j : Nat) : LinkStep σ ds (recon j ds)
  | clean (ds : DSt V) (k : Nat) : OK σ ds k →
      LinkStep σ ds { ds with status := if ds.conn k then fset ds.status k .clean else ds.status }

/-- What holds when the evaluation of derived `k` that read `acc` and returned `v` is committed
  (sec-executederived): `k` had to be evaluated, the reads are current, `v` is the value of `k` for the
  current sources, and `acc` lists the first reads of its signals in the order of the reads. -/
structure CommitAt (g : Graph V) (σ : Src V) (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V) : Prop where
  good : Good g σ ds
  stale : Stale σ ds k
  accOK : AccOK σ k ds acc
  value : v = trueDer g σ k
  order : sigs acc = firsts ((g.fn k).reads (oracle acc))
  below : ∀ d ∈ acc, ∀ j, d.sig = .der j → j < k

theorem LinkStep.links {σ : Src V} {a b : DSt V} (h : LinkStep σ a b) :
    b.val = a.val ∧ b.ver = a.ver ∧ b.deps = a.deps ∧ b.wv = a.wv ∧ b.runs = a.runs := by
  cases h with
  | conn j => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | recon j =>
    obtain ⟨h1, h2, h3, h4, _⟩ := Pkg07Reactivity02.recon_links j a
    refine ⟨h1, h2, h3, h4, ?_⟩
    have : ∀ (j : Nat) (a : DSt V), (SvelteReactivity.recon j a).runs = a.runs := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro a
        rw [SvelteReactivity.recon]
        refine foldl_induct (I := fun x : DSt V => x.runs = a.runs) _ _ rfl (fun x d _ hx => ?_)
        have ha : ∀ s r, (addRx x s r).runs = a.runs := fun s r => by unfold addRx; split <;> exact hx
        dsimp only
        split
        · exact ha _ _
        · split
          · rename_i j' _ hj
            split
            · exact ha _ _
            · exact (ih j' hj _).trans (ha _ _)
          · exact ha _ _
    exact this j a
  | clean k _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable (g σ)

/-- **Induction over UpdateDerived**: `R` holds between the states before and after if it is reflexive
  and transitive and holds for each elementary change. -/
theorem upd_rel (hgr : g.Acyclic) (hrm : g.Std) (R : DSt V → DSt V → Prop) (hr : ∀ a, R a a)
    (ht : ∀ a b c, R a b → R b c → R a c) (hl : ∀ a b, LinkStep σ a b → R a b)
    (hc : ∀ stk k acc v ds, CommitAt g σ k acc v ds → R ds (commitDer g stk k acc v ds))
    (stk : Stk) (k : Nat) (ds : DSt V) (P : Nat → Prop) (hg : Good g σ ds) (hp : ConnP P ds)
    (hP : ∀ p, P p → k ≤ p) : R ds (upd g σ stk k ds) := by
  rw [upd_eq]
  -- the handles for smaller deriveds
  have hrec : RecOK g σ k (fun stk' j _ ds' => upd g σ stk' j ds') :=
    fun stk' j _ ds' P' hg' hc' hP' => upd_ok hgr hrm stk' j ds' P' hg' hc' hP'
  have hrel : ∀ stk' j, j < k → ∀ ds' (P' : Nat → Prop), Good g σ ds' → ConnP P' ds' → (∀ p, P' p → j ≤ p) →
      R ds' (upd g σ stk' j ds') :=
    fun stk' j hj ds' P' hg' hc' hP' => upd_rel hgr hrm R hr ht hl hc stk' j ds' P' hg' hc' hP'
  generalize hh : (fun stk' j (_ : j < k) ds' => upd g σ stk' j ds') = rec at hrec
  have hrel : ∀ stk' j (h : j < k) ds' (P' : Nat → Prop), Good g σ ds' → ConnP P' ds' → (∀ p, P' p → j ≤ p) →
      R ds' (rec stk' j h ds') := by subst hh; exact hrel
  clear hh
  -- the check
  have hcheck : ∀ (l : List (Dep V)) ds, (∀ d ∈ l, ∀ j, d.sig = .der j → j < k) → Good g σ ds → ConnP P ds →
      R ds (checkDeps σ k rec stk l ds).2 := by
    intro l
    induction l with
    | nil => intro ds _ _ _; exact hr ds
    | cons d rest ih =>
      intro ds hb hg hp
      have hb' : ∀ d ∈ rest, ∀ j, d.sig = .der j → j < k := fun d' hd' => hb d' (List.mem_cons_of_mem _ hd')
      unfold checkDeps
      split
      · split
        · exact ih ds hb' hg hp
        · exact hr ds
      · rename_i j hs
        have hj := hb d (List.mem_cons_self ..) j hs
        rw [dite_eq_left hj]
        have hP' : ∀ p, P p → j ≤ p := fun p h => by have := hP p h; omega
        have r1 := hrel stk j hj ds P hg hp hP'
        obtain ⟨g1, _, _, _, _, _, p1, _⟩ := hrec stk j hj ds P hg hp hP'
        dsimp only
        split
        · exact ht _ _ _ r1 (ih _ hb' g1 p1)
        · exact r1
  have hdirty : R ds (isDirtyDer σ k rec stk ds).2 := by
    have key := (isDirtyDer_ok hrec stk P hP ds hg hp).2.2.2.2.2.1
    unfold isDirtyDer at key ⊢
    split
    · exact hr ds
    · exact hr ds
    · rename_i hs
      rw [hs] at key
      dsimp only at key
      split
      · exact hr ds
      · rename_i hn
        rw [ite_eq_right hn] at key
        have r1 := hcheck (ds.deps k) ds (hg.below k) hg hp
        dsimp only
        split
        · exact r1
        · rename_i hb
          rw [ite_eq_right hb] at key
          refine ht _ _ _ r1 (hl _ _ (LinkStep.clean _ k ?_))
          exact OK.keep (ds' := (checkDeps σ k rec stk (ds.deps k) ds).2) (ds := { (checkDeps σ k rec stk (ds.deps k) ds).2 with
            status := if (checkDeps σ k rec stk (ds.deps k) ds).2.conn k then
              fset (checkDeps σ k rec stk (ds.deps k) ds).2.status k .clean
              else (checkDeps σ k rec stk (ds.deps k) ds).2.status }) (fun y _ => ⟨rfl, rfl, rfl, rfl⟩) (key rfl)
  -- the reads of an evaluation
  have hget : ∀ stk' s ds, (∀ j, s = .der j → j < k) → Good g σ ds → ConnP P ds →
      R ds (getBelow σ k rec stk' s ds).1 := by
    intro stk' s ds hs hg hp
    cases s with
    | src i => exact hr ds
    | der j =>
      have hj := hs j rfl
      simp only [getBelow, hj, dite_true, connGet_eq]
      have hPj : ∀ p, P p → j ≤ p := fun p h => by have := hP p h; omega
      split
      · have p1 := setConn_connP hp j
        have r1 := hl _ _ (LinkStep.conn (σ := σ) ds j)
        have r2 := hrel stk' j hj (setConn ds j) (fun x => P x ∨ x = j) (setConn_good hg j) p1
          (fun p h => h.elim (hPj p) (fun e => Nat.le_of_eq e.symm))
        split
        · exact ht _ _ _ (ht _ _ _ r1 r2) (hl _ _ (LinkStep.recon _ j))
        · exact ht _ _ _ r1 r2
      · exact hrel stk' j hj ds P hg hp hPj
  have hprog : ∀ (p : Prog V) (acc : List (Dep V)) ds, p.Below k → Good g σ ds → ConnP P ds →
      R ds (runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) p acc ds).1 := by
    intro p
    induction p with
    | pure v => intro acc ds _ _ _; exact hr ds
    | read s kp ih =>
      intro acc ds hb hg hp
      obtain ⟨hbs, hbk⟩ := hb
      have r1 := hget ((sigs acc ++ [s]) :: stk) s ds hbs hg hp
      obtain ⟨g1, _, _, p1, _⟩ := getBelow_ok hrec ((sigs acc ++ [s]) :: stk) P hP s hbs ds hg hp
      simp only [runProg]
      exact ht _ _ _ r1 (ih _ _ _ (hbk _) g1 p1)
  unfold updStep
  obtain ⟨g1, _, _, _, p1, _, st1, _⟩ := isDirtyDer_ok hrec stk P hP ds hg hp
  dsimp only
  split
  · rename_i hb
    have hs := st1 hb
    refine ht _ _ _ hdirty ?_
    generalize (isDirtyDer σ k rec stk ds).2 = ds1 at g1 p1 hs
    unfold executeDer
    dsimp only
    refine ht _ _ _ (hprog (g.fn k) [] ds1 (hgr k) g1 p1) (hc _ _ _ _ _ ?_)
    have ha0 : AccOK σ k ds1 [] := fun d hd => by simp at hd
    have hc0 : AccConn k ds1 [] := fun _ d hd => by simp at hd
    obtain ⟨g2, f2, _, _, a2, _, _, e2, r2, x2⟩ := runProg_ok hrec stk P hP (g.fn k) [] ds1 (hgr k) g1 p1 ha0 hc0
    have o2 := runProg_firsts hrec stk P hP (g.fn k) [] ds1 (hgr k) g1 p1 ha0 hc0
    dsimp only at o2
    refine ⟨g2, Stale.frame g1 f2 (Nat.le_refl k) hs, a2, ?_, o2, fun d hd j hj => ((a2 d hd).2.2.1 j hj).1⟩
    rw [← e2, trueDer_eq g hgr]
    refine (Prog.eval_congr _ _ _ (fun s hs' => ?_)).1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (r2 s hs')
    obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hw
    have hcur := a2 d hd
    simp only [oracle, hw, Option.getD_some]
    rw [← hdv, ← hcur.2.1, hds]
    cases s with
    | src i => rfl
    | der j =>
      have := Good.ok_val hgr g2 j (hcur.2.2.1 j hds).2
      simp [curVal, this, trueVal]
  · exact hdirty
termination_by k

end

end SvelteReactivity.Pkg07Reactivity06
