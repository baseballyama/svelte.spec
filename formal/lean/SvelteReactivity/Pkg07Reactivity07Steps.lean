/-
  Annex D.1, package 07-reactivity-07: every operation of the machine (`Pkg07Reactivity07Machine.lean`) keeps
  the invariant of the tree and changes only what `Fr` allows (`Pkg07Reactivity07Tree.lean`): `exec_go`,
  `rerun_go`, `isDirty_go`.

  Clause references: sec-createeffect, sec-runeffect, sec-updatereaction, sec-destroyeffect,
  sec-markreactions, sec-scheduleeffect, sec-updatebranchslot.
-/
import SvelteReactivity.Pkg07Reactivity07Tree

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### Signals -/

theorem get_ds (hg : g.Acyclic) (sg : Sig) {d : DS V X Unit} (h : Inv g d) :
    Inv g (XM.get g sg d).1 ∧ d.wv ≤ (XM.get g sg d).1.wv ∧ (XM.get g sg d).1.sver = d.sver ∧
      (XM.get g sg d).1.sval = d.sval := by
  cases sg with
  | src i => exact ⟨h, Nat.le_refl _, rfl, rfl⟩
  | der j =>
    have := (upd_ok g hg j d h).mono
    exact ⟨this.inv, this.wv, this.frame.sver, this.frame.sval⟩

theorem setS_ds (i : Nat) (v : V) {d : DS V X Unit} (h : Inv g d) :
    Inv g (setS g i v d) ∧ d.wv ≤ (setS g i v d).wv ∧ ∀ j, d.sver j ≤ (setS g i v d).sver j := by
  refine ⟨setS_inv g h i v, ?_, ?_⟩ <;> unfold setS <;> split
  · exact Nat.le_refl _
  · exact Nat.le_succ _
  · exact fun _ => Nat.le_refl _
  · intro j
    show d.sver j ≤ fset d.sver i (d.wv + 1) j
    rw [fset_apply]
    split
    · exact Nat.le_trans (h.sverLe j) (Nat.le_succ _)
    · exact Nat.le_refl _

theorem checkDeps_ds (hg : g.Acyclic) : ∀ (l : List (Dep (Except X V))) {d : DS V X Unit}, Inv g d →
    Inv g (checkDeps g l d).2 ∧ d.wv ≤ (checkDeps g l d).2.wv ∧ (checkDeps g l d).2.sver = d.sver ∧
      (checkDeps g l d).2.sval = d.sval
  | [], _, h => ⟨h, Nat.le_refl _, rfl, rfl⟩
  | p :: l, d, h => by
    have h1 := get_ds hg p.sig h
    unfold checkDeps
    dsimp only
    split
    · have h2 := checkDeps_ds hg l h1.1
      exact ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
    · exact h1

/-! ### Steps that keep the tree -/

/-- A step that allows `Fr` and keeps the invariant. -/
def Go (g : XGraph V X Unit) (E : Nat → Prop) (s t : St V X) : Prop := Fr g E s t ∧ WF t

theorem Go.trans {E F : Nat → Prop} {a b c : St V X} (wa : WF a) (h1 : Go g E a b) (h2 : Go g F b c)
    (hF : ∀ v < a.next, F v → E v) 
    (hN : ∀ v, a.next ≤ v → F v → (E v ∨ v < b.next) ∧ (v < b.next → (b.effs v).kind ≠ .user)) : Go g E a c :=
  ⟨h1.1.trans wa h2.1 hF hN, h2.2⟩

/-- Two steps of the same effect. -/
theorem Go.seq {e : Nat} {a b c : St V X} (h1 : Go g (· = e) a b) (wa : WF a) (h2 : Go g (· = e) b c) (he : Live a e) :
    Go g (· = e) a c :=
  h1.trans wa h2 (fun _ _ h => h) (fun v hv h => by exfalso; have := he.1; have h : v = e := h; omega)

theorem Go.refl {E : Nat → Prop} {a : St V X} (wa : WF a) : Go g E a a := ⟨Fr.refl E a, wa⟩

theorem Soft.go {E : Nat → Prop} {s t : St V X} (h : Soft g E s t) (w : WF s) : Go g E s t := ⟨h.fr, h.wf w⟩

/-- An effect that runs is not destroyed by its run. -/
theorem Fr.live {e : Nat} {s t : St V X} (h : Fr g (· = e) s t) (hl : Live s e) : Live t e := by
  refine ⟨Nat.lt_of_lt_of_le hl.1 h.next, ?_⟩
  cases hd : (t.effs e).dead with
  | false => rfl
  | true =>
    obtain ⟨w, x, y⟩ := h.die e hl.1 hl.2 hd
    omega

theorem soft_ds {E : Nat → Prop} (s : St V X) (d : DS V X Unit)
    (h : Inv g s.ds → Inv g d ∧ s.ds.wv ≤ d.wv ∧ d.sver = s.ds.sver ∧ d.sval = s.ds.sval) :
    Soft g E s { s with ds := d } :=
  { Soft.refl (g := g) E s with
    ds := fun hi => let ⟨a, b, c, d⟩ := h hi; ⟨a, b, fun i => by rw [c]; exact Nat.le_refl _, fun v0 h i => by
      show (_ → _ = _) ∧ _
      rw [d]; exact h i⟩
    svl := fun hi i _ => congrFun (h hi).2.2.2 i
    chg := fun hi v _ _ => ⟨Or.inl rfl, fun _ _ _ i _ hne => absurd (congrFun (h hi).2.2.1 i) hne⟩, same := fun _ => SameT.refl _ }

theorem soft_get (hg : g.Acyclic) {E : Nat → Prop} (s : St V X) (sg : Sig) :
    Soft g E s { s with ds := (XM.get g sg s.ds).1 } :=
  soft_ds s _ (fun h => get_ds hg sg h)

theorem soft_els {E : Nat → Prop} (s : St V X) (l : List (El V)) : Soft g E s { s with els := l } :=
  { Soft.refl (g := g) E s with }

theorem soft_say {E : Nat → Prop} (s : St V X) (e : Nat) (l : List (List (Option V))) :
    Soft g E s (s.logs (l.map (.say e))) :=
  { Soft.refl (g := g) E s with
    log := ⟨_, rfl, fun v h => by
      obtain ⟨x, _, hx⟩ := List.mem_map.mp h
      exact nomatch hx⟩ }

theorem up_other {s : St V X} {e v : Nat} (f : ER V X → ER V X) (h : v ≠ e) : (s.up e f).effs v = s.effs v :=
  fset_ne _ _ h

theorem up_self (s : St V X) (e : Nat) (f : ER V X → ER V X) : (s.up e f).effs e = f (s.effs e) := fset_same _ _ _

/-- A change of the record of the running effect that keeps its place. -/
theorem soft_up {E : Nat → Prop} (s : St V X) (e : Nat) (f : ER V X → ER V X) (he : E e) (hs : SameT (s.effs e) (f (s.effs e)))
    (h1 : (s.effs e).kind = .branch → (s.effs e).status = .clean → (f (s.effs e)).status = .clean)
    (h2 : (f (s.effs e)).deps = (s.effs e).deps ∨ ((s.effs e).kind = .branch → (f (s.effs e)).deps = [])) :
    Soft g E s (s.up e f) :=
  { Soft.refl (g := g) E s with
    same := fun v => by
      by_cases h : v = e
      · subst h; rw [up_self]; exact hs
      · rw [up_other f h]; exact SameT.refl _
    st := fun v _ => by
      by_cases h : v = e
      · subst h; rw [up_self]; exact Or.inr (Or.inr ⟨he, h1⟩)
      · rw [up_other f h]; exact Or.inl rfl
    dep := fun v _ => by
      by_cases h : v = e
      · subst h; rw [up_self]; exact h2.imp id (fun h => ⟨he, h⟩)
      · rw [up_other f h]; exact Or.inl rfl
    eag := EGrow.of rfl
    drt := fun v _ hn hd => (congrArg ER.status (up_other f (fun h : v = e => hn (h ▸ he)))).trans hd
    shn := fun v _ hn => congrArg ER.shown (up_other f (fun h : v = e => hn (h ▸ he)))
    chg := fun _ v _ hn => Chg.still (congrArg ER.status (up_other f (fun h : v = e => hn (h ▸ he)))) rfl
    lst := Lst.step (Nat.le_refl _) (fun v _ => by
      by_cases h : v = e
      · subst h; rw [up_self]; exact hs.kind
      · rw [up_other f h]) (fun _ h => Or.inl h) }

theorem Soft0.trans {E : Nat → Prop} {a b c : St V X} (h1 : Soft0 g E a b) (h2 : Soft0 g E b c) : Soft0 g E a c where
  next := h2.next.trans h1.next
  drt v hv he hd := h2.drt v (by rw [h1.next]; exact hv) he (h1.drt v hv he hd)
  same v := { toSameS := (h1.same v).toSameS.trans (h2.same v).toSameS, kids := (h2.same v).kids.trans (h1.same v).kids,
              cnt := (h2.same v).cnt.trans (h1.same v).cnt, dead := (h2.same v).dead.trans (h1.same v).dead }
  st v hv := by
    have hk := (h1.same v).kind
    have hu : a.upds = none → b.upds = none := fun h => by obtain ⟨l, x⟩ := h1.upds; rw [x, h]; rfl
    rcases h2.st v (by rw [h1.next]; exact hv) with y | y | y
    · rcases h1.st v hv with x | x | x
      · exact Or.inl (y.trans x)
      · exact Or.inr (Or.inl ⟨x.1, x.2.1, by rw [y]; exact x.2.2⟩)
      · exact Or.inr (Or.inr ⟨x.1, fun p q => y.trans (x.2 p q)⟩)
    · exact Or.inr (Or.inl ⟨by rw [← hk]; exact y.1, fun p q => hk.symm.trans (y.2.1 (h1.comm.trans p) (hu q)), y.2.2⟩)
    · refine Or.inr (Or.inr ⟨y.1, fun p q => y.2 (hk.trans p) ?_⟩)
      rcases h1.st v hv with x | x | x
      · exact x.trans q
      · exact absurd p x.1
      · exact x.2 p q
  dep v hv := by
    rcases h2.dep v (by rw [h1.next]; exact hv) with y | y
    · rcases h1.dep v hv with x | x
      · exact Or.inl (y.trans x)
      · exact Or.inr ⟨x.1, fun p => y.trans (x.2 p)⟩
    · exact Or.inr ⟨y.1, fun p => y.2 ((h1.same v).kind.trans p)⟩
  acts := h2.acts.trans h1.acts
  log := by
    obtain ⟨l, x, y⟩ := h1.log
    obtain ⟨l', x', y'⟩ := h2.log
    exact ⟨l ++ l', by rw [x', x, List.append_assoc], fun v h => (List.mem_append.mp h).elim (y v) (y' v)⟩
  coll := by
    obtain ⟨l, x⟩ := h1.coll
    obtain ⟨l', x'⟩ := h2.coll
    exact ⟨l ++ l', by rw [x', x]; cases a.coll <;> simp⟩
  upds := by
    obtain ⟨l, x⟩ := h1.upds
    obtain ⟨l', x'⟩ := h2.upds
    exact ⟨l ++ l', by rw [x', x]; cases a.upds <;> simp⟩
  sched := by
    obtain ⟨l, x⟩ := h1.sched
    obtain ⟨l', x'⟩ := h2.sched
    exact ⟨l ++ l', by rw [x', x, List.append_assoc]⟩
  un v h := h2.un v (h1.un v h)
  bop := ⟨fun h => h2.bop.1 (h1.bop.1 h), fun h => h2.bop.2 (h1.bop.2 h)⟩
  lst h := h2.lst (h1.lst h)
  ust h := h2.ust (h1.ust h)
  vp h := h2.vp (h1.vp h)
  vw h := h2.vw (h1.vw h)
  svl hi i h := by
    obtain ⟨x, _, y, _⟩ := h1.ds hi
    obtain ⟨_, _, z, _⟩ := h2.ds x
    have hy := y i
    have hz := z i
    have e1 : b.ds.sver i = a.ds.sver i := by omega
    exact (h2.svl x i (by omega)).trans (h1.svl hi i e1)
  shn v hv he := (h2.shn v (by rw [h1.next]; exact hv) he).trans (h1.shn v hv he)
  comm := h2.comm.trans h1.comm
  dfr := h2.dfr.trans h1.dfr
  early := h2.early.trans h1.early
  eag := h1.eag.trans h2.eag (by rw [h2.next]; exact Nat.le_refl _) (fun v _ => (h2.same v).kind)
  stuck := h2.stuck.trans h1.stuck
  ds h := by
    obtain ⟨x, y, z, u⟩ := h1.ds h
    obtain ⟨x', y', z', u'⟩ := h2.ds x
    exact ⟨x', Nat.le_trans y y', fun i => Nat.le_trans (z i) (z' i), fun v0 h => u' v0 (u v0 h)⟩

theorem Soft0.ncl {E : Nat → Prop} {s t : St V X} (h : Soft0 g E s t) {v : Nat} (hv : v < s.next) (he : ¬ E v)
    (hn : (s.effs v).status ≠ .clean) : (t.effs v).status ≠ .clean := by
  rcases h.st v hv with x | x | x
  · rw [x]; exact hn
  · exact x.2.2
  · exact absurd x.1 he

theorem Soft.trans {E : Nat → Prop} {a b c : St V X} (h1 : Soft g E a b) (h2 : Soft g E b c) : Soft g E a c :=
  { h1.toSoft0.trans h2.toSoft0 with
    chg := fun hi v hv he => by
      have hb : v < b.next := by rw [h1.next]; exact hv
      refine (h1.chg hi v hv he).trans (h2.chg (h1.ds hi).1 v hb he)
        (Got.mono h2.upds h2.sched (h2.un v) h2.comm h2.eag (h2.toSoft0.ncl hb he) (h2.same v).kind) ?_ ?_
      · intro h; rw [← (h2.same v).dead]; exact h
      · rcases h1.dep v hv with x | x
        · exact x
        · exact absurd x.1 he }

theorem keys_addUn (l : List (Nat × Status)) (e : Nat) (s : Status) (v : Nat) :
    v ∈ keys (addUn l e s) ↔ v ∈ keys l ∨ v = e := by
  unfold addUn keys
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨p, hp, he⟩ := h
    have he : p.1 = e := by simpa using he
    rw [List.map_map]
    have : (l.map ((fun p => p.1) ∘ fun p => if p.1 = e ∧ p.2 ≠ .dirty then (e, s) else p)) = l.map (·.1) := by
      refine List.map_congr_left (fun p _ => ?_)
      simp only [Function.comp]
      split
      · rename_i h; exact h.1.symm
      · rfl
    rw [this]
    exact ⟨Or.inl, fun h => h.elim id (fun h => h ▸ he ▸ List.mem_map_of_mem hp)⟩
  · simp

theorem keys_addAll (f : Nat → Status) (v : Nat) : ∀ (l : List Nat) (u : List (Nat × Status)),
    v ∈ keys (l.foldl (fun a e => addUn a e (f e)) u) ↔ v ∈ keys u ∨ v ∈ l
  | [], u => by simp
  | e :: l, u => by
    rw [List.foldl_cons, keys_addAll f v l, keys_addUn, List.mem_cons, or_assoc]

theorem addUn_ne {l : List (Nat × Status)} {e : Nat} {s : Status} (h : ∀ p ∈ l, p.2 ≠ .clean) (hs : s ≠ .clean) :
    ∀ p ∈ addUn l e s, p.2 ≠ .clean := by
  intro p hp
  unfold addUn at hp
  split at hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    split
    · exact hs
    · exact h q hq
  · rcases List.mem_append.mp hp with hp | hp
    · exact h p hp
    · rw [List.mem_singleton] at hp; subst hp; exact hs

theorem addAll_ne {f : Nat → Status} (hf : ∀ e, f e ≠ .clean) : ∀ (l : List Nat) {u : List (Nat × Status)},
    (∀ p ∈ u, p.2 ≠ .clean) → ∀ p ∈ l.foldl (fun a e => addUn a e (f e)) u, p.2 ≠ .clean
  | [], _, h => h
  | e :: l, _, h => addAll_ne hf l (addUn_ne h (hf e))

theorem markOf_ne (i : Nat) (x : ER V X) : markOf i x ≠ .clean := by unfold markOf; split <;> decide

theorem setSt_effs (l : List Nat) (f : ER V X → Status) (s : St V X) (v : Nat) :
    (setSt l f s).effs v = if v ∈ l then { s.effs v with status := f (s.effs v) } else s.effs v := by
  unfold setSt
  dsimp only
  simp only [List.contains_iff_mem]

/-- Marking keeps the tree. -/
theorem soft0_setSt {E : Nat → Prop} (s : St V X) (l : List Nat) (f : ER V X → Status) (hf : ∀ x, f x ≠ .clean)
    (h : ∀ v ∈ l, v < s.next → (s.effs v).kind ≠ .branch ∧ (s.comm = true → s.upds = none → (s.effs v).kind = .block)) (hd : ∀ v ∈ l, (s.effs v).status ≠ .dirty) :
    Soft0 g E s (setSt l f s) :=
  { (Soft.refl (g := g) E s).toSoft0 with
    same := fun v => by
      rw [setSt_effs]; split
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      · exact SameT.refl _
    st := fun v hv => by
      rw [setSt_effs]; split
      · rename_i hm; exact Or.inr (Or.inl ⟨(h v hm hv).1, (h v hm hv).2, hf _⟩)
      · exact Or.inl rfl
    dep := fun v _ => by rw [setSt_effs]; split <;> exact Or.inl rfl
    eag := EGrow.of rfl
    drt := fun v _ _ h => by
      rw [setSt_effs]; split
      · rename_i hm; exact absurd h (hd v hm)
      · exact h
    shn := fun v _ _ => by rw [setSt_effs]; split <;> rfl
    lst := Lst.step (Nat.le_refl _) (fun v _ => by rw [setSt_effs]; split <;> rfl) (fun _ h => Or.inl h) }

theorem setSt_kind (l : List Nat) (f : ER V X → Status) (s : St V X) (v : Nat) :
    ((setSt l f s).effs v).kind = (s.effs v).kind := by rw [setSt_effs]; split <;> rfl

theorem mem_marked {act : Option Nat} {i : Nat} {s : St V X} {v : Nat} : v ∈ marked act i s ↔
    v < s.next ∧ (s.effs v).dead = false ∧ some v ≠ act ∧ (s.effs v).status ≠ .dirty ∧ reaches s.ds i (s.effs v) = true := by
  unfold marked
  rw [List.mem_filter, List.mem_range]
  simp [and_assoc]

theorem marked_kind {act : Option Nat} {i : Nat} {s : St V X} (w : WF s) {v : Nat} (h : v ∈ marked act i s) :
    (s.effs v).kind ≠ .branch := by
  intro hk
  rw [mem_marked] at h
  have := w.deps v h.1 hk
  unfold reaches at h
  rw [this] at h
  exact absurd h.2.2.2.2 (by simp)

theorem soft0_mark {E : Nat → Prop} (act : Option Nat) (i : Nat) (s : St V X) (w : WF s) (hb : s.bopen = true) :
    Soft0 g E s (mark act i s) := by
  have mk : ∀ v ∈ marked act i s, v < s.next ∧ (s.effs v).kind ≠ .branch := fun v h =>
    ⟨(mem_marked.mp h).1, marked_kind w h⟩
  have nd : ∀ v ∈ marked act i s, (s.effs v).status ≠ .dirty := fun v h => (mem_marked.mp h).2.2.2.1
  unfold mark
  dsimp only
  split
  · rename_i u hu
    have := soft0_setSt (g := g) (E := E) s (marked act i s) (markOf i) (markOf_ne i)
      (fun v hv _ => ⟨marked_kind w hv, fun _ h => by rw [h] at hu; exact nomatch hu⟩) nd
    exact { this with
      upds := ⟨marked act i s, by rw [hu]; rfl⟩
      bop := ⟨id, fun _ _ => hb⟩
      lst := Lst.step (Nat.le_refl _) (fun v _ => setSt_kind _ _ _ v) (fun v h => by
        rcases h with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl (Or.inr (Or.inr (Or.inl (by rw [hu]; exact h))))
          · exact Or.inr ⟨(mk v h).1, by rw [setSt_kind]; exact (mk v h).2⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))) }
  · rename_i hu
    split
    · split
      · exact { (Soft.refl (g := g) E s).toSoft0 with
          un := fun v h => (keys_addAll _ v _ _).mpr (Or.inl h)
          ust := fun h => addAll_ne (fun e => by split; exact markOf_ne _ _; exact fun h => nomatch h) _ h
          bop := ⟨id, fun _ _ => hb⟩
          lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => by
            rcases h with h | h | h
            · exact Or.inl (Or.inl h)
            · rcases (keys_addAll _ v _ _).mp h with h | h
              · exact Or.inl (Or.inr (Or.inl h))
              · exact Or.inr (mk v h)
            · exact Or.inl (Or.inr (Or.inr h))) }
      · rename_i t d he
        have := soft0_setSt (g := g) (E := E) s
          ((marked act i s).filter (fun v => decide ((s.effs v).kind = .block))) (markOf i) (markOf_ne i)
          (fun v hv _ => ⟨marked_kind w (List.mem_filter.mp hv).1, fun _ _ => by simpa using (List.mem_filter.mp hv).2⟩)
          (fun v hv => nd v (List.mem_filter.mp hv).1)
        exact { this with
          un := fun v h => (keys_addAll _ v _ _).mpr (Or.inl h)
          ust := fun h => addAll_ne (fun e => by split; exact markOf_ne _ _; exact fun h => nomatch h) _ h
          bop := ⟨id, fun _ _ => hb⟩
          eag := by
            refine ⟨fun h => (nomatch he.symm.trans h), fun a b h => ?_⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans h))
            refine ⟨_, rfl, fun b hb => ?_⟩
            have hb := (List.mem_filter.mp hb).1
            have h2 := (List.mem_filter.mp hb).2
            exact ⟨(mk b (List.mem_filter.mp hb).1).1, (setSt_kind _ _ _ b).trans (by simpa using h2)⟩
          lst := Lst.step (Nat.le_refl _) (fun v _ => setSt_kind _ _ _ v) (fun v h => by
            rcases h with h | h | h
            · exact Or.inl (Or.inl h)
            · rcases (keys_addAll _ v _ _).mp h with h | h
              · exact Or.inl (Or.inr (Or.inl h))
              · exact Or.inr ⟨(mk v h).1, by rw [setSt_kind]; exact (mk v h).2⟩
            · exact Or.inl (Or.inr (Or.inr h))) }
    · rename_i hc
      have := soft0_setSt (g := g) (E := E) s (marked act i s)
        (fun x => if outside act s then .maybeDirty else markOf i x)
        (fun x => by split <;> simp [markOf_ne])
        (fun v hv _ => ⟨marked_kind w hv, fun h => absurd h hc⟩) nd
      exact { this with
        sched := ⟨_, rfl⟩
        bop := ⟨id, fun _ _ => hb⟩
        lst := Lst.step (Nat.le_refl _) (fun v _ => setSt_kind (marked act i s)
          (fun x => if outside act s then .maybeDirty else markOf i x) s v) (fun v h => by
          rcases h with h | h
          · rcases List.mem_append.mp h with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨(mk v h).1, by rw [setSt_kind]; exact (mk v h).2⟩
          · exact Or.inl (Or.inr h)) }

/-- MarkReactions reaches the effects of `marked`, and changes the status of no other effect. -/
theorem mark_got (act : Option Nat) (i : Nat) (s : St V X) (v : Nat) :
    (v ∈ marked act i s → Got (mark act i s) v) ∧
    (v ∉ marked act i s → ((mark act i s).effs v).status = (s.effs v).status) := by
  unfold mark
  dsimp only
  split
  · rename_i u hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · unfold Got
      refine ⟨List.mem_append_right _ h, ?_⟩
      show ((setSt _ _ s).effs v).status ≠ _
      rw [setSt_effs, ite_eq_left h]; exact markOf_ne _ _
    · show ((setSt _ _ s).effs v).status = _
      rw [setSt_effs, ite_eq_right h]
  · rename_i hu
    split
    · rename_i hc
      split
      · rename_i he
        refine ⟨fun h => ?_, fun _ => rfl⟩
        exact Got.commit hu hc ((keys_addAll _ v _ _).mpr (Or.inr h)) (fun _ t d h => nomatch he.symm.trans h)
      · rename_i t d he
        refine ⟨fun h => ?_, fun h => ?_⟩
        · refine Got.commit hu hc ((keys_addAll _ v _ _).mpr (Or.inr h)) (fun hk t' d' h' => ?_)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
          have hk : (s.effs v).kind = .block := (setSt_kind _ _ s v).symm.trans hk
          by_cases h1 : v ∈ t
          · exact Or.inl (List.mem_append_left _ h1)
          · by_cases h2 : v ∈ d
            · exact Or.inr h2
            · refine Or.inl (List.mem_append_right _ ?_)
              rw [List.mem_filter, List.mem_filter]
              exact ⟨⟨h, by simpa using hk⟩, by simp [h1, h2]⟩
        · show ((setSt _ _ s).effs v).status = _
          rw [setSt_effs, ite_eq_right (fun h' => h (List.mem_filter.mp h').1)]
    · rename_i hc
      refine ⟨fun h => ?_, fun h => ?_⟩
      · refine Got.idle hu hc (List.mem_append_right _ h) ?_
        show ((setSt (marked act i s) (fun x => if outside act s then .maybeDirty else markOf i x) s).effs v).status ≠ _
        rw [setSt_effs, ite_eq_left h]; dsimp only; split
        · exact fun h => nomatch h
        · exact markOf_ne _ _
      · show ((setSt (marked act i s) (fun x => if outside act s then .maybeDirty else markOf i x) s).effs v).status = _
        rw [setSt_effs, ite_eq_right h]

theorem vi_write {v0 : Nat → V} {s : St V X} {i : Nat} {v : V} (h : VI v0 s) :
    VI v0 ({ s with
      ds := setS g i v s.ds
      bopen := true
      prev := recPrev s i
      view := s.view.map (fun w => fset w i (recPrev s i i)) } : St V X) := by
  intro j
  have hj := h j
  have hv : j ≠ i → (setS g i v s.ds).sval j = s.ds.sval j := by
    intro hne; unfold setS; split
    · rfl
    · exact fset_ne _ _ hne
  by_cases hp : s.prev i = none
  · have hr : recPrev s i = fset s.prev i (some (s.ds.sval i, s.ds.sver i)) := by unfold recPrev; rw [ite_eq_left hp]
    dsimp only
    rw [hr]
    by_cases hji : j = i
    · subst hji
      rw [fset_same]
      refine ⟨(fun h => nomatch h), fun p h => ?_⟩
      obtain rfl := Option.some.inj h
      refine ⟨(hj.1 hp), fun w hw => ?_⟩
      obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.mp hw
      exact fset_same _ _ _
    · rw [fset_ne _ _ hji, hv hji]
      refine ⟨hj.1, fun p h => ⟨(hj.2 p h).1, fun w hw => ?_⟩⟩
      obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
      rw [fset_ne _ _ hji]; exact (hj.2 p h).2 w' hw'
  · have hr : recPrev s i = s.prev := by unfold recPrev; rw [ite_eq_right hp]
    dsimp only
    rw [hr]
    refine ⟨fun h => ?_, fun p h => ⟨(hj.2 p h).1, fun w hw => ?_⟩⟩
    · rw [hv (fun e => hp (e ▸ h))]; exact hj.1 h
    · obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
      by_cases hji : j = i
      · subst hji; rw [fset_same]; exact h
      · rw [fset_ne _ _ hji]; exact (hj.2 p h).2 w' hw'

theorem write_eq {act : Option Nat} {i : Nat} {v : V} {s : St V X} (h : g.srcEquals i v (s.ds.sval i) = false) :
    write g act i v s = mark act i { s with
      ds := setS g i v s.ds, bopen := true, prev := recPrev s i,
      view := s.view.map (fun w => fset w i (recPrev s i i)) } := by
  unfold write; rw [h]; rfl

theorem mark_ds (act : Option Nat) (i : Nat) (s : St V X) : (mark act i s).ds = s.ds := by
  unfold mark; dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem setS_sver (i : Nat) (v : V) (d : DS V X Unit) {j : Nat} (h : j ≠ i) : (setS g i v d).sver j = d.sver j := by
  unfold setS; split
  · rfl
  · exact fset_ne _ _ h

theorem setS_sval (i : Nat) (v : V) {d : DS V X Unit} (hi : Inv g d) {j : Nat} (h : (setS g i v d).sver j = d.sver j) :
    (setS g i v d).sval j = d.sval j := by
  unfold setS at h ⊢; split
  · rfl
  · rename_i hq
    rw [ite_eq_right hq] at h
    by_cases hj : j = i
    · subst hj
      have := hi.sverLe j
      have h : fset d.sver j (d.wv + 1) j = d.sver j := h
      rw [fset_same] at h; omega
    · exact fset_ne _ _ hj

/-- Set by user code: the effects that depend on the source are reached (step 5 of sec-internalset). -/
theorem soft_write {E : Nat → Prop} (act : Option Nat) (i : Nat) (v : V) (s : St V X) (w : WF s) (ha : ∀ a, act = some a → E a) :
    Soft g E s (write g act i v s) := by
  cases hq : g.srcEquals i v (s.ds.sval i) with
  | true => unfold write; rw [hq]; exact Soft.refl E s
  | false =>
    rw [write_eq hq]
    have h1 : Soft0 g E s { s with
        ds := setS g i v s.ds, bopen := true, prev := recPrev s i,
        view := s.view.map (fun w => fset w i (recPrev s i i)) } :=
      { (Soft.refl (g := g) E s).toSoft0 with
        bop := ⟨fun _ => rfl, fun _ _ => rfl⟩
        ds := fun h => let ⟨a, b, c⟩ := setS_ds i v h; ⟨a, b, c, fun _ h => vi_write (g := g) (i := i) (v := v) h⟩
        vw := fun h => by rw [Option.isSome_map]; exact h
        vp := fun h => by
          show s.view.map _ = some (recPrev s i)
          rw [show s.view = some s.prev from h, Option.map_some]
          refine congrArg some (funext fun j => ?_)
          by_cases hj : j = i
          · subst hj; exact fset_same _ _ _
          · rw [fset_ne _ _ hj]; unfold recPrev; split
            · exact (fset_ne _ _ hj).symm
            · rfl
        svl := fun hi j h => setS_sval i v hi h }
    refine { h1.trans (soft0_mark act i _ (w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) rfl) with
      chg := fun _ x hx hE => ⟨?_, fun hl p hp j hj hne => ?_⟩ }
    · by_cases hm : x ∈ marked act i { s with
          ds := setS g i v s.ds, bopen := true, prev := recPrev s i,
          view := s.view.map (fun w => fset w i (recPrev s i i)) }
      · exact Or.inr ((mark_got act i _ x).1 hm)
      · exact Or.inl ((mark_got act i _ x).2 hm)
    · rw [mark_ds] at hne
      have hji : j = i := Classical.byContradiction (fun h => hne (setS_sver i v s.ds h))
      subst hji
      by_cases hd : (s.effs x).status = .dirty
      · exact Or.inl hd
      · refine Or.inr ((mark_got act j _ x).1 (mem_marked.mpr ⟨hx, ?_, fun h => hE (ha x h.symm), hd, ?_⟩))
        · have := (soft0_mark (g := g) (E := E) act j { s with
            ds := setS g j v s.ds, bopen := true, prev := recPrev s j,
            view := s.view.map (fun w => fset w j (recPrev s j j)) }
            (w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) rfl).same x |>.dead
          exact this.symm.trans hl
        · unfold reaches
          exact List.any_eq_true.mpr ⟨p, hp, by rw [hj, reachB]; exact decide_eq_true rfl⟩

theorem soft_schedSelf {E : Nat → Prop} (s : St V X) (e : Nat) (x : Status) (he : E e) (hk : (s.effs e).kind ≠ .branch)
    (hl : e < s.next) : Soft g E s (schedSelf e x s) :=
  have hh := soft_up (g := g) (E := E) s e (fun y => { y with status := x }) he ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      (fun h => absurd h hk) (Or.inl rfl)
  { soft_up (g := g) (E := E) s e (fun y => { y with status := x }) he ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      (fun h => absurd h hk) (Or.inl rfl) with
    chg := fun _ v _ hn => Chg.still (congrArg ER.status (fset_ne _ _ (fun h : v = e => hn (h ▸ he)))) rfl
    sched := ⟨_, rfl⟩
    bop := ⟨fun _ => rfl, fun _ _ => rfl⟩
    lst := Lst.step (Nat.le_refl _) (fun v _ => (hh.same v).kind) (fun v h => by
      rcases h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl (Or.inl h)
        · rw [List.mem_singleton] at h; subst h
          exact Or.inr ⟨hl, fun h => hk ((hh.same v).kind.symm.trans h)⟩
      · exact Or.inl (Or.inr h)) }

theorem begin_self (s : St V X) (e : Nat) : (begin e s).effs e = { s.effs e with status := .clean } := fset_same _ _ _

theorem begin_other (s : St V X) {e v : Nat} (h : v ≠ e) : (begin e s).effs v = s.effs v := fset_ne _ _ h

theorem soft_begin {E : Nat → Prop} (s : St V X) (e : Nat) (he : E e) : Soft g E s (begin e s) :=
  { soft_up (g := g) (E := E) s e (fun y => { y with status := .clean }) he ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      (fun _ _ => rfl) (Or.inl rfl) with
    chg := fun _ v _ hn => Chg.still (congrArg ER.status (fset_ne _ _ (fun h : v = e => hn (h ▸ he)))) rfl
    log := ⟨[.run e], rfl, fun v h => by
      have : v = e := by simpa using h
      exact this ▸ he⟩ }

theorem soft_weaken {E : Nat → Prop} (s : St V X) (e : Nat) (r : Run V X) (he : E e) : Soft g E s (weaken e r s) := by
  unfold weaken
  split
  · exact Soft.refl E s
  · refine { soft_up (g := g) (E := E) s e (fun x => { x with status := if x.status = .dirty then .maybeDirty else x.status }) he
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => by rw [h]; rfl) (Or.inl rfl) with
        chg := fun _ v _ hn => Chg.still (congrArg ER.status (fset_ne _ _ (fun h : v = e => hn (h ▸ he)))) rfl
        un := ?_
        ust := fun h p hp => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          split
          · exact fun h => nomatch h
          · exact h q hq
        bop := ⟨id, fun h h' => h (h'.imp (fun h' hu => h' (by dsimp only; rw [hu]; rfl)) id)⟩
        lst := Lst.step (Nat.le_refl _) (fun v _ => ?_) (fun v h => Or.inl ?_) }
    rotate_left
    · exact ((soft_up (g := g) (E := E) s e (fun x => { x with status := if x.status = .dirty then .maybeDirty else x.status }) he
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => by rw [h]; rfl) (Or.inl rfl)).same v).kind
    · rcases h with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ?_)
        obtain ⟨p, hp, h⟩ := List.mem_map.mp h
        obtain ⟨q, hq, h'⟩ := List.mem_map.mp hp
        refine List.mem_map.mpr ⟨q, hq, ?_⟩
        rw [← h, ← h']
        split
        · rename_i hh; exact hh
        · rfl
      · exact Or.inr (Or.inr h)
    intro v hv
    obtain ⟨p, hp, h⟩ := List.mem_map.mp hv
    refine List.mem_map.mpr ⟨_, List.mem_map_of_mem hp, ?_⟩
    split
    · rename_i h'; exact h'.symm.trans h
    · exact h

theorem soft_selfInval {E : Nat → Prop} (s : St V X) (e : Nat) (r : Run V X) (he : E e)
    (hk : (s.effs e).kind = .branch → (s.effs e).deps = []) (hl : e < s.next) : Soft g E s (selfInval e r s) := by
  unfold selfInval
  dsimp only
  by_cases hb : (s.effs e).kind = .branch
  · simp [hk hb, reaches]
    exact Soft.refl E s
  · split
    · split
      · exact soft_schedSelf s e _ he hb hl
      · split
        · exact soft_schedSelf s e _ he hb hl
        · exact Soft.refl E s
    · exact Soft.refl E s

theorem soft_recheck {E : Nat → Prop} (s : St V X) (e : Nat) (he : E e)
    (hk : (s.effs e).kind = .branch → (s.effs e).deps = []) (hl : e < s.next) : Soft g E s (recheck e s) := by
  unfold recheck
  dsimp only
  by_cases hb : (s.effs e).kind = .branch
  · simp [hk hb]
    exact Soft.refl E s
  · split
    · exact soft_schedSelf s e _ he hb hl
    · exact Soft.refl E s

theorem soft_finish {E : Nat → Prop} (s : St V X) (e : Nat) (r : Run V X) (he : E e) (hl : e < s.next) :
    Soft g E s (finish e r s) := by
  unfold finish
  dsimp only
  generalize hr : (if (s.effs e).kind = .branch then ({ r with acc := [] } : Run V X) else r) = r'
  have ha : (s.effs e).kind = .branch → r'.acc = [] := fun hk => by rw [← hr, ite_eq_left hk]
  have h1 : Soft g E s { s.up e (fun x => { x with deps := r'.acc, ran := true }) with stk := s.stk.tail } :=
    { soft_up (g := g) (E := E) s e (fun x => { x with deps := r'.acc, ran := true }) he
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => h) (Or.inr ha) with }
  have d1 : (s.effs e).kind = .branch →
      (({ s.up e (fun x => { x with deps := r'.acc, ran := true }) with stk := s.stk.tail } : St V X).effs e).deps = [] := by
    intro hk
    show ((s.up e (fun x => { x with deps := r'.acc, ran := true })).effs e).deps = []
    rw [up_self]; exact ha hk
  have h2 := h1.trans (soft_weaken (g := g) (E := E) _ e r' he)
  have d2 : (s.effs e).kind = .branch → ((weaken e r' { s.up e (fun x => { x with deps := r'.acc, ran := true }) with stk := s.stk.tail }).effs e).deps = [] := by
    intro hk
    refine Eq.trans ?_ (d1 hk)
    unfold weaken
    split
    · rfl
    · simp [St.up, fset]
  have h3 := h2.trans (soft_selfInval (g := g) (E := E) _ e r' he (fun hk => d2 ((h2.same e).kind.symm.trans hk))
    (by rw [h2.next]; exact hl))
  refine h3.trans (soft_recheck (g := g) (E := E) _ e he (fun hk => ?_) (by rw [h3.next]; exact hl))
  have hk' : (s.effs e).kind = .branch := (h3.same e).kind.symm.trans hk
  refine Eq.trans ?_ (d2 hk')
  unfold selfInval
  dsimp only
  repeat' split
  all_goals first | rfl | simp [schedSelf, St.up, fset]

/-! ### New effects -/

theorem mem_insKid (k : Nat → Nat) (n c v : Nat) : ∀ (l : List Nat), v ∈ insKid k n c l ↔ v = c ∨ v ∈ l
  | [] => by simp [insKid]
  | d :: l => by
    unfold insKid
    split
    · simp
    · rw [List.mem_cons, mem_insKid k n c v l, List.mem_cons]
      exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (Or.imp id Or.inr), fun h => h.elim (Or.inr ∘ Or.inl) (Or.imp id Or.inr)⟩

theorem sorted_insKid (k k' : Nat → Nat) (n c : Nat) (hc : k' c = n) : ∀ (l : List Nat), (∀ d ∈ l, k' d = k d) →
    (∀ d ∈ l, k d ≠ n) → l.Pairwise (fun a b => k a < k b) → (insKid k n c l).Pairwise (fun a b => k' a < k' b)
  | [], _, _, _ => List.pairwise_singleton _ _
  | d :: l, h1, h2, h3 => by
    have h3' := List.pairwise_cons.mp h3
    have hd := h1 d List.mem_cons_self
    have hl : ∀ x ∈ l, k' x = k x := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    unfold insKid
    split
    · rename_i hlt
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [hc]
        rcases List.mem_cons.mp hx with hx | hx
        · subst hx; rw [hd]; exact hlt
        · rw [hl x hx]; exact Nat.lt_trans hlt (h3'.1 x hx)
      · exact h3.imp_of_mem (fun {a b} ha hb h => by rw [h1 a ha, h1 b hb]; exact h)
    · rename_i hlt
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, sorted_insKid k k' n c hc l hl (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h3'.2⟩
      rcases (mem_insKid k n c x l).mp hx with hx | hx
      · subst hx; rw [hc, hd]; have := h2 d List.mem_cons_self; omega
      · rw [hd, hl x hx]; exact h3'.1 x hx

section create
variable {s : St V X} {e k nm : Nat} {kd : Kd} {f : Fn V X}

theorem create_new (he : e < s.next) : (create kd nm f e k s).effs s.next =
    ⟨kd, nm, some e, k, (s.effs e).path ++ [k], f, [], 0, .done, [], .dirty, false, false, false⟩ := by
  unfold create
  dsimp only
  rw [fset_ne _ _ (by omega), fset_same]

theorem create_par : (create kd nm f e k s).effs e =
    { s.effs e with kids := insKid (fun d => (s.effs d).key) k s.next (s.effs e).kids, cnt := k + 1 } := by
  unfold create
  dsimp only
  rw [fset_same]

theorem create_old {v : Nat} (h1 : v ≠ e) (h2 : v ≠ s.next) : (create kd nm f e k s).effs v = s.effs v := by
  unfold create
  dsimp only
  rw [fset_ne _ _ h1, fset_ne _ _ h2]

theorem create_sameS {v : Nat} (h : v < s.next) : SameS (s.effs v) ((create kd nm f e k s).effs v) := by
  by_cases h1 : v = e
  · subst h1; rw [create_par]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [create_old h1 (by omega)]; exact SameS.refl _

theorem create_dead {v : Nat} (h : v < s.next) : ((create kd nm f e k s).effs v).dead = (s.effs v).dead := by
  by_cases h1 : v = e
  · subst h1; rw [create_par]
  · rw [create_old h1 (by omega)]

/-- A new effect keeps the invariant of the tree, if its key is new among the children of its parent. -/
theorem create_wf (w : WF s) (he : Live s e) (hk : ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k)
    (hc : (s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) : WF (create kd nm f e k s) := by
  have hn : (create kd nm f e k s).next = s.next + 1 := rfl
  have hne : s.next ≠ e := by have := he.1; omega
  have kidK : ∀ v < s.next, ∀ c, c ∈ ((create kd nm f e k s).effs v).kids ↔ (v = e ∧ c = s.next) ∨ c ∈ (s.effs v).kids := by
    intro v hv c
    by_cases h1 : v = e
    · subst h1; rw [create_par]; dsimp only; rw [mem_insKid]; simp
    · rw [create_old h1 (by omega)]; simp [h1]
  constructor
  · intro v hv c hc'
    rw [hn] at hv ⊢
    by_cases hv' : v < s.next
    · rw [create_dead hv']
      rcases (kidK v hv' c).mp hc' with ⟨h1, h2⟩ | h
      · subst h1; subst h2; rw [create_new he.1]; exact ⟨by omega, rfl, fun _ => rfl⟩
      · obtain ⟨x, y, z⟩ := w.kid v hv' c h
        rw [(create_sameS x).parent, create_dead x]
        exact ⟨by omega, y, z⟩
    · have : v = s.next := by omega
      subst this; rw [create_new he.1] at hc'; exact nomatch hc'
  · intro c hc' p hp
    rw [hn] at hc'
    by_cases hcn : c < s.next
    · rw [(create_sameS hcn).parent] at hp
      obtain ⟨x, y, z⟩ := w.par c hcn p hp
      have hp' : p < s.next := by omega
      rw [(create_sameS hcn).path, (create_sameS hcn).key, (create_sameS hp').path, create_dead hcn, create_dead hp']
      exact ⟨x, y, fun h => ⟨(z h).1, (kidK p hp' c).mpr (Or.inr (z h).2)⟩⟩
    · have : c = s.next := by omega
      subst this
      rw [create_new he.1] at hp ⊢
      have : p = e := (Option.some.inj hp).symm
      subst this
      rw [(create_sameS he.1).path, create_dead he.1]
      exact ⟨he.1, rfl, fun _ => ⟨he.2, (kidK p he.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  · intro c hc' hp
    rw [hn] at hc'
    by_cases hcn : c < s.next
    · rw [(create_sameS hcn).parent] at hp; exact w.root c hcn hp
    · have : c = s.next := by omega
      subst this; rw [create_new he.1] at hp; exact nomatch hp
  · intro v hv
    rw [hn] at hv
    by_cases hv' : v < s.next
    · by_cases h1 : v = e
      · subst h1; rw [create_par]
        refine sorted_insKid _ _ k s.next (by rw [create_new he.1]) _ (fun d hd => ?_) hk (w.sorted v he.1)
        exact (create_sameS (w.kid v he.1 d hd).1).key
      · rw [create_old h1 (by omega)]
        refine (w.sorted v hv').imp_of_mem (fun {a b} ha hb h => ?_)
        rw [(create_sameS (w.kid v hv' a ha).1).key, (create_sameS (w.kid v hv' b hb).1).key]; exact h
    · have : v = s.next := by omega
      subst this; rw [create_new he.1]; exact List.Pairwise.nil
  · intro v hv hb c hc'
    rw [hn] at hv
    by_cases hv' : v < s.next
    · rw [(create_sameS hv').kind] at hb
      rcases (kidK v hv' c).mp hc' with ⟨h1, h2⟩ | h
      · subst h1; subst h2; rw [create_new he.1, create_par]; exact Nat.lt_succ_self _
      · have hck := (w.kid v hv' c h).1
        rw [(create_sameS hck).key]
        have hlt := w.cnt v hv' hb c h
        by_cases h1 : v = e
        · subst h1; rw [create_par]; dsimp only; have := hc hb; omega
        · rw [create_old h1 (by omega)]; exact hlt
    · have : v = s.next := by omega
      subst this; rw [create_new he.1] at hc'; exact nomatch hc'
  · intro v hv hb
    rw [hn] at hv
    by_cases hv' : v < s.next
    · rw [(create_sameS hv').kind] at hb
      by_cases h1 : v = e
      · subst h1; rw [create_par]; exact w.deps v hv' hb
      · rw [create_old h1 (by omega)]; exact w.deps v hv' hb
    · have : v = s.next := by omega
      subst this; rw [create_new he.1]

/-- A new effect that is not a branch, or a branch that starts to run. -/
theorem new_fr {t : St V X} (he : Live s e)
    (hs : Soft g (· = s.next) (create kd nm f e k s) t) (hb : kd = .branch → (t.effs s.next).status = .clean)
    (hr : kd ≠ .user → ∃ l, t.log = s.log ++ l ∧ Ev.run s.next ∈ l)
    (hu : kd = .user → t.log = s.log ∧ (t.effs s.next).status = .dirty ∧ Listed t s.next) : Fr g (· = e) s t := by
  have hn : t.next = s.next + 1 := hs.next
  have h1 : ∀ v < s.next, v < (create kd nm f e k s).next := fun v hv => Nat.lt_succ_of_lt hv
  have hne : ∀ v < s.next, v ≠ s.next := fun v hv => Nat.ne_of_lt hv
  have hdead : ∀ v < s.next, (t.effs v).dead = (s.effs v).dead := fun v hv => (hs.same v).dead.trans (create_dead hv)
  have hstS : ∀ v < s.next, SameS (s.effs v) (t.effs v) := fun v hv => (create_sameS hv).trans (hs.same v).toSameS
  have stC : ∀ v < s.next, ((create kd nm f e k s).effs v).status = (s.effs v).status := by
    intro v hv
    by_cases h : v = e
    · subst h; rw [create_par]
    · rw [create_old h (hne v hv)]
  have st : ∀ v < s.next, (t.effs v).status = (s.effs v).status ∨ ((s.effs v).kind ≠ .branch ∧
      (s.comm = true → s.upds = none → (s.effs v).kind = .block) ∧ (t.effs v).status ≠ .clean) := by
    intro v hv
    have hk := (create_sameS (kd := kd) (nm := nm) (f := f) (e := e) (k := k) hv).kind
    rcases hs.st v (h1 v hv) with x | x | x
    · exact Or.inl (x.trans (stC v hv))
    · exact Or.inr ⟨by rw [← hk]; exact x.1, by rw [← hk]; exact x.2.1, x.2.2⟩
    · exact absurd x.1 (hne v hv)
  constructor
  case next => rw [hn]; exact Nat.le_succ _
  case stat => exact hstS
  case dead => exact fun v hv h => (hdead v hv).trans h
  case kids =>
    intro v hv hE _
    rw [(hs.same v).kids, create_old hE (hne v hv)]
  case kidsE =>
    intro v hv _ c hc
    refine Or.inl ?_
    rw [(hs.same v).kids]
    by_cases h : v = e
    · subst h; rw [create_par]; exact (mem_insKid _ _ _ _ _).mpr (Or.inr hc)
    · rw [create_old h (hne v hv)]; exact hc
  case down => intro v hv a b; rw [hdead v hv, a] at b; exact absurd b (by decide)
  case die => intro v hv a b; rw [hdead v hv, a] at b; exact absurd b (by decide)
  case stB =>
    intro v hv _ hk
    rcases st v hv with x | x
    · exact x
    · exact absurd hk x.1
  case brc =>
    intro v hv hk hc
    rcases st v hv with x | x
    · exact x.trans hc
    · exact absurd hk x.1
  case ncl =>
    intro v hv _ hc
    rcases st v hv with x | x
    · rw [x]; exact hc
    · exact x.2.2
  case drt => exact fun v hv _ hd => hs.drt v (h1 v hv) (hne v hv) ((stC v hv).trans hd)
  case quiet =>
    intro a b v hv _ hk
    rcases st v hv with x | x
    · exact x
    · exact absurd (x.2.1 a b) hk
  case deps =>
    intro v hv hE
    rcases hs.dep v (h1 v hv) with x | x
    · rw [x, create_old hE (hne v hv)]
    · exact absurd x.1 (hne v hv)
  case cnt => intro v hv hE; rw [(hs.same v).cnt, create_old hE (hne v hv)]
  case acts => exact fun v hv _ => isSkip_congr (show t.acts = s.acts from hs.acts) (hstS v hv).kind (hstS v hv).parent (hstS v hv).key
  case log =>
    obtain ⟨l, x, y⟩ := hs.log
    have x : t.log = s.log ++ l := x
    have hkn : (t.effs s.next).kind = kd := by rw [(hs.same _).kind, create_new he.1]
    by_cases hk : kd = .user
    · obtain ⟨a, _⟩ := hu hk
      have hl : l = [] := by rw [a] at x; exact List.self_eq_append_right.mp x
      subst hl
      refine ⟨[], x, (fun _ h => nomatch h), fun v hv hv' h => ?_⟩
      have : v = s.next := by omega
      subst this; exact absurd (hkn.trans hk) h
    · refine ⟨l, x, fun v h => ?_, fun v hv hv' _ => ?_⟩
      · have h := y v h
        subst h; exact Or.inr ⟨Nat.le_refl _, by omega, by rw [hkn]; exact hk⟩
      · have : v = s.next := by omega
        subst this
        obtain ⟨l', x', y'⟩ := hr hk
        rw [x] at x'
        rw [List.append_cancel_left x']; exact y'
  case fresh =>
    intro v hv hv' h
    have : v = s.next := by omega
    subst this
    rw [(hs.same _).kind, create_new he.1] at h
    exact (hu h).2
  case bop => exact hs.bop
  case lst =>
    intro h
    refine hs.lst (Lst.step (Nat.le_succ _) (fun v hv => (create_sameS hv).kind) (fun v h => Or.inl h) h)
  case coll => exact hs.coll
  case upds => exact hs.upds
  case sched => exact hs.sched
  case un => exact hs.un
  case ust => exact hs.ust
  case vp => exact hs.vp
  case vw => exact hs.vw
  case svl => exact hs.svl
  case shn =>
    intro v hv hE _
    exact (hs.shn v (h1 v hv) (hne v hv)).trans (by rw [create_old hE (hne v hv)])
  case acl =>
    intro h a ha
    rw [show t.acts = s.acts from hs.acts] at ha
    rw [hn]; exact Nat.lt_succ_of_lt (h a ha)
  case comm => exact hs.comm
  case dfr => exact hs.dfr
  case early => exact hs.early
  case eag => exact hs.eag
  case stuck => exact hs.stuck
  case chg =>
    intro hi v hv hE
    have h := hs.chg hi v (h1 v hv) (hne v hv)
    refine ⟨h.1.imp (fun h => h.trans (stC v hv)) id, fun hl p hp i hj hs => ?_⟩
    have := h.2 hl p (by rw [create_old hE (hne v hv)]; exact hp) i hj hs
    rwa [stC v hv] at this
  case new =>
    intro v hv hv'
    have : v = s.next := by omega
    subst this
    rw [(hs.same _).kind, (hs.same _).parent, create_new he.1]
    exact ⟨hb, e, rfl, Or.inl rfl⟩
  case ds => exact hs.ds

end create

/-! ### Destroying -/

/-- What removes the children `cs` of `e` and destroys them with their descendants, when `ks` stay
  (sec-destroyeffect): `s1` is `s` with the children `ks` for `e`. -/
theorem drop_go {s s1 t : St V X} {e : Nat} {ks cs : List Nat} (w : WF s) (he : Live s e)
    (hsub : ks.Sublist (s.effs e).kids) (hcs : ∀ c, c ∈ cs ↔ c ∈ (s.effs e).kids ∧ c ∉ ks)
    (hk : ∀ v, (s1.effs v).kids = if v = e then ks else (s.effs v).kids) (hn1 : s1.next = s.next)
    (ht : ∀ v, SameS (s.effs v) (t.effs v) ∧ (t.effs v).kids = (s1.effs v).kids ∧ (t.effs v).cnt = (s.effs v).cnt ∧
      (t.effs v).status = (s.effs v).status ∧ (t.effs v).deps = (s.effs v).deps ∧
      (t.effs v).dead = ((s.effs v).dead || (cs.flatMap (desc s1)).contains v))
    (hn : t.next = s.next) (hacts : t.acts = s.acts) (hlog : ∃ l, t.log = s.log ++ l ∧ ∀ v, Ev.run v ∉ l)
    (hcoll : t.coll = s.coll) (hupds : t.upds = s.upds) (hsched : t.sched = s.sched) (hun : t.unproc = s.unproc)
    (hcomm : t.comm = s.comm) (hdfr : t.dfr = s.dfr) (hearly : t.early = s.early) (heag : t.eag = s.eag)
    (hds : t.ds = s.ds) (hbop : t.bopen = s.bopen) (hprev : t.prev = s.prev) (hview : t.view = s.view)
    (hstuck : t.stuck = s.stuck)
    (hshn : ∀ v < s.next, v ≠ e → (s.effs v).parent ≠ some e → (t.effs v).shown = (s.effs v).shown) :
    Go g (· = e) s t := by
  -- the destroyed effects
  have hsubK : ∀ v < s1.next, ∀ c ∈ (s1.effs v).kids, v < c ∧ c < s1.next := by
    intro v hv c hc
    rw [hn1] at hv ⊢; rw [hk v] at hc
    split at hc
    · rename_i h; subst h; exact w.kidLt hv (hsub.subset hc)
    · exact w.kidLt hv hc
  have hcl : ∀ c ∈ cs, e < c ∧ c < s.next := fun c hc => w.kidLt he.1 ((hcs c).mp hc).1
  let D := cs.flatMap (desc s1)
  have dD : ∀ v, v ∈ D ↔ ∃ c ∈ cs, v ∈ desc s1 c := fun v => List.mem_flatMap
  have Dlt : ∀ v ∈ D, e < v ∧ v < s.next := by
    intro v hv
    obtain ⟨c, hc, h⟩ := (dD v).mp hv
    have := desc_le c v h
    have h2 := hcl c hc
    rw [hn1] at this
    exact ⟨by omega, this.2 h2.2⟩
  have eD : e ∉ D := fun h => Nat.lt_irrefl _ (Dlt e h).1
  have kD : ∀ v ∈ D, ∀ c ∈ (s.effs v).kids, c ∈ D := by
    intro v hv c hc
    obtain ⟨d, hd, h⟩ := (dD v).mp hv
    refine (dD c).mpr ⟨d, hd, desc_kids hsubK d (by rw [hn1]; exact (hcl d hd).2) v h c ?_⟩
    rw [hk v, ite_eq_right (fun (h : v = e) => eD (h ▸ hv))]; exact hc
  have pD : ∀ v ∈ D, v ∈ cs ∨ ∃ p ∈ D, (s.effs v).parent = some p := by
    intro v hv
    obtain ⟨d, hd, h⟩ := (dD v).mp hv
    rcases desc_parent (s := s1) d (by rw [hn1]; exact (hcl d hd).2) v h with h' | ⟨p, hp, h'⟩
    · exact Or.inl (h' ▸ hd)
    · have hpD : p ∈ D := (dD p).mpr ⟨d, hd, hp⟩
      rw [hk p, ite_eq_right (fun (h : p = e) => eD (h ▸ hpD))] at h'
      exact Or.inr ⟨p, hpD, (w.kid p (Dlt p hpD).2 v h').2.1⟩
  have deadT : ∀ v, (t.effs v).dead = false ↔ (s.effs v).dead = false ∧ v ∉ D := by
    intro v
    rw [(ht v).2.2.2.2.2, Bool.or_eq_false_iff]
    refine and_congr_right (fun _ => ?_)
    rw [← Bool.not_eq_true, List.contains_iff_mem]
  have deadN : ∀ v, (s.effs v).dead = false → (t.effs v).dead = true → v ∈ D := by
    intro v h h'
    rw [(ht v).2.2.2.2.2, h, Bool.false_or, List.contains_iff_mem] at h'; exact h'
  have deadD : ∀ v ∈ D, (t.effs v).dead = true := by
    intro v h
    rw [(ht v).2.2.2.2.2, List.contains_iff_mem.mpr h, Bool.or_true]
  have kidsT : ∀ v, (t.effs v).kids = if v = e then ks else (s.effs v).kids := fun v => (ht v).2.1.trans (hk v)
  -- a child of a live effect that is not destroyed stays
  have keep : ∀ v < s.next, v ∉ D → ∀ c ∈ (t.effs v).kids, c ∉ D := by
    intro v hv hvD c hc hcD
    rw [kidsT v] at hc
    have hcv : c ∈ (s.effs v).kids := by
      split at hc
      · rename_i h; subst h; exact hsub.subset hc
      · exact hc
    have hp := (w.kid v hv c hcv).2.1
    rcases pD c hcD with h | ⟨p, h, h'⟩
    · have h' := (hcs c).mp h
      have : v = e := Option.some.inj (hp.symm.trans (w.kid e he.1 c h'.1).2.1)
      subst this
      rw [ite_eq_left rfl] at hc
      exact h'.2 hc
    · exact hvD (Option.some.inj (hp.symm.trans h') ▸ h)
  refine ⟨?_, ?_⟩
  · constructor
    case next => rw [hn]; exact Nat.le_refl _
    case stat => exact fun v _ => (ht v).1
    case dead => intro v _ h; rw [(ht v).2.2.2.2.2, h, Bool.true_or]
    case kids => intro v _ hE _; rw [kidsT v, ite_eq_right hE]
    case kidsE =>
      intro v _ _ c hc
      rw [kidsT v]
      split
      · rename_i h; subst h
        by_cases hck : c ∈ ks
        · exact Or.inl hck
        · exact Or.inr (deadD c ((dD c).mpr ⟨c, (hcs c).mpr ⟨hc, hck⟩, desc_self _ _⟩))
      · exact Or.inl hc
    case down => exact fun v _ a b c hc => deadD c (kD v (deadN v a b) c hc)
    case die => exact fun v _ a b => ⟨e, rfl, (Dlt v (deadN v a b)).1⟩
    case stB => exact fun v _ _ _ => (ht v).2.2.2.1
    case brc => exact fun v _ _ h => (ht v).2.2.2.1.trans h
    case ncl => intro v _ _ h; rw [(ht v).2.2.2.1]; exact h
    case drt => intro v _ _ h; rw [(ht v).2.2.2.1]; exact h
    case quiet => exact fun _ _ v _ _ _ => (ht v).2.2.2.1
    case deps => exact fun v _ _ => (ht v).2.2.2.2.1
    case cnt => exact fun v _ _ => (ht v).2.2.1
    case acts => exact fun v _ _ => isSkip_congr hacts (ht v).1.kind (ht v).1.parent (ht v).1.key
    case log =>
      exact hlog.imp (fun l h => ⟨h.1, fun v hv => absurd hv (h.2 v), fun v a b => by rw [hn] at b; omega⟩)
    case fresh => intro v a b; rw [hn] at b; omega
    case bop => rw [hbop]; exact ⟨id, fun h => by unfold Opn at h ⊢; rw [hun, hsched, hbop]; exact h⟩
    case lst =>
      exact Lst.step (by rw [hn]; exact Nat.le_refl _) (fun v _ => (ht v).1.kind)
        (fun v h => Or.inl (by unfold Qd at h ⊢; rw [hsched, hun, hcoll, hupds] at h; exact h))
    case coll => exact ⟨[], by rw [hcoll]; cases s.coll <;> simp⟩
    case upds => exact ⟨[], by rw [hupds]; cases s.upds <;> simp⟩
    case sched => exact ⟨[], by rw [hsched, List.append_nil]⟩
    case un => intro v h; rw [hun]; exact h
    case ust => unfold Ust; rw [hun]; exact id
    case vp => unfold VP; rw [hview, hprev]; exact id
    case vw => rw [hview]; exact id
    case svl => intro _ i _; rw [hds]
    case shn => exact fun v hv hE hp => hshn v hv hE (fun h => hp e h rfl)
    case acl => intro h a ha; rw [hacts] at ha; rw [hn]; exact h a ha
    case comm => exact hcomm
    case dfr => exact hdfr
    case early => exact hearly
    case eag =>
      exact ⟨fun h => heag.trans h, fun a d h => ⟨[], by rw [heag, List.append_nil]; exact h, fun _ h => nomatch h⟩⟩
    case stuck => exact hstuck
    case chg =>
      exact fun _ v _ _ => ⟨Or.inl (ht v).2.2.2.1, fun _ _ _ _ _ h => absurd (by rw [hds]) h⟩
    case new => intro v a b; rw [hn] at b; omega
    case ds =>
      rw [hds]
      exact fun h => ⟨h, Nat.le_refl _, fun _ => Nat.le_refl _, fun v0 h => by unfold VI; rw [hds, hprev, hview]; exact h⟩
  · constructor
    · intro v hv c hc
      rw [hn] at hv ⊢
      have hc' : c ∈ (s.effs v).kids := by
        rw [kidsT v] at hc
        split at hc
        · rename_i h; subst h; exact hsub.subset hc
        · exact hc
      obtain ⟨x, y, z⟩ := w.kid v hv c hc'
      refine ⟨x, by rw [(ht c).1.parent]; exact y, fun h => ?_⟩
      have h := (deadT v).mp h
      exact (deadT c).mpr ⟨z h.1, keep v hv h.2 c hc⟩
    · intro c hc p hp
      rw [hn] at hc; rw [(ht c).1.parent] at hp
      obtain ⟨x, y, z⟩ := w.par c hc p hp
      refine ⟨x, by rw [(ht c).1.path, (ht p).1.path, (ht c).1.key]; exact y, fun h => ?_⟩
      have h := (deadT c).mp h
      obtain ⟨h1, h2⟩ := z h.1
      have hpD : p ∉ D := fun h' => h.2 (kD p h' c h2)
      refine ⟨(deadT p).mpr ⟨h1, hpD⟩, ?_⟩
      rw [kidsT p]
      split
      · rename_i h'; subst h'
        exact Classical.byContradiction (fun hck => h.2 ((dD c).mpr ⟨c, (hcs c).mpr ⟨h2, hck⟩, desc_self _ _⟩))
      · exact h2
    · intro c hc hp
      rw [hn] at hc; rw [(ht c).1.parent] at hp; exact w.root c hc hp
    · intro v hv
      rw [hn] at hv
      have : (t.effs v).kids.Sublist (s.effs v).kids := by
        rw [kidsT v]; split
        · rename_i h; subst h; exact hsub
        · exact List.Sublist.refl _
      exact ((w.sorted v hv).sublist this).imp (fun {a b} h => by rw [(ht a).1.key, (ht b).1.key]; exact h)
    · intro v hv hb c hc
      rw [hn] at hv; rw [(ht v).1.kind] at hb
      have hc' : c ∈ (s.effs v).kids := by
        rw [kidsT v] at hc
        split at hc
        · rename_i h; subst h; exact hsub.subset hc
        · exact hc
      rw [(ht c).1.key, (ht v).2.2.1]; exact w.cnt v hv hb c hc'
    · intro v hv hb
      rw [hn] at hv; rw [(ht v).1.kind] at hb
      rw [(ht v).2.2.2.2.1]; exact w.deps v hv hb

theorem tdLog_say (s : St V X) (e : Nat) : ∀ v, Ev.run v ∉ tdLog g s e := by
  intro v h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h
  exact nomatch hx

/-- UpdateBranchSlot destroys the branches that are not selected, and nothing else. -/
theorem applySel_go (e : Nat) (ks : List Nat) {s : St V X} (w : WF s) (he : Live s e) :
    Go g (· = e) s (applySel g e ks s) := by
  refine drop_go (ks := (s.effs e).kids.filter (fun c => ks.contains (s.effs c).key))
    (cs := (s.effs e).kids.filter (fun c => !ks.contains (s.effs c).key))
    (s1 := { s with effs := fun v => if v = e then { s.effs v with kids := (s.effs e).kids.filter (fun c => ks.contains (s.effs c).key) }
      else if ((s.effs e).kids.filter (fun c => ks.contains (s.effs c).key)).contains v then { s.effs v with shown := true } else s.effs v })
    w he List.filter_sublist ?_ ?_ rfl ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  · intro c
    rw [List.mem_filter, List.mem_filter]
    cases ks.contains (s.effs c).key <;> simp
  · intro v
    dsimp only
    split
    · rfl
    · split <;> rfl
  · intro v
    unfold applySel destroyAll
    dsimp only
    split <;> split <;> (try split) <;> simp_all <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨_, rfl, fun v h => ?_⟩
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
    exact tdLog_say _ x v hx
  · intro v hv hne hp
    have hnk : ((s.effs e).kids.filter (fun c => ks.contains (s.effs c).key)).contains v = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      exact fun h => hp (w.kid e he.1 v (List.mem_filter.mp h).1).2.1
    unfold applySel destroyAll
    dsimp only
    rw [ite_eq_right hne, hnk]
    split <;> rfl

/-- A change of [[Skipped]] for the branches of block `e` only. -/
theorem acts_go {e : Nat} {s : St V X} (w : WF s) (a : List (Act V))
    (h : ∀ v, (s.effs v).parent ≠ some e → isSkip { s with acts := a } v = isSkip s v)
    (hb : (∀ a ∈ s.acts, a.block < s.next) → ∀ x ∈ a, x.block < s.next) : Go g (· = e) s { s with acts := a } := by
  refine ⟨{ (Soft.refl (g := g) (· = e) s).fr with acts := fun v _ hp => h v (fun x => hp e x rfl), acl := hb }, ?_⟩
  exact w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)

theorem soft_revalid {E : Nat → Prop} (s : St V X) (cs : List Nat) (hcs : ∀ c ∈ cs, c < s.next) : Soft g E s (revalid cs s) := by
  unfold revalid
  dsimp only
  have mk : ∀ v ∈ (cs.flatMap (desc s)).filter (fun v => !(s.effs v).dead && decide ((s.effs v).kind ≠ .branch) &&
      decide ((s.effs v).status ≠ .clean)), v < s.next ∧ (s.effs v).kind ≠ .branch := by
    intro v h
    rw [List.mem_filter] at h
    obtain ⟨c, hc, hv⟩ := List.mem_flatMap.mp h.1
    exact ⟨(desc_le c v hv).2 (hcs c hc), by have := h.2; simp at this; exact this.1.2⟩
  generalize List.filter _ _ = l at mk ⊢
  have op : (s.bopen = true → (s.bopen || !l.isEmpty) = true) := fun h => by rw [h]; rfl
  split
  · refine { Soft.refl (g := g) E s with
      chg := fun _ _ _ _ => Chg.still rfl rfl
      un := fun v h => (keys_addAll _ v _ _).mpr (Or.inl h)
      ust := fun h => addAll_ne (f := fun _ => .maybeDirty) (fun _ h => nomatch h) _ h
      bop := ⟨op, fun h h' => ?_⟩
      lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => ?_) }
    · cases l with
      | nil => exact op (h h')
      | cons a l => simp
    · rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases (keys_addAll _ v _ _).mp h with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (mk v h)
      · exact Or.inl (Or.inr (Or.inr h))
  · refine { Soft.refl (g := g) E s with
      chg := fun _ _ _ _ => Chg.still rfl rfl
      sched := ⟨_, rfl⟩
      bop := ⟨op, fun h h' => ?_⟩
      lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => ?_) }
    · cases l with
      | nil => dsimp only at h'; rw [List.append_nil] at h'; exact op (h h')
      | cons a l => simp
    · rcases h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (mk v h)
      · exact Or.inl (Or.inr h)

theorem Go.live {e : Nat} {s t : St V X} (h : Go g (· = e) s t) (hl : Live s e) : Live t e := h.1.live hl

theorem select_go (e : Nat) (ks : List Nat) {s : St V X} (w : WF s) (he : Live s e) : Go g (· = e) s (select g e ks s) := by
  have fin : ∀ s' : St V X, WF s' → Live s' e → Go g (· = e) s'
      (match (if (s.effs e).ran then s.dfr else none) with
      | some ov => { s' with acts := if s'.acts.any (fun a => a.block == e) then s'.acts.map (fun a => if a.block = e then ⟨e, ks, ov⟩ else a)
                                      else s'.acts ++ [⟨e, ks, ov⟩] }
      | none => applySel g e ks { s' with acts := s'.acts.filter (fun a => a.block != e) }) := by
    intro s' w' he'
    split
    · rename_i ov _
      refine acts_go w' _ (fun v hv => ?_) ?_
      rotate_left
      · intro h x hx
        split at hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          split
          · exact he'.1
          · exact h y hy
        · rcases List.mem_append.mp hx with hx | hx
          · exact h x hx
          · rw [List.mem_singleton] at hx; subst hx; exact he'.1
      unfold isSkip
      refine congrArg _ ?_
      dsimp only
      split
      · rw [List.any_map]
        refine congrArg _ (funext fun a => ?_)
        simp only [Function.comp]
        split
        · rename_i ha; rw [ha]; simp [hv]
        · rfl
      · rw [List.any_append]; simp [hv]
    · have h1 : Go g (· = e) s' { s' with acts := s'.acts.filter (fun a => a.block != e) } := by
        refine acts_go w' _ (fun v hv => ?_) (fun h x hx => h x (List.mem_filter.mp hx).1)
        unfold isSkip
        refine congrArg _ ?_
        dsimp only
        rw [List.any_filter]
        refine congrArg _ (funext fun a => ?_)
        by_cases ha : a.block = e
        · rw [ha]; simp [hv]
        · simp [ha]
      exact h1.seq w' (applySel_go e ks h1.2 (h1.live he')) he'
  have h0 : ∀ s0 : St V X, s0 = (if ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)).isEmpty then s
      else revalid ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)) s) →
      Go g (· = e) s s0 ∧ s0.effs = s.effs ∧ s0.dfr = s.dfr := by
    intro s0 hs
    split at hs
    · rw [hs]; exact ⟨Go.refl w, rfl, rfl⟩
    · rw [hs]
      refine ⟨(soft_revalid s _ (fun c hc => (w.kid e he.1 c (List.mem_filter.mp hc).1).1)).go w, ?_⟩
      unfold revalid; dsimp only; split <;> exact ⟨rfl, rfl⟩
  unfold select
  dsimp only
  generalize hs : (if ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)).isEmpty then s
      else revalid ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)) s) = s0
  obtain ⟨h1, h2, h3⟩ := h0 s0 hs.symm
  have h4 := fin s0 h1.2 (h1.live he)
  rw [← h2, ← h3] at h4
  exact h1.seq w h4 he

/-! ### Runs -/

/-- What `exec_go` states for a function. -/
def ExecGo (g : XGraph V X Unit) (f : Fn V X) : Prop :=
  ∀ (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → Go g (· = e) s (exec g f e r s).1

/-- CreateEffect of an effect that runs at once (step 5 of sec-createeffect): the state after its run. -/
def child (g : XGraph V X Unit) (kd : Kd) (nm : Nat) (body : Fn V X) (e k : Nat) (s : St V X) : St V X × Run V X :=
  let s1 := create kd nm body e k s
  let p := exec g body s.next (Run.new s1) (begin s.next s1)
  (finish s.next p.2 p.1, p.2)

theorem create_live {kd : Kd} {nm : Nat} {f : Fn V X} {e k : Nat} {s : St V X} (he : e < s.next) :
    Live (create kd nm f e k s) s.next := ⟨Nat.lt_succ_self _, by rw [create_new he]⟩

/-- The new effect has been created and starts to run. -/
theorem start_go {kd : Kd} {nm : Nat} {body : Fn V X} {e k : Nat} {s : St V X} (hu : kd ≠ .user) (w : WF s) (he : Live s e)
    (hk : ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) (hc : (s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) :
    Go g (· = e) s (begin s.next (create kd nm body e k s)) := by
  have hs := soft_begin (g := g) (E := (· = s.next)) (create kd nm body e k s) s.next rfl
  refine ⟨new_fr he hs (fun _ => ?_) (fun _ => ⟨[.run s.next], rfl, List.mem_singleton_self _⟩) (fun h => absurd h hu),
    hs.wf (create_wf w he hk hc)⟩
  rw [begin_self]

theorem child_go {kd : Kd} {nm : Nat} {body : Fn V X} (hb : ExecGo g body) (hu : kd ≠ .user) {e k : Nat} {s : St V X} (w : WF s) (he : Live s e)
    (hk : ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) (hc : (s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) :
    Go g (· = e) s (child g kd nm body e k s).1 := by
  have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
  have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
    refine ⟨Nat.lt_succ_self _, ?_⟩
    rw [begin_self]; exact (create_live he.1).2
  have h2 := hb s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
  have h3 := (soft_finish (g := g) (E := (· = s.next)) (exec g body s.next (Run.new (create kd nm body e k s))
    (begin s.next (create kd nm body e k s))).1 s.next (exec g body s.next (Run.new (create kd nm body e k s))
    (begin s.next (create kd nm body e k s))).2 rfl (h2.live hl).1).go h2.2
  have hk' : ((begin s.next (create kd nm body e k s)).effs s.next).kind ≠ .user := by
    rw [begin_self, create_new he.1]; exact hu
  exact h1.trans w (h2.seq h1.2 h3 hl) (fun v hv h => absurd h (Nat.ne_of_lt hv)) (fun v _ h => by subst h; exact ⟨Or.inr hl.1, fun _ => hk'⟩)

/-- CreateEffect of a user effect. -/
theorem enlist_go {nm : Nat} {body : Fn V X} {e k : Nat} {s : St V X} (w : WF s) (he : Live s e)
    (hk : ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) (hc : (s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) :
    Go g (· = e) s (enlist s.next (create .user nm body e k s)) := by
  have hs : Soft g (· = s.next) (create .user nm body e k s) (enlist s.next (create .user nm body e k s)) := by
    have nk : ∀ v ∈ [s.next], v < (create .user nm body e k s).next ∧ ((create .user nm body e k s).effs v).kind ≠ .branch := by
      intro v h
      rw [List.mem_singleton] at h; subst h
      exact ⟨Nat.lt_succ_self _, by rw [create_new he.1]; exact fun h => nomatch h⟩
    unfold enlist
    split
    · rename_i l hl
      exact { Soft.refl (g := g) (· = s.next) (create .user nm body e k s) with
        chg := fun _ _ _ _ => Chg.still rfl rfl
        coll := ⟨[s.next], by rw [hl]; rfl⟩
        lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => by
          rcases h with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · rcases List.mem_append.mp h with h | h
            · exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [hl]; exact h))))
            · exact Or.inr (nk v h)) }
    · split
      · exact { Soft.refl (g := g) (· = s.next) (create .user nm body e k s) with
          chg := fun _ _ _ _ => Chg.still rfl rfl
          un := fun v h => (keys_addUn _ _ _ v).mpr (Or.inl h)
          ust := fun h => addUn_ne h (fun h => nomatch h)
          bop := ⟨fun _ => rfl, fun _ _ => rfl⟩
          lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => by
            rcases h with h | h | h
            · exact Or.inl (Or.inl h)
            · rcases (keys_addUn _ _ _ v).mp h with h | h
              · exact Or.inl (Or.inr (Or.inl h))
              · exact Or.inr (nk v (h ▸ List.mem_singleton_self _))
            · exact Or.inl (Or.inr (Or.inr h))) }
      · exact { Soft.refl (g := g) (· = s.next) (create .user nm body e k s) with
          chg := fun _ _ _ _ => Chg.still rfl rfl
          sched := ⟨_, rfl⟩
          bop := ⟨fun _ => rfl, fun _ _ => rfl⟩
          lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => by
            rcases h with h | h
            · rcases List.mem_append.mp h with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (nk v h)
            · exact Or.inl (Or.inr h)) }
  have hst : ∀ t : St V X, t.effs = (create .user nm body e k s).effs → (t.effs s.next).status = .dirty := by
    intro t ht; rw [ht, create_new he.1]
  refine ⟨new_fr (g := g) he hs (fun h => nomatch h) (fun h => absurd rfl h) (fun _ => ?_), hs.wf (create_wf w he hk hc)⟩
  unfold enlist
  split
  · rename_i l hl
    exact ⟨rfl, hst _ rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
  · rename_i hl
    split
    · rename_i hc
      refine ⟨rfl, hst _ rfl, ?_⟩
      unfold Listed; dsimp only; rw [hl]; dsimp only; rw [ite_eq_left hc]
      exact (keys_addUn _ _ _ _).mpr (Or.inr rfl)
    · rename_i hc
      refine ⟨rfl, hst _ rfl, ?_⟩
      unfold Listed; dsimp only; rw [hl]; dsimp only; rw [ite_eq_right hc]
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem cnt_new {s : St V X} (w : WF s) {e : Nat} (he : Live s e) (hb : (s.effs e).kind ≠ .block) :
    ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ (s.effs e).cnt := fun c hc => Nat.ne_of_lt (w.cnt e he.1 hb c hc)

theorem hasKey_false {s : St V X} {e k : Nat} (h : hasKey s e k = false) : ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k := by
  intro c hc hk
  unfold hasKey at h
  rw [List.any_eq_false] at h
  exact h c hc (by simp [hk])

/-- The step of the loop in which a block creates the branches that it does not have. -/
def pickStep (g : XGraph V X Unit) (content : Nat → Fn V X) (e : Nat) (s : St V X) (k : Nat) : St V X :=
  if hasKey s e k then s else (child g .branch 0 (content k) e k s).1

theorem exec_pick (ks : List Nat) (content : Nat → Fn V X) (e : Nat) (r : Run V X) (s : St V X) :
    exec g (.pick ks content) e r s =
      if (s.effs e).kind = .block then (select g e ks ((sortKeys ks).foldl (pickStep g content e) s), r) else (s, r) := by
  rw [exec]; rfl

theorem exec_spawn (kd : Kd) (nm : Nat) (body next : Fn V X) (e : Nat) (r : Run V X) (s : St V X) :
    exec g (.spawn kd nm body next) e r s =
      if (s.effs e).kind = .block then exec g next e r s else
      if kd = .user then exec g next e r (enlist s.next (create kd nm body e (s.effs e).cnt s)) else
      let p := child g kd nm body e (s.effs e).cnt s
      exec g next e (if kd = .branch then r else { r with ws := r.ws ++ p.2.ws }) p.1 := by
  rw [exec]; rfl

theorem picks_go {content : Nat → Fn V X} (hb : ∀ k, ExecGo g (content k)) {e : Nat} : ∀ (l : List Nat) {s : St V X}, WF s →
    Live s e → (s.effs e).kind = .block → Go g (· = e) s (l.foldl (pickStep g content e) s)
  | [], _, w, _, _ => Go.refl w
  | k :: l, s, w, he, hk => by
    rw [List.foldl_cons]
    have h1 : Go g (· = e) s (pickStep g content e s k) := by
      unfold pickStep
      split
      · exact Go.refl w
      · rename_i h
        exact child_go (hb k) (by decide) w he (hasKey_false (by simpa using h)) (fun h => absurd hk h)
    exact h1.seq w (picks_go hb l h1.2 (h1.live he) ((h1.1.stat e he.1).kind.trans hk)) he

/-- **What the function of an effect can change** (step 6 of sec-updatereaction). -/
theorem exec_go (hg : g.Acyclic) : ∀ (f : Fn V X), ExecGo g f := by
  intro f
  induction f with
  | ret td =>
    intro e r s w he
    exact (soft_up (g := g) (E := (· = e)) s e (fun x => { x with td := td }) rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => h) (Or.inl rfl)).go w
  | read sg k ih =>
    intro e r s w he
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    exact h1.seq w (ih _ e _ _ h1.2 (h1.live he)) he
  | readU sg k ih =>
    intro e r s w he
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    exact h1.seq w (ih _ e _ _ h1.2 (h1.live he)) he
  | write i v next ih =>
    intro e r s w he
    have h1 := (soft_write (g := g) (E := (· = e)) (some e) i v s w (fun a h => (Option.some.inj h).symm)).go w
    exact h1.seq w (ih e _ _ h1.2 (h1.live he)) he
  | say l next ih =>
    intro e r s w he
    have h1 := (soft_say (g := g) (E := (· = e)) s e [l]).go w
    exact h1.seq w (ih e _ _ h1.2 (h1.live he)) he
  | look n k ih => intro e r s w he; exact ih _ e r s w he
  | elem n v next ih =>
    intro e r s w he
    have h1 := (soft_els (g := g) (E := (· = e)) s (s.els ++ [⟨e, n, v⟩])).go w
    exact h1.seq w (ih e _ _ h1.2 (h1.live he)) he
  | text n v next ih =>
    intro e r s w he
    have h1 := (soft_els (g := g) (E := (· = e)) s
      (s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = n then { x with txt := v } else x))).go w
    exact h1.seq w (ih e _ _ h1.2 (h1.live he)) he
  | spawn kd nm body next ihb ihn =>
    intro e r s w he
    rw [exec_spawn]
    split
    · exact ihn e r s w he
    · rename_i hk
      split
      · rename_i hu; subst hu
        have h1 := enlist_go (g := g) (nm := nm) (body := body) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        exact h1.seq w (ihn e _ _ h1.2 (h1.live he)) he
      · rename_i hu
        have h1 := child_go (kd := kd) (nm := nm) ihb hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        exact h1.seq w (ihn e _ _ h1.2 (h1.live he)) he
  | pick ks content ih =>
    intro e r s w he
    rw [exec_pick]
    split
    · rename_i hk
      have h1 := picks_go ih (sortKeys ks) w he hk
      exact h1.seq w (select_go e ks h1.2 (h1.live he)) he
    · exact Go.refl w

/-- The state in which the function of `e` is called when it runs again (steps 3 to 5 of sec-runeffect). -/
def prep (g : XGraph V X Unit) (e : Nat) (st : St V X) : St V X :=
  let x := st.effs e
  let st1 := if x.kind = .block then st else destroyAll g x.kids (st.up e (fun x => { x with kids := [] }))
  (st1.logs (tdLog g st1 e)).up e (fun x => { x with td := .done })

theorem rerun_eq (e : Nat) (s : St V X) : rerun g e s =
    finish e (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).2
      (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).1 := rfl

theorem prep_go (e : Nat) {s : St V X} (w : WF s) (he : Live s e) : Go g (· = e) s (prep g e s) := by
  have h1 : Go g (· = e) s (if (s.effs e).kind = .block then s else
      destroyAll g (s.effs e).kids (s.up e (fun x => { x with kids := [] }))) := by
    split
    · exact Go.refl w
    · refine drop_go (ks := []) (cs := (s.effs e).kids) (s1 := s.up e (fun x => { x with kids := [] })) w he
        (List.nil_sublist _) (fun c => by simp) ?_ rfl ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
      · intro v
        by_cases h : v = e
        · subst h; rw [up_self, ite_eq_left rfl]
        · rw [up_other _ h, ite_eq_right h]
      · intro v
        have h1 : ∀ v, SameS (s.effs v) ((s.up e (fun x => { x with kids := [] })).effs v) ∧
            ((s.up e (fun x => { x with kids := [] })).effs v).cnt = (s.effs v).cnt ∧
            ((s.up e (fun x => { x with kids := [] })).effs v).status = (s.effs v).status ∧
            ((s.up e (fun x => { x with kids := [] })).effs v).deps = (s.effs v).deps ∧
            ((s.up e (fun x => { x with kids := [] })).effs v).dead = (s.effs v).dead := by
          intro v
          by_cases h : v = e
          · subst h; rw [up_self]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
          · rw [up_other _ h]; exact ⟨SameS.refl _, rfl, rfl, rfl, rfl⟩
        obtain ⟨a1, a2, a3, a4, a5⟩ := h1 v
        unfold destroyAll
        dsimp only
        split
        · rename_i hc
          exact ⟨⟨a1.kind, a1.nm, a1.parent, a1.key, a1.path, a1.fn⟩, rfl, a2, a3, a4, by rw [hc, Bool.or_true]⟩
        · rename_i hc
          refine ⟨a1, rfl, a2, a3, a4, ?_⟩
          rw [Bool.not_eq_true] at hc
          rw [hc, Bool.or_false]; exact a5
      · refine ⟨_, rfl, fun v h => ?_⟩
        obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
        exact tdLog_say _ x v hx
      · intro v _ hne _
        unfold destroyAll
        dsimp only
        rw [up_other _ hne]
        split <;> rfl
  unfold prep
  dsimp only
  generalize (if (s.effs e).kind = .block then s else
      destroyAll g (s.effs e).kids (s.up e (fun x => { x with kids := [] }))) = s1 at h1 ⊢
  have h2 := (soft_say (g := g) (E := (· = e)) s1 e ((s1.effs e).td.outs g (DS.init (viewSrc s1)))).go h1.2
  have h3 := (soft_up (g := g) (E := (· = e)) (s1.logs (tdLog g s1 e)) e (fun x => { x with td := .done }) rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ h => h) (Or.inl rfl)).go h2.2
  exact h1.seq w (h2.seq h1.2 h3 (h1.live he)) he

/-- **What a run of an existing effect can change** (sec-runeffect). -/
theorem rerun_go (hg : g.Acyclic) (e : Nat) {s : St V X} (w : WF s) (he : Live s e) : Go g (· = e) s (rerun g e s) := by
  rw [rerun_eq]
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have h3 := exec_go hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he))
  have h4 := (soft_finish (g := g) (E := (· = e)) (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).1 e
    (exec g (s.effs e).fn e (Run.new (prep g e s)) (begin e (prep g e s))).2 rfl (h3.live (h2.live (h1.live he))).1).go h3.2
  exact h1.seq w (h2.seq h1.2 (h3.seq h2.2 h4 (h2.live (h1.live he))) (h1.live he)) he

/-- **What a check of an effect can change** (sec-isdirty). -/
theorem isDirty_soft (hg : g.Acyclic) (e : Nat) (s : St V X) :
    Soft g (· = e) s (isDirty g e s).2 := by
  have hd := fun h => checkDeps_ds hg (s.effs e).deps (d := s.ds) h
  unfold isDirty
  split
  · exact Soft.refl _ _
  · exact Soft.refl _ _
  · dsimp only
    split
    · exact soft_ds s _ hd
    · exact (soft_ds s _ hd).trans (soft_up (g := g) (E := (· = e)) _ e (fun x => { x with status := .clean }) rfl
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ _ => rfl) (Or.inl rfl))

end SvelteReactivity.Pkg07Reactivity07
