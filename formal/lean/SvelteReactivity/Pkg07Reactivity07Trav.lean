/-
  Annex D.1, package 07-reactivity-07: the traversal (`tstep`, `trav`) of `Pkg07Reactivity07Machine.lean`:
  the order of its visits, and which effects it reaches.

  Clause references: sec-resolveroots, sec-traverseeffecttree.
-/
import SvelteReactivity.Pkg07Reactivity07Steps

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type}

/-! ### Ancestors -/

/-- `a` is `v` or an ancestor of `v`. -/
inductive Anc (s : St V X) (a : Nat) : Nat → Prop where
  | refl : Anc s a a
  | step {p v : Nat} : (s.effs v).parent = some p → Anc s a p → Anc s a v

theorem Anc.trans {s : St V X} {a b c : Nat} (h1 : Anc s a b) (h2 : Anc s b c) : Anc s a c := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact .step hp ih

/-- Two ancestors of an effect are on one path. -/
theorem Anc.total {s : St V X} {a b v : Nat} (h1 : Anc s a v) (h2 : Anc s b v) : Anc s a b ∨ Anc s b a := by
  induction h1 with
  | refl => exact Or.inr h2
  | step hp h ih =>
    cases h2 with
    | refl => exact Or.inl (.step hp h)
    | step hp' h' =>
      rw [hp] at hp'; obtain rfl := Option.some.inj hp'
      exact ih h'

/-- The child on the way down. -/
theorem Anc.child {s : St V X} {a v : Nat} (h : Anc s a v) : a = v ∨ ∃ c, (s.effs c).parent = some a ∧ Anc s c v := by
  induction h with
  | refl => exact Or.inl rfl
  | @step p v hp _ ih =>
    rcases ih with h | ⟨c, hc, h⟩
    · subst h; exact Or.inr ⟨v, hp, .refl⟩
    · exact Or.inr ⟨c, hc, .step hp h⟩

theorem Anc.le {s : St V X} (w : WF s) {a v : Nat} (h : Anc s a v) (hv : v < s.next) : a ≤ v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih =>
    have := (w.par _ hv _ hp).1
    have := ih (by omega)
    omega

theorem Anc.live {s : St V X} (w : WF s) {a v : Nat} (h : Anc s a v) (hv : Live s v) : Live s a := by
  induction h with
  | refl => exact hv
  | step hp _ ih =>
    obtain ⟨x, _, y⟩ := w.par _ hv.1 _ hp
    exact ih ⟨by have := hv.1; omega, (y hv.2).1⟩

theorem Anc.path {s : St V X} (w : WF s) {a v : Nat} (h : Anc s a v) (hv : v < s.next) :
    ∃ q, (s.effs v).path = (s.effs a).path ++ q ∧ (a ≠ v → q ≠ []) := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm, fun h => absurd rfl h⟩
  | @step p v hp _ ih =>
    obtain ⟨x, y, _⟩ := w.par _ hv _ hp
    obtain ⟨q, hq, _⟩ := ih (by omega)
    exact ⟨q ++ [(s.effs v).key], by rw [y, hq, List.append_assoc], fun _ h => by simp at h⟩

theorem Anc.prec {s : St V X} (w : WF s) {a v : Nat} (h : Anc s a v) (hv : v < s.next) (hne : a ≠ v) :
    Prec (s.effs a).path (s.effs v).path := by
  obtain ⟨q, hq, hn⟩ := h.path w hv
  cases q with
  | nil => exact absurd rfl (hn hne)
  | cons k q => rw [hq]; exact Prec.ext _ _ _

theorem Anc.congr {s t : St V X} (w : WF s) (h : ∀ v < s.next, (t.effs v).parent = (s.effs v).parent) {a v : Nat}
    (hv : v < s.next) : Anc t a v ↔ Anc s a v := by
  constructor
  · intro ha
    induction ha with
    | refl => exact .refl
    | step hp _ ih =>
      rw [h _ hv] at hp
      exact .step hp (ih (by have := (w.par _ hv _ hp).1; omega))
  · intro ha
    induction ha with
    | refl => exact .refl
    | step hp _ ih => exact .step ((h _ hv).trans hp) (ih (by have := (w.par _ hv _ hp).1; omega))

/-- The root is an ancestor of every effect. -/
theorem Anc.root {s : St V X} (w : WF s) : ∀ (v : Nat), v < s.next → Anc s 0 v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv
    cases hp : (s.effs v).parent with
    | none => rw [w.root v hv hp]; exact .refl
    | some p => have := (w.par v hv p hp).1; exact .step hp (ih p this (by omega))

theorem mem_ancs {s : St V X} (w : WF s) : ∀ (v : Nat), v < s.next → ∀ a, a ∈ v :: ancs s v ↔ Anc s a v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv a
    rw [ancs, List.mem_cons]
    cases hp : (s.effs v).parent with
    | none =>
      constructor
      · rintro (h | h)
        · subst h; exact .refl
        · exact nomatch h
      · intro h
        cases h with
        | refl => exact Or.inl rfl
        | step h _ => rw [hp] at h; exact nomatch h
    | some p =>
      have hlt := (w.par v hv p hp).1
      have := ih p hlt (by omega) a
      dsimp only
      rw [dite_eq_left hlt, this]
      constructor
      · rintro (h | h)
        · subst h; exact .refl
        · exact .step hp h
      · intro h
        cases h with
        | refl => exact Or.inl rfl
        | step h h' => rw [hp] at h; obtain rfl := Option.some.inj h; exact Or.inr h'

theorem skipped_iff {s : St V X} (w : WF s) {v : Nat} (hv : v < s.next) :
    skipped s v = true ↔ ∃ a, Anc s a v ∧ isSkip s a = true := by
  unfold skipped
  rw [List.any_eq_true]
  exact ⟨fun ⟨a, h, h'⟩ => ⟨a, (mem_ancs w v hv a).mp h, h'⟩, fun ⟨a, h, h'⟩ => ⟨a, (mem_ancs w v hv a).mpr h, h'⟩⟩

theorem isSkip_kind {s : St V X} {k : Nat} (h : isSkip s k = true) : (s.effs k).kind = .branch := by
  unfold isSkip at h; rw [Bool.and_eq_true] at h; simpa using h.1

/-- A skipped branch is a child of a block of the recorded actions. -/
theorem isSkip_iff {s : St V X} {k : Nat} : isSkip s k = true ↔ (s.effs k).kind = .branch ∧
    ∃ a ∈ s.acts, (s.effs k).parent = some a.block ∧ (s.effs k).key ∉ a.sel := by
  unfold isSkip; simp

/-! ### The way to an effect -/

/-- A traversal enters `v`: it is not a branch whose status is `clean`. -/
def nc (s : St V X) (v : Nat) : Prop := (s.effs v).kind = .branch → (s.effs v).status ≠ .clean

/-- The way down from `k` to `x` has no branch that is `clean`. -/
def Chain (s : St V X) (k x : Nat) : Prop := Anc s k x ∧ ∀ b, Anc s k b → Anc s b x → nc s b

theorem Chain.trans {s : St V X} {a b c : Nat} (h1 : Chain s a b) (h2 : Chain s b c) : Chain s a c := by
  refine ⟨h1.1.trans h2.1, fun d hd hc => ?_⟩
  rcases hc.total h2.1 with h | h
  · exact h1.2 d hd h
  · exact h2.2 d h hc

theorem Chain.sub {s : St V X} {a b c : Nat} (h : Chain s a c) (h1 : Anc s a b) (h2 : Anc s b c) : Chain s b c :=
  ⟨h2, fun d hd hc => h.2 d (h1.trans hd) hc⟩

/-- Below a branch that the current batch skips. -/
def Hid (s : St V X) (x : Nat) : Prop := ∃ k, isSkip s k = true ∧ Chain s k x

/-- With the list `w`, the traversal gets to `x`, or `x` is destroyed or below a skipped branch. -/
def Rch (w : List Nat) (s : St V X) (x : Nat) : Prop := (s.effs x).dead = true ∨ (∃ k ∈ w, Chain s k x) ∨ Hid s x

section
variable [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### One visit -/

/-- The effect that a visit of `e` may run. -/
def Vs (s : St V X) (e : Nat) : Nat → Prop := fun v => v = e ∧ (s.effs e).kind ≠ .user ∧ (s.effs e).dead = false

/-- Whether the visit of `e` re-runs it (step 2.e of sec-traverseeffecttree). -/
def Runs (g : XGraph V X Unit) (e : Nat) (s : St V X) : Prop :=
  (s.effs e).dead = false ∧ (s.effs e).kind ≠ .branch ∧ (s.effs e).kind ≠ .user ∧ (isDirty g e s).1 = true

/-- What a visit does: it goes on with the children of `e` as they are after the visit, or with none of them if `e` is
  destroyed or a branch that is `clean` or skipped. -/
structure Vis (g : XGraph V X Unit) (e : Nat) (s : St V X) (ks : List Nat) (t : St V X) : Prop where
  go : Go g (Vs s e) s t
  ks : (ks = (t.effs e).kids ∧ (s.effs e).dead = false ∧ nc s e ∧ isSkip s e = false ∧
      ((s.effs e).kind = .branch → (t.effs e).status = .clean)) ∨
    (ks = [] ∧ t = s ∧ ((s.effs e).dead = true ∨ ((s.effs e).kind = .branch ∧ ((s.effs e).status = .clean ∨ isSkip s e = true))))
  run : Runs g e s → t = rerun g e (isDirty g e s).2
  norun : ¬ Runs g e s → t.next = s.next ∧ t.log = s.log ∧ t.els = s.els
  user : (s.effs e).dead = false → (s.effs e).kind = .user → t.coll = s.coll.map (fun l => if l.contains e then l else l ++ [e])
  cl : (s.effs e).kind ≠ .user → ¬ Runs g e s → t.coll = s.coll

theorem Go.weaken {E F : Nat → Prop} {s t : St V X} (h : Go g E s t) (hE : ∀ v, E v → F v) : Go g F s t :=
  ⟨h.1.weaken hE, h.2⟩

theorem isDirty_same (e : Nat) (s : St V X) : (isDirty g e s).2.next = s.next ∧ (isDirty g e s).2.log = s.log ∧
    (isDirty g e s).2.els = s.els ∧ (isDirty g e s).2.coll = s.coll := by
  unfold isDirty
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem tstep_vis (hg : g.Acyclic) {e : Nat} {w : List Nat} {s : St V X} (wf : WF s) (he : e < s.next) :
    ∃ ks t, tstep g (e :: w, s) = (ks ++ w, t) ∧ Vis g e s ks t := by
  unfold tstep
  dsimp only
  by_cases hd : (s.effs e).dead = true
  · rw [ite_eq_left hd]
    have nr : ¬ Runs g e s := fun h => by rw [h.1] at hd; exact absurd hd (by decide)
    exact ⟨[], s, rfl, ⟨Go.refl wf, Or.inr ⟨rfl, rfl, Or.inl hd⟩, fun h => absurd h nr, fun _ => ⟨rfl, rfl, rfl⟩,
      fun h => absurd (hd.symm.trans h) (by decide), fun _ _ => rfl⟩⟩
  · rw [ite_eq_right hd]
    have hd : (s.effs e).dead = false := by simpa using hd
    have gen : ∀ k : Kd, (s.effs e).kind = k → k ≠ .branch → k ≠ .user →
        ∃ ks t, (((if (isDirty g e s).1 = true then rerun g e (isDirty g e s).2 else (isDirty g e s).2).effs e).kids ++ w,
          (if (isDirty g e s).1 = true then rerun g e (isDirty g e s).2 else (isDirty g e s).2)) = (ks ++ w, t) ∧ Vis g e s ks t := by
      intro k hk1 hk2 hk3
      refine ⟨_, _, rfl, ?_⟩
      have hE : ∀ v, v = e → Vs s e v := fun v h => ⟨h, by rw [hk1]; exact hk3, hd⟩
      have h1 := (isDirty_soft hg e s).go wf
      have hs : isSkip s e = false := by
        cases h : isSkip s e with
        | false => rfl
        | true => exact absurd ((hk1.symm).trans (isSkip_kind h)) hk2
      constructor
      · split
        · exact (h1.seq wf (rerun_go hg e h1.2 (h1.live ⟨he, hd⟩)) ⟨he, hd⟩).weaken hE
        · exact h1.weaken hE
      · exact Or.inl ⟨rfl, hd, fun h => absurd (hk1.symm.trans h) hk2, hs, fun h => absurd (hk1.symm.trans h) hk2⟩
      · intro h; rw [ite_eq_left h.2.2.2]
      · intro h
        have : ¬ (isDirty g e s).1 = true := fun h' => h ⟨hd, by rw [hk1]; exact hk2, by rw [hk1]; exact hk3, h'⟩
        rw [ite_eq_right this]
        exact ⟨(isDirty_same e s).1, (isDirty_same e s).2.1, (isDirty_same e s).2.2.1⟩
      · exact fun _ h => absurd (hk1.symm.trans h) hk3
      · intro _ h
        have : ¬ (isDirty g e s).1 = true := fun h' => h ⟨hd, by rw [hk1]; exact hk2, by rw [hk1]; exact hk3, h'⟩
        rw [ite_eq_right this]
        exact (isDirty_same e s).2.2.2
    split
    · rename_i hb
      have nr : ¬ Runs g e s := fun h => h.2.1 hb
      split
      · rename_i h
        exact ⟨[], s, rfl, ⟨Go.refl wf, Or.inr ⟨rfl, rfl, Or.inr ⟨hb, h⟩⟩, fun h => absurd h nr, fun _ => ⟨rfl, rfl, rfl⟩,
          (fun _ h => absurd (hb.symm.trans h) (by decide)), fun _ _ => rfl⟩⟩
      · rename_i h
        refine ⟨_, _, rfl, ⟨((soft_up (g := g) (E := (· = e)) s e (fun x => { x with status := .clean }) rfl
          ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ (fun _ _ => rfl) (Or.inl rfl)).go wf).weaken
            (fun v hv => ⟨hv, by rw [hb]; decide, hd⟩), Or.inl ⟨?_, hd, fun _ hc => h (Or.inl hc), ?_, fun _ => ?_⟩,
          fun h => absurd h nr, fun _ => ⟨rfl, rfl, rfl⟩, (fun _ h => absurd (hb.symm.trans h) (by decide)), fun _ _ => rfl⟩⟩
        · rw [up_self]
        · cases h' : isSkip s e with
          | false => rfl
          | true => exact absurd (Or.inr h') h
        · rw [up_self]
    · rename_i hb
      have nr : ¬ Runs g e s := fun h => h.2.2.1 hb
      refine ⟨_, _, rfl, ⟨?_, Or.inl ⟨rfl, hd, fun h => absurd (hb.symm.trans h) (by decide), ?_,
        fun h => absurd (hb.symm.trans h) (by decide)⟩, fun h => absurd h nr, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl,
        fun h => absurd hb h⟩⟩
      · refine Soft.go { Soft.refl (g := g) (Vs s e) s with
          chg := fun _ _ _ _ => Chg.still rfl rfl
          coll := ?_
          lst := Lst.step (Nat.le_refl _) (fun _ _ => rfl) (fun v h => ?_) } wf
        rotate_left
        · rcases h with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · dsimp only at h
            cases hcc : s.coll with
            | none => rw [hcc] at h; exact nomatch h
            | some l =>
              rw [hcc] at h
              have h : v ∈ (if l.contains e then l else l ++ [e]) := h
              have : v ∈ l ∨ v = e := by
                split at h
                · exact Or.inl h
                · exact (List.mem_append.mp h).imp id (List.mem_singleton.mp ·)
              rcases this with h | h
              · exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [hcc]; exact h))))
              · subst h; exact Or.inr ⟨he, by show (s.effs v).kind ≠ _; rw [hb]; exact fun h => nomatch h⟩
        cases s.coll with
        | none => exact ⟨[], rfl⟩
        | some l =>
          by_cases h : l.contains e = true
          · exact ⟨[], by simp only [Option.map_some, h, ite_true, List.append_nil]⟩
          · exact ⟨[e], by simp only [Option.map_some, h]; rfl⟩
      · cases h : isSkip s e with
        | false => rfl
        | true => exact absurd (hb.symm.trans (isSkip_kind h)) (by decide)
    · rename_i h1 h2
      exact gen _ rfl h1 h2

/-- What a visit cannot change on the way to `x`, if `e` is not on it. -/
theorem Chain.keep {E : Nat → Prop} {s t : St V X} (h : Fr g E s t) (wf : WF s) {k x : Nat} (hx : x < s.next)
    (hc : Chain s k x) (hn : ∀ b, Anc s k b → Anc s b x → ¬ E b) : Chain t k x := by
  refine ⟨(Anc.congr wf (fun v hv => (h.stat v hv).parent) hx).mpr hc.1, fun b h1 h2 hk => ?_⟩
  have h2 := (Anc.congr wf (fun v hv => (h.stat v hv).parent) hx).mp h2
  have hb : b < s.next := Nat.lt_of_le_of_lt (h2.le wf hx) hx
  have h1 := (Anc.congr wf (fun v hv => (h.stat v hv).parent) hb).mp h1
  have hk : (s.effs b).kind = .branch := (h.stat b hb).kind.symm.trans hk
  rw [h.stB b hb (hn b h1 h2) hk]
  exact hc.2 b h1 h2 hk

theorem live_mono {E : Nat → Prop} {s t : St V X} (h : Fr g E s t) {v : Nat} (hv : v < s.next) (hl : Live t v) : Live s v := by
  refine ⟨hv, ?_⟩
  cases hd : (s.effs v).dead with
  | false => rfl
  | true => exact absurd ((h.dead v hv hd).symm.trans hl.2) (by decide)

/-- **The step of the traversal keeps the way to `x`**: after the visit of another effect `e`, the traversal still
  gets to `x`, or `x` is destroyed or below a skipped branch. -/
theorem Vis.rch {e : Nat} {w ks : List Nat} {s t : St V X} (h : Vis g e s ks t) (wf : WF s) {x : Nat} (hx : x < s.next)
    (hr : Rch (e :: w) s x) (hne : x ≠ e ∨ isSkip s e = true) : Rch (ks ++ w) t x := by
  cases hd : (t.effs x).dead with
  | true => exact Or.inl hd
  | false =>
  have fr := h.go.1
  have lt : Live t x := ⟨Nat.lt_of_lt_of_le hx fr.next, hd⟩
  have ls : Live s x := live_mono fr hx lt
  have ac : ∀ {a v}, v < s.next → (Anc t a v ↔ Anc s a v) := fun hv => Anc.congr wf (fun v hv => (fr.stat v hv).parent) hv
  -- `x` is below `e`
  have below : Chain s e x → Rch (ks ++ w) t x := by
    intro hc
    rcases h.ks with ⟨hks, hde, _, hsk, _⟩ | ⟨_, hts, hh⟩
    · rcases hc.1.child with hh | ⟨c, hcp, hca⟩
      · subst hh
        rcases hne with h' | h'
        · exact absurd rfl h'
        · rw [hsk] at h'; exact absurd h' (by decide)
      have hcl : Live t c := ((ac hx).mpr hca).live h.go.2 lt
      have hcs : c < s.next := Nat.lt_of_le_of_lt (hca.le wf hx) hx
      have hcp' : (t.effs c).parent = some e := (fr.stat c hcs).parent.trans hcp
      have hmem := ((h.go.2.par c hcl.1 e hcp').2.2 hcl.2).2
      refine Or.inr (Or.inl ⟨c, List.mem_append_left _ (hks ▸ hmem), ?_⟩)
      refine (hc.sub (.step hcp .refl) hca).keep fr wf hx (fun b h1 h2 hb => ?_)
      have hb : b = e := hb.1
      subst hb
      have := h1.le wf (Nat.lt_of_le_of_lt (h2.le wf hx) hx)
      have := (wf.par c hcs b hcp).1
      omega
    · subst hts
      rcases hh with hh | ⟨hb, hh⟩
      · have := (hc.1.live wf ls).2; rw [hh] at this; exact absurd this (by decide)
      · rcases hh with hh | hh
        · exact absurd hh (hc.2 e .refl hc.1 hb)
        · exact Or.inr (Or.inr ⟨e, hh, hc⟩)
  -- another way
  have other : ∀ k, Chain s k x → k ≠ e → (k ∈ w ∨ isSkip s k = true) → Rch (ks ++ w) t x := by
    intro k hc hke hk
    by_cases he : Anc s k e ∧ Anc s e x
    · exact below (hc.sub he.1 he.2)
    · have hc' : Chain t k x := hc.keep fr wf hx (fun b h1 h2 hb => he (hb.1 ▸ ⟨h1, h2⟩))
      rcases hk with hk | hk
      · exact Or.inr (Or.inl ⟨k, List.mem_append_right _ hk, hc'⟩)
      · have hkl := hc'.1.live h.go.2 lt
        have hks : k < s.next := Nat.lt_of_le_of_lt (hc.1.le wf hx) hx
        cases hsk : isSkip t k with
        | true => exact Or.inr (Or.inr ⟨k, hsk, hc'⟩)
        | false =>
          have hp : (s.effs k).parent = some e := by
            refine Classical.byContradiction (fun hp => ?_)
            rw [fr.acts k hks (fun p hp' hb => hp (hb.1 ▸ hp')), hk] at hsk
            exact absurd hsk (by decide)
          rcases h.ks with ⟨hks', _⟩ | ⟨_, hts, _⟩
          · have hmem := ((h.go.2.par k hkl.1 e ((fr.stat k hks).parent.trans hp)).2.2 hkl.2).2
            exact Or.inr (Or.inl ⟨k, List.mem_append_left _ (hks' ▸ hmem), hc'⟩)
          · subst hts; rw [hk] at hsk; exact absurd hsk (by decide)
  rcases hr with hr | ⟨k, hk, hc⟩ | ⟨k, hk, hc⟩
  · rw [ls.2] at hr; exact absurd hr (by decide)
  · by_cases hke : k = e
    · subst hke; exact below hc
    · exact other k hc hke (Or.inl ((List.mem_cons.mp hk).resolve_left hke))
  · by_cases hke : k = e
    · subst hke; exact below hc
    · exact other k hc hke (Or.inr hk)

/-! ### The list of the effects to visit -/

/-- The invariant of the traversal: the effects of the list exist and are in tree order, none above another, and with
  an effect the list has everything that is later in tree order below an ancestor of it. -/
structure TI (w : List Nat) (s : St V X) : Prop where
  wf : WF s
  lt : ∀ x ∈ w, x < s.next
  ord : w.Pairwise (fun a b => Left (s.effs a).path (s.effs b).path)
  sib : ∀ x ∈ w, ∀ p, Anc s p x → p ≠ x → ∀ c, Live s c → (s.effs c).parent = some p →
    Left (s.effs x).path (s.effs c).path → c ∈ w

theorem Left.irrefl {p : List Nat} (h : Left p p) : False := Prec.irrefl p h.prec

theorem Left.nil : ∀ {q : List Nat}, ¬ Left [] q
  | [], h => h
  | _ :: _, h => h

theorem Left.nil' : ∀ {q : List Nat}, ¬ Left q []
  | [], h => h
  | _ :: _, h => h

theorem Left.asymm {p q : List Nat} (h : Left p q) (h' : Left q p) : False := Prec.asymm h.prec h'.prec

theorem Left.cancel : ∀ (l : List Nat) {p q : List Nat}, Left (l ++ p) (l ++ q) → Left p q
  | [], _, _, h => h
  | _ :: l, _, _, h => h.elim (fun h => absurd h (Nat.lt_irrefl _)) (fun h => Left.cancel l h.2)

theorem Vis.ti {e : Nat} {w ks : List Nat} {s t : St V X} (h : Vis g e s ks t) (i : TI (e :: w) s) : TI (ks ++ w) t := by
  have fr := h.go.1
  have wt := h.go.2
  have wf := i.wf
  have he := i.lt e List.mem_cons_self
  have ltw : ∀ x ∈ w, x < s.next := fun x hx => i.lt x (List.mem_cons_of_mem _ hx)
  have hp : ∀ v < s.next, (t.effs v).path = (s.effs v).path := fun v hv => (fr.stat v hv).path
  have o1 := List.pairwise_cons.mp i.ord
  -- the effects of the list `w` keep the property
  have sibw : ∀ x ∈ w, ∀ p, Anc t p x → p ≠ x → ∀ c, Live t c → (t.effs c).parent = some p →
      Left (t.effs x).path (t.effs c).path → c ∈ w := by
    intro x hx p hpx hne c hc hcp hl
    have hpx := (Anc.congr wf (fun v hv => (fr.stat v hv).parent) (ltw x hx)).mp hpx
    have hcs : c < s.next := by
      refine Classical.byContradiction (fun hcs => ?_)
      obtain ⟨_, q, hq, hh⟩ := fr.new c (by omega) hc.1
      rw [hcp] at hq; obtain rfl := Option.some.inj hq
      have hps := hpx.le wf (ltw x hx)
      have := ltw x hx
      rcases hh with hh | hh
      · have hh : p = e := hh.1
        subst hh
        obtain ⟨q, hq, _⟩ := hpx.path wf (ltw x hx)
        have hl' := o1.1 x hx
        rw [hq] at hl'
        exact Left.nil (Left.cancel (s.effs p).path (p := []) (q := q) (by rw [List.append_nil]; exact hl'))
      · omega
    rw [hp x (ltw x hx), hp c hcs] at hl
    have := i.sib x (List.mem_cons_of_mem _ hx) p hpx hne c (live_mono fr hcs hc) ((fr.stat c hcs).parent.symm.trans hcp) hl
    rcases List.mem_cons.mp this with h' | h'
    · subst h'; exact (Left.asymm hl (o1.1 x hx)).elim
    · exact h'
  rcases h.ks with ⟨hks, hde, _⟩ | ⟨hks, hts, _⟩
  · -- the children of `e`
    have hle : Live s e := ⟨he, hde⟩
    have kid : ∀ c ∈ ks, c < t.next ∧ (t.effs c).parent = some e ∧ (t.effs c).path = (s.effs e).path ++ [(t.effs c).key] := by
      intro c hc
      rw [hks] at hc
      have het : e < t.next := Nat.lt_of_lt_of_le he fr.next
      obtain ⟨a, b, _⟩ := wt.kid e het c hc
      exact ⟨a, b, by rw [(wt.par c a e b).2.1, hp e he]⟩
    refine ⟨wt, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (kid x hx).1
      · exact Nat.lt_of_lt_of_le (ltw x hx) fr.next
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [hks]
        have := wt.sorted e (Nat.lt_of_lt_of_le he fr.next)
        refine (List.Pairwise.and_mem.mp this).imp (fun {a b} hh => ?_)
        rw [(kid a (hks ▸ hh.1)).2.2, (kid b (hks ▸ hh.2.1)).2.2]
        exact Left.sib _ [] [] hh.2.2
      · exact (List.Pairwise.and_mem.mp o1.2).imp (fun {a b} hh => by
          rw [hp a (ltw a hh.1), hp b (ltw b hh.2.1)]; exact hh.2.2)
      · intro a ha b hb
        rw [(kid a ha).2.2, hp b (ltw b hb)]
        have := (o1.1 b hb).app [(t.effs a).key] []
        rwa [List.append_nil] at this
    · intro x hx p hpx hne c hc hcp hl
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hxt, hxp, hxe⟩ := kid x hx
        cases hpx with
        | refl => exact absurd rfl hne
        | step hq hpq =>
          rw [hxp] at hq; obtain rfl := Option.some.inj hq
          by_cases hpe : p = e
          · subst hpe
            exact List.mem_append_left _ (hks ▸ ((wt.par c hc.1 p hcp).2.2 hc.2).2)
          · refine List.mem_append_right _ ?_
            have hpe' := (Anc.congr wf (fun v hv => (fr.stat v hv).parent) he).mp hpq
            have hps : p < s.next := Nat.lt_of_le_of_lt (hpe'.le wf he) he
            have hcs : c < s.next := by
              refine Classical.byContradiction (fun hcs => ?_)
              obtain ⟨_, q, hq, hh⟩ := fr.new c (by omega) hc.1
              rw [hcp] at hq; obtain rfl := Option.some.inj hq
              exact hh.elim (fun hh => hpe hh.1) (fun hh => by omega)
            have hcl := live_mono fr hcs hc
            have hcp' := (fr.stat c hcs).parent.symm.trans hcp
            obtain ⟨q, hq, hqn⟩ := hpe'.path wf he
            have hcP := (wf.par c hcs p hcp').2.1
            have hl' : Left (s.effs e).path (s.effs c).path := by
              rw [hxe, hq, hp c hcs, hcP, List.append_assoc] at hl
              have hl := Left.cancel _ hl
              rw [hq, hcP]
              cases q with
              | nil => exact absurd rfl (hqn hpe)
              | cons a q =>
                rcases hl with hl | hl
                · exact Left.sib _ _ _ hl
                · exact (Left.nil' hl.2).elim
            have := i.sib e List.mem_cons_self p hpe' hpe c hcl hcp' hl'
            rcases List.mem_cons.mp this with h' | h'
            · subst h'; exact (Left.irrefl hl').elim
            · exact h'
      · exact List.mem_append_right _ (sibw x hx p hpx hne c hc hcp hl)
  · subst hks; subst hts
    exact ⟨wf, ltw, o1.2, sibw⟩

end

end SvelteReactivity.Pkg07Reactivity07
