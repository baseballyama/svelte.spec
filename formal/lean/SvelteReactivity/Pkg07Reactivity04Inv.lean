/-
  Annex D.1, package 07-reactivity-04: the invariants of the machine `goB` and what each task guarantees
  (`task_ok`): the graph and the tree of effects stay well formed (req reactivity.inv.error-containment), the
  runs in progress and the enclosing rounds are restored, also when an exception propagates, and an effect
  whose last run has ended and that is not up to date with what that run read stays scheduled until it runs,
  is destroyed, or a flush drops the batch.

  Clause references: sec-runeffect, sec-updatereaction, sec-createeffect, sec-destroyeffect, sec-flushbatch,
  sec-processbatch, sec-flush, sec-invokeerrorboundary, sec-boundaryhandleerror, sec-boundaryfail.
-/
import SvelteReactivity.Pkg07Reactivity04Elem

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.Pkg07Reactivity01 (VI)
open SvelteReactivity.XSim (VR)

variable {V X R : Type}

/-- Since the log `l0`, effect `e` has been run, or a flush has dropped its batch. -/
def Seen (l0 l1 : List (BE X)) (e : Nat) : Prop := ∃ l, l1 = l0 ++ l ∧ (.run e ∈ l ∨ .dropped ∈ l)

theorem Seen.pre {l0 l1 l2 : List (BE X)} {e : Nat} (h : Seen l0 l1 e) (k : ∃ l, l2 = l1 ++ l) : Seen l0 l2 e := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h3⟩ := k
  exact ⟨l ++ l', by rw [h3, h1, List.append_assoc], h2.imp (List.mem_append_left _) (List.mem_append_left _)⟩

theorem Seen.post {l0 l1 l2 : List (BE X)} {e : Nat} (h : Seen l1 l2 e) (k : ∃ l, l1 = l0 ++ l) : Seen l0 l2 e := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h3⟩ := k
  exact ⟨l' ++ l, by rw [h1, h3, List.append_assoc], h2.imp (List.mem_append_right _) (List.mem_append_right _)⟩

section
variable [Inhabited V] [DecidableEq V] (g : BG V X R)

/-- What every task guarantees for the effects and the signals. `P` are effects whose [[Parent]] may change
  and `L` effects that may get into a list of [[Children]]. -/
structure Pg (P L : List Nat) (a : MS V X R) (la : List (BE X)) (b : MS V X R) (lb : List (BE X)) : Prop where
  good : Good g.mg b
  vi : VI b
  ti : TI g b
  vs : VerStep a.d b.d
  eff : EffMono a b
  next : a.next ≤ b.next
  rd : ∀ e, e ∉ L → RD a e → RD b e
  un : ∀ c, c < a.next → c ∉ L → Un a c → Un b c
  par : ∀ c, c < a.next → c ∉ P → c ∉ L → Un a c → parentOf b c = parentOf a c
  log : ∃ l, lb = la ++ l

/-- An effect whose last run has ended stays scheduled while it is not up to date, unless it runs, is
  destroyed, or its batch is dropped. -/
def Hl (L Y Z : List Nat) (a : MS V X R) (la : List (BE X)) (b : MS V X R) (lb : List (BE X)) : Prop :=
  ∀ e k, e ∉ L → HeldX Y e k a → HeldX Z e k b ∨ Seen la lb e

/-- What a task that ends no run and no round guarantees. -/
structure Sm (P L : List Nat) (a : MS V X R) (la : List (BE X)) (b : MS V X R) (lb : List (BE X)) : Prop where
  pg : Pg g P L a la b lb
  held : ∀ Z, Hl L Z Z a la b lb
  stk : b.stk.map sk = a.stk.map sk
  frames : b.frames = a.frames

/-- The states in which a task starts. -/
structure Bs (st : BS V X R) : Prop where
  good : Good g.mg st.m
  vi : VI st.m
  ti : TI g st.m
  stk : ∀ x ∈ st.m.stk.map Fr.e, (st.m.effs x).isSome = true
  err : st.err = none

/-- What a task requires of its arguments. -/
def Pre : T V X → BS V X R → Prop
  | .kids cs, st => ∀ c ∈ cs, c < st.m.next ∧ Un st.m c
  | .spawn (some p) _, st => (st.m.effs p).isSome = true
  | .exec _, st => st.m.stk ≠ []
  | _, _ => True

/-- What a task guarantees. -/
def Post : T V X → BS V X R → BS V X R → Prop
  | .kids cs, a, b => Sm g cs [] a.m a.log b.m b.log
  | .exec _, a, b => Pg g [] [] a.m a.log b.m b.log ∧ (∀ Z, Hl [] Z Z a.m a.log b.m b.log) ∧
      b.m.stk.map sk = (a.m.stk.map sk).tail ∧ b.m.frames = a.m.frames ∧ ∀ f fs, a.m.stk = f :: fs → RD b.m f.e
  | .run e, a, b => Pg g [] [] a.m a.log b.m b.log ∧ b.m.stk.map sk = a.m.stk.map sk ∧ b.m.frames = a.m.frames ∧
      (b.err = none → ∀ Z, Hl [] (e :: Z) Z a.m a.log b.m b.log)
  | .visits es fs, a, b => Pg g [] [] a.m a.log b.m b.log ∧ b.m.stk.map sk = a.m.stk.map sk ∧
      (b.err = none → b.m.frames = fs ∧ ∀ Z, Hl [] (es ++ Z) Z a.m a.log b.m b.log)
  | .round, a, b => Pg g [] [] a.m a.log b.m b.log ∧ b.m.stk.map sk = a.m.stk.map sk ∧
      (b.err = none → b.m.frames = a.m.frames ∧ ∀ Z, Hl [] Z Z a.m a.log b.m b.log)
  | _, a, b => Sm g [] [] a.m a.log b.m b.log

variable {g}

theorem Pg.trans {P L : List Nat} {a b c : MS V X R} {la lb lc : List (BE X)} (h : Pg g P L a la b lb) (k : Pg g P L b lb c lc) :
    Pg g P L a la c lc where
  good := k.good
  vi := k.vi
  ti := k.ti
  vs := h.vs.trans k.vs
  eff := h.eff.trans k.eff
  next := Nat.le_trans h.next k.next
  rd := fun e he hr => k.rd e he (h.rd e he hr)
  un := fun x hx hl hu => k.un x (Nat.lt_of_lt_of_le hx h.next) hl (h.un x hx hl hu)
  par := fun x hx hp hl hu => (k.par x (Nat.lt_of_lt_of_le hx h.next) hp hl (h.un x hx hl hu)).trans (h.par x hx hp hl hu)
  log := by
    obtain ⟨l, h1⟩ := h.log; obtain ⟨l', h2⟩ := k.log
    exact ⟨l ++ l', by rw [h2, h1, List.append_assoc]⟩

/-- The effects of `P` are children at the start, and those of `L` are created later. -/
theorem Pg.drop {P L : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Pg g P L a la b lb)
    (hp : ∀ c ∈ P, ¬ Un a c) (hl : ∀ c ∈ L, a.next ≤ c) (ha : Good g.mg a) : Pg g [] [] a la b lb :=
  { h with
    rd := fun e _ hr => h.rd e (fun he => by
      obtain ⟨r, h1, _⟩ := hr; have := ha.2.1 e (by simp [h1]); have := hl e he; omega) hr
    un := fun c hc _ hu => h.un c hc (fun he => by have := hl c he; omega) hu
    par := fun c hc _ _ hu => h.par c hc (fun he => hp c he hu) (fun he => by have := hl c he; omega) hu }

theorem Pg.weaken {P L P' L' : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Pg g P L a la b lb)
    (hp : ∀ c ∈ P, c ∈ P') (hl : ∀ c ∈ L, c ∈ L') : Pg g P' L' a la b lb :=
  { h with
    rd := fun e he => h.rd e (fun h' => he (hl e h'))
    un := fun c hc he => h.un c hc (fun h' => he (hl c h'))
    par := fun c hc h1 h2 => h.par c hc (fun h' => h1 (hp c h')) (fun h' => h2 (hl c h')) }

theorem Hl.trans {L Y Z W : List Nat} {a b c : MS V X R} {la lb lc : List (BE X)} (h : Hl L Y Z a la b lb) (k' : Hl L Z W b lb c lc)
    (h1 : ∃ l, lb = la ++ l) (h2 : ∃ l, lc = lb ++ l) : Hl L Y W a la c lc := by
  intro e deps he hh
  rcases h e deps he hh with h' | h'
  · rcases k' e deps he h' with h' | h'
    · exact .inl h'
    · exact .inr (h'.post h1)
  · exact .inr (h'.pre h2)

theorem HeldX.lt {Z : List Nat} {e : Nat} {k : Key V X} {m : MS V X R} (h : HeldX Z e k m) (hs : Good g.mg m) : e < m.next := by
  obtain ⟨r, h1, _⟩ := h; exact hs.2.1 e (by simp [h1])

theorem Hl.drop {L Y Z : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Hl L Y Z a la b lb) (hl : ∀ c ∈ L, a.next ≤ c) (ha : Good g.mg a) :
    Hl [] Y Z a la b lb := fun e deps _ hh => h e deps (fun he => by have := hl e he; have := hh.lt (g := g) ha; omega) hh

theorem Hl.weaken {L L' Y Z : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Hl L Y Z a la b lb) (hl : ∀ c ∈ L, c ∈ L') :
    Hl L' Y Z a la b lb := fun e deps he hh => h e deps (fun h' => he (hl e h')) hh

theorem Sm.trans {P L : List Nat} {a b c : MS V X R} {la lb lc : List (BE X)} (h : Sm g P L a la b lb) (k : Sm g P L b lb c lc) :
    Sm g P L a la c lc :=
  ⟨h.pg.trans k.pg, fun Z => (h.held Z).trans (k.held Z) h.pg.log k.pg.log, k.stk.trans h.stk, k.frames.trans h.frames⟩

theorem Sm.drop {P L : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Sm g P L a la b lb)
    (hp : ∀ c ∈ P, ¬ Un a c) (hl : ∀ c ∈ L, a.next ≤ c) (ha : Good g.mg a) : Sm g [] [] a la b lb :=
  ⟨h.pg.drop hp hl ha, fun Z => (h.held Z).drop hl ha, h.stk, h.frames⟩

theorem Sm.weaken {P L P' L' : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Sm g P L a la b lb)
    (hp : ∀ c ∈ P, c ∈ P') (hl : ∀ c ∈ L, c ∈ L') : Sm g P' L' a la b lb :=
  ⟨h.pg.weaken hp hl, fun Z => (h.held Z).weaken hl, h.stk, h.frames⟩

theorem heldX_same {a b : MS V X R} {Y Z : List Nat} {e : Nat} {k : Key V X} (he : b.effs = a.effs) (hd : b.d = a.d)
    (hr : a.running e = false → b.running e = false) (hp : e ∈ a.sched ∨ e ∈ Y → e ∈ b.sched ∨ e ∈ Z)
    (h : HeldX Y e k a) : HeldX Z e k b := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨r, by rw [he]; exact h1, h2.imp id (fun ⟨h3, h5, h6⟩ => ⟨h3, hr h5, fun h7 => hp (h6 ?_)⟩)⟩
  unfold MS.dirtyB at h7 ⊢; rw [he, hd] at h7; exact h7

variable (hg : g.x.Acyclic)
include hg

theorem Pg.of_em {P L : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Em g P L a b) (hv : VI a) (ht : TI g a)
    (hl : ∃ l, lb = la ++ l) : Pg g P L a la b lb where
  good := h.keep.good
  vi := h.vi hv
  ti := h.ti ht
  vs := h.vs
  eff := h.keep.effs
  next := Nat.le_of_eq h.keep.next.symm
  rd := fun _ _ hr => h.rd hr
  un := fun c _ hl hu => h.un ht c hl hu
  par := fun c _ hp _ _ => h.par ht c hp
  log := hl

theorem Sm.of_em {P L : List Nat} {a b : MS V X R} {la lb : List (BE X)} (h : Em g P L a b) (hv : VI a) (ht : TI g a)
    (hs : b.stk.map sk = a.stk.map sk) (hl : ∃ l, lb = la ++ l) : Sm g P L a la b lb :=
  ⟨Pg.of_em hg h hv ht hl, fun _ _ _ _ hh => .inl (h.held hh), hs, h.keep.frames⟩

/-- A step that changes only the schedule, the rounds, the counter and the events. -/
theorem Pg.same {a b : MS V X R} {la lb : List (BE X)} (hs : Good g.mg a) (hv : VI a) (ht : TI g a) (hd : b.d = a.d)
    (he : b.effs = a.effs) (hn : b.next = a.next) (hk : b.stk = a.stk) (hw : b.bws = a.bws) (hb : b.bid = a.bid)
    (hl : ∃ l, lb = la ++ l) : Pg g [] [] a la b lb where
  good := ⟨by rw [hd]; exact hs.1, by rw [he, hn]; exact hs.2.1, by rw [hw, hb]; exact hs.2.2.1, by rw [he]; exact hs.2.2.2⟩
  vi := by unfold VI; rw [he, hd, hk]; exact hv
  ti := ⟨by rw [he]; exact ht.lt, by rw [he]; exact ht.kid⟩
  vs := by rw [hd]; exact ver_self hg hs
  eff := fun e r hr => ⟨r, by rw [he]; exact hr, rfl, id⟩
  next := Nat.le_of_eq hn.symm
  rd := fun e _ hr => by unfold RD; rw [he]; exact hr
  un := fun c _ _ hu => by unfold Un; rw [he]; exact hu
  par := fun c _ _ _ _ => by unfold parentOf; rw [he]
  log := hl

/-- A step that replaces the record of an effect, for example at the end of a run. -/
theorem Pg.oset {L : List Nat} {a b : MS V X R} {la lb : List (BE X)} (hs : Good g.mg a) (hv : VI a) (ht : TI g a) (hd : b.d = a.d)
    {e : Nat} {r r' : ER V X} (hr : a.effs e = some r) (he : b.effs = oset a.effs e r') (hn : b.next = a.next)
    (hw : b.bws = a.bws) (hb : b.bid = a.bid) (h1 : r'.t = r.t) (h2 : r'.dead = r.dead) (h3 : r'.parent = r.parent)
    (h4 : r'.kids = r.kids) (h5 : r.ran = true → r'.ran = true ∨ (e ∈ L ∧ Un a e)) (h6 : VR a.d r'.deps)
    (h7 : ∀ f ∈ b.stk, VR a.d f.acc) (hl : ∃ l, lb = la ++ l) : Pg g [] L a la b lb := by
  have hee : b.effs e = some r' := by rw [he]; simp [XM.oset]
  have hne : ∀ x, x ≠ e → b.effs x = a.effs x := fun x hx => by rw [he]; simp [XM.oset, hx]
  refine ⟨⟨by rw [hd]; exact hs.1, fun x hx => ?_, by rw [hw, hb]; exact hs.2.2.1, fun h => by cases h⟩, ⟨fun x q hq => ?_, by rw [hd]; exact h7⟩,
    ⟨fun c rc p hc hp => ?_, fun p q c hq hc => ?_⟩, by rw [hd]; exact ver_self hg hs, fun x q hq => ?_, Nat.le_of_eq hn.symm,
    fun x hx ⟨q, hq, hq2⟩ => ?_, fun c _ _ hu p q hq => ?_, fun c _ _ _ _ => ?_, hl⟩
  · rw [hn]; by_cases h : x = e
    · subst h; exact hs.2.1 x (by simp [hr])
    · rw [hne x h] at hx; exact hs.2.1 x hx
  · rw [hd]; by_cases h : x = e
    · subst h; rw [hee] at hq; cases hq; exact h6
    · rw [hne x h] at hq; exact hv.1 x q hq
  · have key : (b.effs p).isSome = (a.effs p).isSome := by
      by_cases h : p = e
      · subst h; rw [hee, hr]; rfl
      · rw [hne p h]
    rw [key]
    by_cases h : c = e
    · subst h; rw [hee] at hc; cases hc; exact ht.lt c r p hr (h3 ▸ hp)
    · rw [hne c h] at hc; exact ht.lt c rc p hc hp
  · have : ∃ q', a.effs p = some q' ∧ c ∈ q'.kids := by
      by_cases h : p = e
      · subst h; rw [hee] at hq; cases hq; exact ⟨r, hr, h4 ▸ hc⟩
      · rw [hne p h] at hq; exact ⟨q, hq, hc⟩
    obtain ⟨q', h8, h9⟩ := this
    obtain ⟨rc, k1, k2, k3⟩ := ht.kid p q' c h8 h9
    by_cases h : c = e
    · subst h; rw [hr] at k1; cases k1
      refine ⟨r', hee, h3.trans k2, ?_⟩
      rcases k3 with k3 | k3 | k3
      · rcases h5 k3 with h5 | ⟨_, h5⟩
        · exact .inl h5
        · exact absurd h9 (h5 p q' h8)
      · exact .inr (.inl (h2.trans k3))
      · exact .inr (.inr (by rw [h1]; exact k3))
    · exact ⟨rc, by rw [hne c h]; exact k1, k2, k3⟩
  · by_cases h : x = e
    · subst h; rw [hr] at hq; cases hq; exact ⟨r', hee, h1, fun k => h2.trans k⟩
    · exact ⟨q, by rw [hne x h]; exact hq, rfl, id⟩
  · by_cases h : x = e
    · subst h; rw [hr] at hq; cases hq
      refine ⟨r', hee, ?_⟩
      rcases hq2 with k | k
      · rcases h5 k with h5 | ⟨h5, _⟩
        · exact .inl h5
        · exact absurd h5 hx
      · exact .inr (h2.trans k)
    · exact ⟨q, by rw [hne x h]; exact hq, hq2⟩
  · by_cases h : p = e
    · subst h; rw [hee] at hq; cases hq; rw [h4]; exact hu p r hr
    · rw [hne p h] at hq; exact hu p q hq
  · unfold parentOf
    by_cases h : c = e
    · subst h; rw [hee, hr]; exact h3
    · rw [hne c h]

omit hg in
theorem heldX_oset {a b : MS V X R} {Y Z : List Nat} {e x : Nat} {r' : ER V X} {k : Key V X} (hd : b.d = a.d)
    (he : b.effs = oset a.effs e r') (hx : x ≠ e) (hr : a.running x = false → b.running x = false)
    (hp : x ∈ a.sched ∨ x ∈ Y → x ∈ b.sched ∨ x ∈ Z) (h : HeldX Y x k a) : HeldX Z x k b := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨r, by rw [he]; simp [oset, hx, h1], h2.imp id (fun ⟨h3, h5, h6⟩ => ⟨h3, hr h5, fun h7 => hp (h6 ?_)⟩)⟩
  rw [← dirtyB_oset_ne (st := a) (st' := b) he hd hx]; exact h7

omit hg in
theorem running_sub {a b : MS V X R} (h : ∀ y ∈ b.stk.map Fr.e, y ∈ a.stk.map Fr.e) (x : Nat) (ha : a.running x = false) : b.running x = false := by
  unfold MS.running at ha ⊢
  simp only [List.any_eq_false, decide_eq_true_eq] at ha ⊢
  intro f hf he
  obtain ⟨f', h1, h2⟩ := List.mem_map.mp (h f.e (List.mem_map_of_mem hf))
  exact ha f' h1 (h2.trans he)

omit hg in
theorem Bs.of {st s : BS V X R} {P L : List Nat} (hb : Bs g st) (h : Pg g P L st.m st.log s.m s.log)
    (hk : ∀ x ∈ s.m.stk.map Fr.e, x ∈ st.m.stk.map Fr.e) (he : s.err = none) : Bs g s :=
  ⟨h.good, h.vi, h.ti, fun x hx => by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb.stk x (hk x hx))
    obtain ⟨r', h1, _⟩ := h.eff x r hr
    simp [h1], he⟩

omit hg in
theorem Sm.bs {st s : BS V X R} {P L : List Nat} (h : Sm g P L st.m st.log s.m s.log) (hb : Bs g st) (he : s.err = none) : Bs g s :=
  Bs.of hb h.pg (fun x hx => by rw [sk_e h.stk] at hx; exact hx) he

/-! ### The operations that start and end a run -/

omit hg in
theorem clearKids_un {m : MS V X R} (ht : TI g m) (e c : Nat) (hc : c ∈ kidsOf m e) : Un (clearKids e m) c ∧ ¬ Un m c := by
  unfold kidsOf at hc
  cases h : m.effs e with
  | none => rw [h] at hc; cases hc
  | some r =>
    rw [h] at hc
    refine ⟨fun p q hq hcq => ?_, fun hu => hu e r h hc⟩
    unfold clearKids at hq; rw [h] at hq; simp only [oset] at hq
    split at hq
    · cases hq; cases hcq
    · rename_i hp
      obtain ⟨rc, h1, h2, _⟩ := ht.kid p q c hq hcq
      obtain ⟨rc', h3, h4, _⟩ := ht.kid e r c h hc
      rw [h1] at h3; cases h3; rw [h2] at h4; cases h4; exact hp rfl

omit hg in
theorem kidsOf_lt {m : MS V X R} (hs : Good g.mg m) (ht : TI g m) {e c : Nat} (hc : c ∈ kidsOf m e) : c < m.next := by
  unfold kidsOf at hc
  cases h : m.effs e with
  | none => rw [h] at hc; cases hc
  | some r =>
    rw [h] at hc; obtain ⟨rc, h1, _⟩ := ht.kid e r c h hc; exact hs.2.1 c (by simp [h1])

/-- Steps 5 and 6 of sec-runeffect, steps 1 to 5 of sec-updatereaction. -/
theorem startRun_pg {m : MS V X R} (hs : Good g.mg m) (hv : VI m) (ht : TI g m) {e : Nat} {r : ER V X} (hr : m.effs e = some r)
    (la : List (BE X)) :
    Pg g [] [] m la (startRun g.mg e m) (la ++ [.run e]) ∧ (startRun g.mg e m).frames = m.frames ∧
    (startRun g.mg e m).stk.map sk = (e, []) :: m.stk.map sk ∧
    (∀ Y Z, (∀ x ∈ Y, x = e ∨ x ∈ Z) → Hl [] Y Z m la (startRun g.mg e m) (la ++ [.run e])) := by
  have k := abortE_em hg hs .rerun e
  have k2 := abortE_sk (g := g) .rerun e m
  have hp := Pg.of_em hg (la := la) (lb := la) k hv ht ⟨[], by simp⟩
  obtain ⟨r1, h1, _⟩ := k.rc e r hr
  generalize hm : abortE g.mg .rerun e m = m1 at k k2 hp h1
  have hf : startRun g.mg e m =
      { m1 with
        effs := oset m1.effs e { r1 with forced := false, runs := r1.runs + 1 }
        stk := ⟨e, [], [], false⟩ :: m1.stk
        ev := m1.ev ++ [MEv.start e r1.runs] } := by
    unfold startRun; rw [hm]; simp only [h1]
  rw [hf]
  refine ⟨hp.trans (Pg.oset hg hp.good hp.vi hp.ti rfl h1 rfl rfl rfl rfl rfl rfl rfl rfl (fun h => .inl h) (hp.vi.1 e r1 h1) ?_ ⟨_, rfl⟩),
    k.keep.frames, by simp [k2, sk], fun Y Z hYZ => ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with hf | hf
    · subst hf; exact fun _ h => by cases h
    · exact hp.vi.2 f hf
  · intro x deps _ hh
    by_cases hx : x = e
    · subst hx; exact .inr ⟨[.run x], rfl, .inl (by simp)⟩
    · refine .inl (heldX_oset (a := m1) rfl rfl hx (fun h => ?_) (fun h => h.imp id (fun h => (hYZ x h).resolve_left hx)) (k.held hh))
      unfold MS.running at h ⊢; simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨fun h' => hx h'.symm, h⟩

/-- The end of a run that completes normally (step 7 of sec-updatereaction). -/
theorem commitRun_pg {m : MS V X R} (hs : Good g.mg m) (hv : VI m) (ht : TI g m) {f : Fr V X} {fs : List (Fr V X)} (hk : m.stk = f :: fs)
    {r : ER V X} (hr : m.effs f.e = some r) (td : Option (List (Nat × V))) (htd : r.dead = true → td = none) (la : List (BE X)) :
    Pg g [] [] m la (commitRun g.mg td m) la ∧ (commitRun g.mg td m).frames = m.frames ∧
    (commitRun g.mg td m).stk.map sk = fs.map sk ∧ (∀ Z, Hl [] Z Z m la (commitRun g.mg td m) la) ∧ RD (commitRun g.mg td m) f.e := by
  have hsub : ∀ y ∈ (passW g.mg f m fs).map Fr.e, y ∈ m.stk.map Fr.e := fun y hy => by
    rw [sk_e (passW_sk (g := g) f m fs)] at hy; rw [hk]; exact List.mem_cons_of_mem _ hy
  have hvi : ∀ f' ∈ passW g.mg f m fs, VR m.d f'.acc := fun f' hf' => by
    have : f'.acc ∈ (passW g.mg f m fs).map Fr.acc := List.mem_map_of_mem hf'
    rw [sk_acc (passW_sk (g := g) f m fs)] at this
    obtain ⟨f0, h0, h1⟩ := List.mem_map.mp this
    rw [← h1]; exact hv.2 f0 (by rw [hk]; exact List.mem_cons_of_mem _ h0)
  unfold commitRun
  rw [hk]; simp only [hr]
  by_cases hd : r.dead = true
  · rw [htd hd, ite_eq_left hd]
    dsimp only
    refine ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, ⟨hv.1, hvi⟩, ⟨ht.lt, ht.kid⟩, ver_self hg hs, EffMono.refl m, Nat.le_refl _, fun _ _ h => h, fun _ _ _ h => h,
      fun _ _ _ _ _ => rfl, ⟨[], by simp⟩⟩, rfl, passW_sk f m fs, fun Z x deps _ hh => .inl (heldX_same (a := m) rfl rfl (running_sub hsub x) id hh),
      ⟨r, hr, .inr hd⟩⟩
  · rw [ite_eq_right hd]
    have base : ∀ sc : List Nat, (∀ x ∈ m.sched, x ∈ sc) →
        let S : MS V X R := { m with
          stk := passW g.mg f m fs, held := m.held.filter (fun x => x ≠ f.e), sched := sc,
          effs := oset m.effs f.e { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) },
          ev := m.ev ++ [MEv.stop f.e td.isSome f.rq] }
        Pg g [] [] m la S la ∧ S.frames = m.frames ∧ S.stk.map sk = fs.map sk ∧ (∀ Z, Hl [] Z Z m la S la) ∧ RD S f.e := by
      intro sc hsc S
      refine ⟨Pg.oset hg (a := m) (b := S) hs hv ht rfl hr rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => .inl rfl)
        (hv.2 f (by rw [hk]; exact List.mem_cons_self)) hvi ⟨[], by simp⟩, rfl, passW_sk f m fs, fun Z x deps _ hh => ?_, ⟨{ r with deps := f.acc, ran := true, td := td, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) }, by simp [S, oset], .inl rfl⟩⟩
      by_cases hx : x = f.e
      · subst hx
        obtain ⟨q, h1, h2⟩ := hh
        rw [hr] at h1; cases h1
        rcases h2 with h2 | ⟨_, h2, _⟩
        · exact absurd h2 hd
        · unfold MS.running at h2; rw [hk] at h2; simp at h2
      · exact .inl (heldX_oset (a := m) (b := S) rfl rfl hx (running_sub hsub x) (fun h => h.imp (hsc x) id) hh)
    split
    · obtain ⟨l, h, _⟩ := schedule_eq ({ m with
          stk := passW g.mg f m fs, held := m.held.filter (fun x => x ≠ f.e),
          effs := oset m.effs f.e { r with deps := f.acc, ran := true, td := td, req := f.rq, forced := f.ws.any (fun i => f.acc.any (fun d => decide (d.sig = .src i))) },
          ev := m.ev ++ [MEv.stop f.e td.isSome f.rq] } : MS V X R) f.e
      rw [h]; exact base (m.sched ++ l) (fun x hx => List.mem_append_left _ hx)
    · exact base m.sched (fun x hx => hx)

/-- The end of a run that throws (step 8 of sec-updatereaction). The dependencies of the effect are the reads
  that the run made before it threw (req reactivity.inv.error-containment). -/
theorem popRun_pg {m : MS V X R} (hs : Good g.mg m) (hv : VI m) (ht : TI g m) {f : Fr V X} {fs : List (Fr V X)} (hk : m.stk = f :: fs)
    {r : ER V X} (hr : m.effs f.e = some r) (la : List (BE X)) :
    Pg g [] [] m la (popRun m) la ∧ (popRun m).frames = m.frames ∧ (popRun m).stk = fs ∧ (popRun m).sched = m.sched ∧ (popRun m).d = m.d ∧
    (∀ Z, Hl [] Z Z m la (popRun m) la) ∧
    (∃ r', (popRun m).effs f.e = some r' ∧ r'.dead = r.dead ∧ (r.dead = false → r'.ran = true ∧ r'.deps = f.acc) ∧ r'.t = r.t ∧ r'.parent = r.parent ∧ r'.kids = r.kids) ∧
    (∀ x, x ≠ f.e → (popRun m).effs x = m.effs x) := by
  have hsub : ∀ y ∈ fs.map Fr.e, y ∈ m.stk.map Fr.e := fun y hy => by rw [hk]; exact List.mem_cons_of_mem _ hy
  have hvi : ∀ f' ∈ fs, VR m.d f'.acc := fun f' hf' => hv.2 f' (by rw [hk]; exact List.mem_cons_of_mem _ hf')
  by_cases hd : r.dead = true
  · have hf : popRun m = { m with stk := fs, exc := false, ev := m.ev ++ [MEv.stop f.e false f.rq] } := by
      unfold popRun abruptRun; rw [hk]; simp only [hr, hd, ↓reduceIte]
    rw [hf]
    exact ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, ⟨hv.1, hvi⟩, ⟨ht.lt, ht.kid⟩, ver_self hg hs, EffMono.refl m, Nat.le_refl _, fun _ _ h => h, fun _ _ _ h => h,
      fun _ _ _ _ _ => rfl, ⟨[], by simp⟩⟩, rfl, rfl, rfl, rfl, fun Z x deps _ hh => .inl (heldX_same (a := m) rfl rfl (running_sub hsub x) id hh),
      ⟨r, hr, rfl, fun h => absurd h (by simp [hd]), rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  · have hf : popRun m =
        { m with
          stk := fs
          exc := false
          ev := m.ev ++ [MEv.stop f.e false f.rq]
          effs := oset m.effs f.e { r with deps := f.acc, ran := true, req := f.rq } } := by
      unfold popRun abruptRun; rw [hk]; simp only [hr, hd, Bool.false_eq_true, ↓reduceIte]
    rw [hf]
    refine ⟨Pg.oset hg (a := m) hs hv ht rfl hr rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => .inl rfl)
        (hv.2 f (by rw [hk]; exact List.mem_cons_self)) hvi ⟨[], by simp⟩, rfl, rfl, rfl, rfl, fun Z x deps _ hh => ?_,
        ⟨{ r with deps := f.acc, ran := true, req := f.rq }, by simp [oset], rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, fun x hx => by simp [oset, hx]⟩
    by_cases hx : x = f.e
    · subst hx
      obtain ⟨q, h1, h2⟩ := hh
      rw [hr] at h1; cases h1
      rcases h2 with h2 | ⟨_, h2, _⟩
      · exact absurd h2 hd
      · unfold MS.running at h2; rw [hk] at h2; simp at h2
    · exact .inl (heldX_oset (a := m) rfl rfl hx (running_sub hsub x) id hh)

/-- Steps 1 and 2 of sec-createeffect. -/
theorem createP_pg {m : MS V X R} (hs : Good g.mg m) (hv : VI m) (ht : TI g m) (par : Option Nat) (t : Nat)
    (hp : ∀ p, par = some p → (m.effs p).isSome = true) (la : List (BE X)) :
    Pg g [] [] m la (createP par t m) la ∧ (∀ Z, Hl [] Z Z m la (createP par t m) la) ∧
      Un (createP par t m) m.next ∧ m.next < (createP par t m).next ∧
      (createP par t m).effs m.next = some ⟨t, par, [], [], false, false, false, none, 0, false⟩ := by
  have hlt : ∀ x r, m.effs x = some r → x ≠ m.next := fun x r h he => by have := hs.2.1 x (by simp [h]); omega
  have hold : ∀ x r, m.effs x = some r → (createP par t m).effs x = some r := fun x r h => by simp [createP, oset, hlt x r h, h]
  have hnew : (createP par t m).effs m.next = some ⟨t, par, [], [], false, false, false, none, 0, false⟩ := by simp [createP, oset]
  have hne : ∀ x, x ≠ m.next → (createP par t m).effs x = m.effs x := fun x hx => by simp [createP, oset, hx]
  refine ⟨⟨⟨hs.1, fun x hx => ?_, hs.2.2.1, fun h => by cases h⟩, ⟨fun x q hq => ?_, hv.2⟩, ⟨fun c rc p hc hp' => ?_, fun p q c hq hc => ?_⟩,
    ver_self hg hs, fun x q hq => ⟨q, hold x q hq, rfl, id⟩, Nat.le_succ _, fun x _ ⟨q, hq, h⟩ => ⟨q, hold x q hq, h⟩,
    fun c _ _ hu p q hq => ?_, fun c hc _ _ _ => ?_, ⟨[], by simp⟩⟩, fun Z x deps _ hh => .inl ?_, fun p q hq hc => ?_, Nat.lt_succ_self _, hnew⟩
  · show x < m.next + 1
    by_cases h : x = m.next
    · omega
    · rw [hne x h] at hx; have := hs.2.1 x hx; omega
  · by_cases h : x = m.next
    · subst h; rw [hnew] at hq; cases hq; exact fun _ h => by cases h
    · rw [hne x h] at hq; exact hv.1 x q hq
  · have key : ∀ q, (m.effs q).isSome = true → ((createP par t m).effs q).isSome = true := fun q hq => by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hq; simp [hold q r hr]
    by_cases h : c = m.next
    · subst h; rw [hnew] at hc; cases hc
      exact ⟨hs.2.1 p (hp p hp'), key p (hp p hp')⟩
    · rw [hne c h] at hc; obtain ⟨h1, h2⟩ := ht.lt c rc p hc hp'; exact ⟨h1, key p h2⟩
  · by_cases h : p = m.next
    · subst h; rw [hnew] at hq; cases hq; cases hc
    · rw [hne p h] at hq; obtain ⟨rc, h1, h2⟩ := ht.kid p q c hq hc; exact ⟨rc, hold c rc h1, h2⟩
  · by_cases h : p = m.next
    · subst h; rw [hnew] at hq; cases hq; exact fun h => by cases h
    · rw [hne p h] at hq; exact hu p q hq
  · unfold parentOf; rw [hne c (by omega)]
  · obtain ⟨r, h1, h2⟩ := hh
    refine ⟨r, hold x r h1, h2.imp id (fun ⟨h3, h5, h6⟩ => ⟨h3, h5, fun h7 => h6 ?_⟩)⟩
    unfold MS.dirtyB at h7 ⊢; rw [hold x r h1] at h7; rw [h1]; exact h7
  · by_cases h : p = m.next
    · subst h; rw [hnew] at hq; cases hq; cases hc
    · rw [hne p h] at hq; obtain ⟨rc, h1, _⟩ := ht.kid p q _ hq hc; exact hlt _ rc h1 rfl

/-- [[HasRun]] of a new boundary. -/
theorem setRan_sm {m : MS V X R} (hs : Good g.mg m) (hv : VI m) (ht : TI g m) (c : Nat) (hu : Un m c) (b : Bool) (la : List (BE X)) :
    Sm g [] [c] m la (setRan c b m) la := by
  unfold setRan
  cases h : m.effs c with
  | none => exact Sm.of_em hg ((Em.refl hg hs).weaken (fun _ h => h) (fun _ h => by cases h)) hv ht rfl ⟨[], by simp⟩
  | some r =>
    dsimp only
    refine ⟨Pg.oset hg hs hv ht rfl h rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => .inr ⟨by simp, hu⟩) (hv.1 c r h) hv.2 ⟨[], by simp⟩,
      fun Z x deps hx hh => .inl ?_, rfl, rfl⟩
    exact heldX_oset (a := m) rfl rfl (by simpa using hx) id id hh

end

end SvelteReactivity.Pkg07Reactivity04
