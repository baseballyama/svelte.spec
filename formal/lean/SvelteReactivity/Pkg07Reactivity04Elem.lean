/-
  Annex D.1, package 07-reactivity-04: what the elementary operations of the machine `goB` change.
  `Em` is a step that starts and ends no run, `HeldX` says of an effect whose last run recorded the
  dependencies `deps` that it is destroyed, or waits for a visit, or is up to date, and `TI` relates
  [[Parent]] and [[Children]].

  Clause references: sec-reactivity-effect-records, sec-runeffect, sec-updatereaction, sec-createeffect,
  sec-destroyeffect.
-/
import SvelteReactivity.Pkg07Reactivity04Base
import SvelteReactivity.Pkg07Reactivity01Values
import SvelteReactivity.Pkg07Reactivity03Base

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.Pkg07Reactivity01 (VI VS wr_vs wrList_vs drainD_vs readE_vi asgE_vs isDirtyE_vs abortE_vs teardownE_vs)
open SvelteReactivity.Pkg07Reactivity03 (Q wr_q wrList_q drainD_q readE_q asgE_q isDirtyE_q schedule_q ensureBatch_q abortE_form teardownE_form)
open SvelteReactivity.XSim (get_vs)

variable {V X R : Type}

/-- The effect is in the [[Children]] of no effect. -/
def Un (m : MS V X R) (c : Nat) : Prop := ∀ p r, m.effs p = some r → c ∉ r.kids

/-- The run of `e` in progress is over, or `e` is destroyed. -/
def RD (m : MS V X R) (e : Nat) : Prop := ∃ r, m.effs e = some r ∧ (r.ran = true ∨ r.dead = true)

/-- [[Parent]] and [[Children]] (sec-reactivity-effect-records): a parent exists and is older than its child;
  the [[Parent]] of a child is the effect that has it in [[Children]]; and a child has completed its first
  run or is a user effect, or is destroyed (step 6.a of sec-createeffect). -/
structure TI (g : BG V X R) (m : MS V X R) : Prop where
  lt : ∀ c rc p, m.effs c = some rc → rc.parent = some p → p < c ∧ (m.effs p).isSome = true
  kid : ∀ p r c, m.effs p = some r → c ∈ r.kids → ∃ rc, m.effs c = some rc ∧ rc.parent = some p ∧
    (rc.ran = true ∨ rc.dead = true ∨ g.kind rc.t = .user)

/-- The effect and the reads of a run in progress. -/
def sk (f : Fr V X) : Nat × List (Dep (Except X V)) := (f.e, f.acc)

theorem sk_e {l l' : List (Fr V X)} (h : l'.map sk = l.map sk) : l'.map Fr.e = l.map Fr.e := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def, sk] using this

theorem sk_acc {l l' : List (Fr V X)} (h : l'.map sk = l.map sk) : l'.map Fr.acc = l.map Fr.acc := by
  have := congrArg (List.map Prod.snd) h
  simpa [List.map_map, Function.comp_def, sk] using this

section
variable [Inhabited V] [DecidableEq V]

/-- What the last run of an effect has left for IsDirty: its dependencies with their versions, whether a run
  has ended, and whether it invalidated itself. -/
abbrev Key (V X : Type) := List (Dep (Except X V)) × Bool × Bool

/-- `Key` of a record. -/
def keyOf (r : ER V X) : Key V X := (r.deps, r.ran, r.forced)

/-- Effect `e` has not run since its record had the key `k`, and `e` is not running; if it is not up to date
  it is scheduled or in `Z` (the effects that enclosing visits have not reached). Or `e` is destroyed. -/
def HeldX (Z : List Nat) (e : Nat) (k : Key V X) (m : MS V X R) : Prop :=
  ∃ r, m.effs e = some r ∧ (r.dead = true ∨ (keyOf r = k ∧ m.running e = false ∧
    (m.dirtyB e = true → e ∈ m.sched ∨ e ∈ Z)))

variable (g : BG V X R)

/-- A step that starts and ends no run: the [[Parent]] changes only for the effects of `P`, and only those of
  `L` get into a list of [[Children]]. -/
structure Em (P L : List Nat) (a b : MS V X R) : Prop where
  keep : Keep g.mg a b
  vs : VerStep a.d b.d
  vi : VI a → VI b
  rc : ∀ e r, a.effs e = some r → ∃ r', b.effs e = some r' ∧ keyOf r' = keyOf r ∧ r'.t = r.t
  back : ∀ e, a.effs e = none → b.effs e = none
  ti : TI g a → TI g b
  un : TI g a → ∀ c, c ∉ L → Un a c → Un b c
  par : TI g a → ∀ c, c ∉ P → parentOf b c = parentOf a c

variable {g}

theorem Em.trans {P L : List Nat} {a b c : MS V X R} (h : Em g P L a b) (k : Em g P L b c) : Em g P L a c where
  keep := h.keep.trans g.mg k.keep
  vs := h.vs.trans k.vs
  vi := fun x => k.vi (h.vi x)
  rc := fun e r hr => by
    obtain ⟨r1, h1, d1, t1⟩ := h.rc e r hr
    obtain ⟨r2, h2, d2, t2⟩ := k.rc e r1 h1
    exact ⟨r2, h2, d2.trans d1, t2.trans t1⟩
  back := fun e h1 => k.back e (h.back e h1)
  ti := fun x => k.ti (h.ti x)
  un := fun x c hc hu => k.un (h.ti x) c hc (h.un x c hc hu)
  par := fun x c hc => (k.par (h.ti x) c hc).trans (h.par x c hc)

theorem Em.weaken {P L P' L' : List Nat} {a b : MS V X R} (h : Em g P L a b) (hp : ∀ x ∈ P, x ∈ P') (hl : ∀ x ∈ L, x ∈ L') :
    Em g P' L' a b :=
  { h with un := fun x c hc => h.un x c (fun h' => hc (hl c h')), par := fun x c hc => h.par x c (fun h' => hc (hp c h')) }

theorem Em.rd {P L : List Nat} {a b : MS V X R} (h : Em g P L a b) {e : Nat} (hr : RD a e) : RD b e := by
  obtain ⟨r, h1, h2⟩ := hr
  obtain ⟨r', h3, h4, _⟩ := h.rc e r h1
  have h4 : r'.ran = r.ran := congrArg (·.2.1) h4
  obtain ⟨r'', h5, _, h6⟩ := h.keep.effs e r h1
  rw [h3] at h5; cases h5
  exact ⟨r', h3, h2.imp (fun x => h4.trans x) h6⟩

theorem Em.held {P L : List Nat} {a b : MS V X R} (h : Em g P L a b) {Z : List Nat} {e : Nat} {k : Key V X}
    (hh : HeldX Z e k a) : HeldX Z e k b := by
  obtain ⟨r, h1, h2⟩ := hh
  obtain ⟨r', h3, d3, _⟩ := h.rc e r h1
  obtain ⟨r'', h5, _, h6⟩ := h.keep.effs e r h1
  rw [h3] at h5; cases h5
  refine ⟨r', h3, ?_⟩
  cases hd : r'.dead with
  | true => exact .inl rfl
  | false =>
    rcases h2 with h2 | ⟨d2, u2, p2⟩
    · rw [h6 h2] at hd; cases hd
    · have hu : b.running e = false := by rw [running_of_stk h.keep.stk]; exact u2
      refine .inr ⟨d3.trans d2, hu, fun hy => ?_⟩
      have hl : b.live e = true := by unfold MS.live; rw [h3]; simp [hd]
      rcases h.keep.dirty e hl hu hy with h' | h'
      · exact (p2 h').imp (h.keep.sched e) id
      · exact .inl h'

/-- A step that keeps the effects. -/
theorem em_data {a b : MS V X R} (hk : Keep g.mg a b) (hv : VerStep a.d b.d) (hi : VI a → VI b) (he : b.effs = a.effs) :
    Em g [] [] a b where
  keep := hk
  vs := hv
  vi := hi
  rc := fun e r hr => ⟨r, by rw [he]; exact hr, rfl, rfl⟩
  back := fun e h1 => by rw [he]; exact h1
  ti := fun h => ⟨by rw [he]; exact h.lt, by rw [he]; exact h.kid⟩
  un := fun _ c _ hu => by unfold Un; rw [he]; exact hu
  par := fun _ c _ => by unfold parentOf; rw [he]

variable (hg : g.x.Acyclic)
include hg

theorem ver_self {m : MS V X R} (hs : Good g.mg m) : VerStep m.d m.d := Pkg07Reactivity01.vs_self g.mg hg hs

theorem Em.refl {m : MS V X R} (hs : Good g.mg m) : Em g [] [] m m :=
  em_data (Keep.refl g.mg hs) (ver_self hg hs) id rfl

theorem wr_em {m : MS V X R} (hs : Good g.mg m) (b : Bool) (i : Nat) (v : V) : Em g [] [] m (wr g.mg b m i v) :=
  em_data (wr_keep g.mg hs b i v) (wr_vs g.mg hg hs b i v).d (wr_vs g.mg hg hs b i v).vi (wr_q g.mg b m i v).effs

theorem wrList_em {m : MS V X R} (hs : Good g.mg m) (ws : List (Nat × V)) : Em g [] [] m (wrList g.mg ws m) :=
  em_data (wrList_keep g.mg ws hs) (wrList_vs g.mg hg ws hs).d (wrList_vs g.mg hg ws hs).vi (wrList_q g.mg ws m).effs

theorem readE_ver {m : MS V X R} (hs : Good g.mg m) (t : Bool) (s : Sig) : VerStep m.d (readE g.mg t s m).1.d := by
  have h1 := get_vs g.mg hg hs.1 s
  have g1 := (keep_dframe g.mg hs _ (DReach.get s hs.1) (get_frame g.mg hg hs.1 s)).good
  unfold readE
  dsimp only
  split
  · refine h1.trans ?_
    have h2 := (drainD_vs g.mg hg (recordTop_keep g.mg g1 s ((get g.mg.x s m.d).1.curVer s) (get g.mg.x s m.d).2).good).d
    have h3 : ∀ (a : MS V X R) (v : Nat) (x : Except X V), (recordTop a s v x).d = a.d := by
      intro a v x; unfold recordTop; split <;> rfl
    rw [h3] at h2; exact h2
  · exact h1.trans (drainD_vs g.mg hg g1).d

theorem readE_em {m : MS V X R} (hs : Good g.mg m) (t : Bool) (s : Sig) : Em g [] [] m (readE g.mg t s m).1 :=
  em_data (readE_keep g.mg hg hs t s) (readE_ver hg hs t s) (fun h => readE_vi g.mg hg hs h t s) (readE_q g.mg t s m).effs

theorem asgE_em {m : MS V X R} (hs : Good g.mg m) (d : Nat) (w : V) : Em g [] [] m (asgE g.mg d w m) :=
  em_data (asgE_keep g.mg hg hs d w) (asgE_vs g.mg hg hs d w).d (asgE_vs g.mg hg hs d w).vi (asgE_q g.mg d w m).effs

theorem isDirtyE_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (isDirtyE g.mg e m).2 :=
  em_data (isDirtyE_ok g.mg hg hs e).1 (isDirtyE_vs g.mg hg hs e).d (isDirtyE_vs g.mg hg hs e).vi (isDirtyE_q g.mg e m).effs

theorem schedule_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (schedule m e) :=
  em_data (schedule_keep g.mg hs e) (Pkg07Reactivity01.schedule_vs g.mg hg hs e).d (Pkg07Reactivity01.schedule_vs g.mg hg hs e).vi
    (schedule_q m e).effs

theorem ensureBatch_em {m : MS V X R} (hs : Good g.mg m) : Em g [] [] m (ensureBatch m) :=
  em_data (ensureBatch_keep g.mg hs) (Pkg07Reactivity01.ensureBatch_vs g.mg hg hs).d (Pkg07Reactivity01.ensureBatch_vs g.mg hg hs).vi
    (ensureBatch_q m).effs

omit hg in
theorem vi_oset {a b : MS V X R} (hd : b.d = a.d) {e : Nat} {r r' : ER V X} (hr : a.effs e = some r)
    (he : b.effs = oset a.effs e r') (hdp : r'.deps = r.deps) (hk : b.stk = a.stk) (h : VI a) : VI b := by
  refine ⟨fun x q hq => ?_, fun f hf => ?_⟩
  · rw [he] at hq; unfold oset at hq; rw [hd]
    split at hq
    · cases hq; rw [hdp]; exact h.1 e r hr
    · exact h.1 x q hq
  · rw [hd]; rw [hk] at hf; exact h.2 f hf

/-- A step that replaces the record of effect `e`, which keeps what IsDirty reads. -/
theorem em_oset {P L : List Nat} {a b : MS V X R} (hs : Good g.mg a) (hk : Keep g.mg a b) (hd : b.d = a.d) {e : Nat} {r r' : ER V X}
    (hr : a.effs e = some r) (he : b.effs = oset a.effs e r') (hdp : r'.deps = r.deps) (hrn : r'.ran = r.ran) (hfo : r'.forced = r.forced) (hstk : b.stk = a.stk)
    (hkid : ∀ c ∈ r'.kids, c ∈ r.kids ∨ (c ∈ L ∧ c ≠ e ∧ ∃ rc, a.effs c = some rc ∧ rc.parent = some e ∧ (rc.ran = true ∨ rc.dead = true ∨ g.kind rc.t = .user)))
    (hpar : r'.parent = r.parent ∨ (r'.parent = none ∧ e ∈ P ∧ Un a e)) : Em g P L a b := by
  have ht : r'.t = r.t := by
    obtain ⟨q, h1, h2, _⟩ := hk.effs e r hr
    rw [he] at h1; simp [oset] at h1; subst h1; exact h2
  have hdm : r.dead = true → r'.dead = true := by
    obtain ⟨q, h1, _, h2⟩ := hk.effs e r hr
    rw [he] at h1; simp [oset] at h1; subst h1; exact h2
  refine ⟨hk, by rw [hd]; exact ver_self hg hs, vi_oset hd hr he hdp hstk, fun x q hq => ?_, fun x hx => ?_, fun h => ⟨?_, ?_⟩, fun h c hc hu => ?_, fun h c hc => ?_⟩
  · by_cases hx : x = e
    · subst hx; rw [hr] at hq; cases hq; exact ⟨r', by simp [he, oset], by simp [keyOf, hdp, hrn, hfo], ht⟩
    · exact ⟨q, by simp [he, oset, hx, hq], rfl, rfl⟩
  · have hne : x ≠ e := fun h => by subst h; rw [hr] at hx; cases hx
    simp [he, oset, hne, hx]
  · intro c rc p hc hp
    have key : ∀ q, (b.effs q).isSome = (a.effs q).isSome := by
      intro q; rw [he]; by_cases hq : q = e
      · subst hq; simp [oset, hr]
      · simp [oset, hq]
    rw [key]
    rw [he] at hc
    by_cases hx : c = e
    · subst hx; simp [oset] at hc; subst hc
      rcases hpar with h' | ⟨h', _⟩
      · exact h.lt c r p hr (h' ▸ hp)
      · rw [h'] at hp; cases hp
    · simp [oset, hx] at hc; exact h.lt c rc p hc hp
  · intro p q c hq hc
    have old : ∀ q', a.effs p = some q' → c ∈ q'.kids → ∃ rc, b.effs c = some rc ∧ rc.parent = some p ∧ (rc.ran = true ∨ rc.dead = true ∨ g.kind rc.t = .user) := by
      intro q' hq' hc'
      obtain ⟨rc, h1, h2, h3⟩ := h.kid p q' c hq' hc'
      by_cases hx : c = e
      · subst hx; rw [hr] at h1; cases h1
        refine ⟨r', by simp [he, oset], ?_, ?_⟩
        · rcases hpar with h' | ⟨_, _, h'⟩
          · exact h'.trans h2
          · exact absurd hc' (h' p q' hq')
        · rcases h3 with h3 | h3 | h3
          · exact .inl (hrn.trans h3)
          · exact .inr (.inl (hdm h3))
          · exact .inr (.inr (by rw [ht]; exact h3))
      · exact ⟨rc, by simp [he, oset, hx, h1], h2, h3⟩
    by_cases hp : p = e
    · subst hp
      rw [he] at hq; simp [oset] at hq; subst hq
      rcases hkid c hc with h' | ⟨_, hne, rc, h1, h2, h3⟩
      · exact old r hr h'
      · exact ⟨rc, by simp [he, oset, hne, h1], h2, h3⟩
    · rw [he] at hq; simp [oset, hp] at hq
      exact old q hq hc
  · intro p q hq hcq
    by_cases hp : p = e
    · subst hp; rw [he] at hq; simp [oset] at hq; subst hq
      rcases hkid c hcq with h' | ⟨h', _⟩
      · exact hu p r hr h'
      · exact hc h'
    · rw [he] at hq; simp [oset, hp] at hq; exact hu p q hq hcq
  · unfold parentOf; rw [he]
    by_cases hx : c = e
    · subst hx
      rcases hpar with h' | ⟨_, h', _⟩
      · simp [oset, hr, h']
      · exact absurd h' hc
    · simp [oset, hx]

theorem clearKids_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (clearKids e m) := by
  have hk := clearKids_keep g.mg hs e
  unfold clearKids at hk ⊢
  cases h : m.effs e with
  | none => exact Em.refl hg hs
  | some r => rw [h] at hk; exact em_oset hg hs hk rfl h rfl rfl rfl rfl rfl (fun c hc => by cases hc) (.inl rfl)

theorem detach_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) (hu : Un m e) : Em g [e] [] m (detach e m) := by
  have hk := detach_keep g.mg hs e
  unfold detach at hk ⊢
  cases h : m.effs e with
  | none => exact (Em.refl hg hs).weaken (fun _ h => by cases h) (fun _ h => h)
  | some r => rw [h] at hk; exact em_oset hg hs hk rfl h rfl rfl rfl rfl rfl (fun c hc => .inl hc) (.inr ⟨rfl, by simp, hu⟩)

theorem unlink_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (unlink e m) := by
  have hk := unlink_keep g.mg hg hs e
  unfold unlink at hk ⊢
  cases h : m.effs e with
  | none => exact Em.refl hg hs
  | some r =>
    rw [h] at hk; dsimp only at hk ⊢
    cases hp : r.parent with
    | none => exact Em.refl hg hs
    | some p =>
      rw [hp] at hk; dsimp only at hk ⊢
      cases h1 : m.effs p with
      | none => exact Em.refl hg hs
      | some rp =>
        rw [h1] at hk
        exact em_oset hg hs hk rfl h1 rfl rfl rfl rfl rfl (fun c hc => .inl (List.mem_filter.mp hc).1) (.inl rfl)

theorem kill_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (kill e m) := by
  have hk := kill_keep g.mg hg hs e
  unfold kill at hk ⊢
  cases h : m.effs e with
  | none => exact Em.refl hg hs
  | some r => rw [h] at hk; exact em_oset hg hs hk rfl h rfl rfl rfl rfl rfl (fun c hc => .inl hc) (.inl rfl)

theorem markDead_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (markDead e m) :=
  (unlink_em hg hs e).trans (kill_em hg (unlink_em hg hs e).keep.good e)

theorem teardownE_em {m : MS V X R} (hs : Good g.mg m) (e : Nat) : Em g [] [] m (teardownE g.mg e m) := by
  unfold teardownE
  cases h : m.effs e with
  | none => exact Em.refl hg hs
  | some r =>
    dsimp only
    cases ht : r.td with
    | none => exact Em.refl hg hs
    | some ws =>
      dsimp only
      have k1 := keep_oset g.mg hs h (r' := { r with td := none }) rfl rfl rfl rfl rfl [MEv.teardown e]
        (fun x hx => by simp at hx) (fun e n hx => by simp at hx)
      exact (em_oset hg hs k1 rfl h rfl rfl rfl rfl rfl (fun c hc => .inl hc) (.inl rfl)).trans (wrList_em hg k1.good ws)

theorem abortE_em {m : MS V X R} (hs : Good g.mg m) (why : Why) (e : Nat) : Em g [] [] m (abortE g.mg why e m) := by
  unfold abortE
  cases h : m.effs e with
  | none => exact Em.refl hg hs
  | some r =>
    dsimp only
    split
    · have k1 := keep_oset g.mg hs h (r' := { r with req := false }) rfl rfl rfl rfl rfl
        [MEv.abort ⟨.eff e, r.runs - 1, why, g.mg.x.stale⟩] (fun x hx => by simp at hx; rw [hx]) (fun e n hx => by simp at hx)
      exact (em_oset hg hs k1 rfl h rfl rfl rfl rfl rfl (fun c hc => .inl hc) (.inl rfl)).trans (wrList_em hg k1.good _)
    · exact Em.refl hg hs

omit hg [Inhabited V] [DecidableEq V] in
theorem unlink_rec (m : MS V X R) (e a : Nat) (r : ER V X) (hr : m.effs a = some r) :
    ∃ r', (unlink e m).effs a = some r' ∧ r'.t = r.t ∧ r'.dead = r.dead := by
  unfold unlink
  repeat' split
  all_goals first | exact ⟨r, hr, rfl, rfl⟩ | skip
  rename_i p _ _ rp hp
  by_cases ha : a = p
  · subst ha; rw [hr] at hp; cases hp; exact ⟨{ r with kids := r.kids.filter (fun x => x ≠ e) }, by simp [oset], rfl, rfl⟩
  · exact ⟨r, by simp [oset, ha, hr], rfl, rfl⟩

omit hg [Inhabited V] [DecidableEq V] in
theorem unlink_full (m : MS V X R) (e a : Nat) (r : ER V X) (hr : m.effs a = some r) :
    ∃ r', (unlink e m).effs a = some r' ∧ r'.t = r.t ∧ r'.dead = r.dead ∧ r'.td = r.td ∧ (∀ c ∈ r'.kids, c ∈ r.kids) ∧ ∀ c ∈ r.kids, c ≠ e → c ∈ r'.kids := by
  have same : ∃ r', m.effs a = some r' ∧ r'.t = r.t ∧ r'.dead = r.dead ∧ r'.td = r.td ∧ (∀ c ∈ r'.kids, c ∈ r.kids) ∧ ∀ c ∈ r.kids, c ≠ e → c ∈ r'.kids :=
    ⟨r, hr, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h⟩
  unfold unlink
  repeat' split
  all_goals first | exact same | skip
  rename_i p _ _ rp hp
  by_cases ha : a = p
  · subst ha; rw [hr] at hp; cases hp
    exact ⟨{ r with kids := r.kids.filter (fun x => x ≠ e) }, by simp [oset], rfl, rfl, rfl, fun c hc => (List.mem_filter.mp hc).1,
      fun c hc hne => List.mem_filter.mpr ⟨hc, by simpa using hne⟩⟩
  · obtain ⟨r', h1, h2⟩ := same
    exact ⟨r', by simp [oset, ha, h1], h2⟩

/-- Step 6.a of sec-createeffect for an effect that has completed its first run or is a user effect. -/
theorem attachB_em {m : MS V X R} (hs : Good g.mg m) {c : Nat} {rc : ER V X} (hc : m.effs c = some rc)
    (hrd : rc.ran = true ∨ rc.dead = true ∨ g.kind rc.t = .user) (hlt : ∀ p, rc.parent = some p → p < c) :
    Em g [] [c] m (attachB c m) := by
  unfold attachB
  rw [hc]; dsimp only
  have hk := attach_keep g.mg hg hs rc.parent c
  unfold attach at hk ⊢
  cases hp : rc.parent with
  | none => exact (Em.refl hg hs).weaken (fun _ h => h) (fun _ h => by cases h)
  | some p =>
    rw [hp] at hk; dsimp only at hk ⊢
    cases h1 : m.effs p with
    | none => exact (Em.refl hg hs).weaken (fun _ h => h) (fun _ h => by cases h)
    | some rp =>
      rw [h1] at hk
      refine em_oset hg hs hk rfl h1 rfl rfl rfl rfl rfl (fun x hx => ?_) (.inl rfl)
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl hx
      · simp at hx; subst hx
        exact .inr ⟨by simp, by have := hlt p hp; omega, rc, hc, hp, hrd⟩

/-! ### The runs in progress -/

omit hg [Inhabited V] [DecidableEq V] in
theorem addWrite_sk (m : MS V X R) (i : Nat) : (addWrite m i).stk.map sk = m.stk.map sk := by
  unfold addWrite; split
  · rfl
  · rename_i h; simp [h, sk]

omit hg in
theorem wr_sk (b : Bool) (m : MS V X R) (i : Nat) (v : V) : (wr g.mg b m i v).stk.map sk = m.stk.map sk := by
  unfold wr
  split
  · rfl
  split
  · rfl
  obtain ⟨b', hb, _⟩ := ensureBatch_eq m
  simp only [hb]
  split
  · rw [addWrite_sk]
    obtain ⟨l, h, _⟩ := markRun_eq ({ m with bopen := true, bid := b', d := setS g.mg.x i v m.d, bws := m.bws ++ [(b', i, v)] } : MS V X R) (.src i)
    rw [h]
  · obtain ⟨l, h, _⟩ := markAll_eq ({ m with bopen := true, bid := b', d := setS g.mg.x i v m.d, bws := m.bws ++ [(b', i, v)] } : MS V X R) (.src i)
    rw [h]

omit hg in
theorem wrList_sk (ws : List (Nat × V)) : ∀ m : MS V X R, (wrList g.mg ws m).stk.map sk = m.stk.map sk := by
  induction ws with
  | nil => exact fun _ => rfl
  | cons p ws ih => exact fun m => (ih _).trans (wr_sk false m p.1 p.2)

omit hg in
theorem drainD_sk (m : MS V X R) : (drainD g.mg m).stk.map sk = m.stk.map sk := by
  unfold drainD; rw [wrList_sk]

omit hg in
/-- A read changes only the reads of the run in progress: a tracked one adds the signal, with its version
  and its value, unless the run has read it before (sec-adddependency). -/
theorem readE_sk (t : Bool) (s : Sig) (m : MS V X R) {f : Fr V X} {fs : List (Fr V X)} (h : m.stk = f :: fs) :
    (readE g.mg t s m).1.stk.map sk =
      (f.e, if t then recordX f.acc s ((get g.x s m.d).1.curVer s) (get g.x s m.d).2 else f.acc) :: fs.map sk := by
  unfold readE
  dsimp only
  rw [drainD_sk]
  cases t with
  | false => simp [h, sk]
  | true => simp [recordTop, h, sk, BG.mg]

omit hg in
theorem asgE_sk (d : Nat) (w : V) (m : MS V X R) : (asgE g.mg d w m).stk.map sk = m.stk.map sk := by
  unfold asgE
  dsimp only
  rw [drainD_sk]
  split
  · rfl
  · obtain ⟨b, hb, _⟩ := ensureBatch_eq ({ m with d := assignStep g.mg.x (upd g.mg.x d m.d) d w } : MS V X R)
    rw [hb]
    obtain ⟨l, hl, _⟩ := markRun_eq ({ m with d := assignStep g.mg.x (upd g.mg.x d m.d) d w, bopen := true, bid := b } : MS V X R) (.der d)
    rw [hl]

omit hg in
theorem isDirtyE_sk (e : Nat) (m : MS V X R) : (isDirtyE g.mg e m).2.stk.map sk = m.stk.map sk := by
  unfold isDirtyE; split
  · split
    · rfl
    · dsimp only; rw [drainD_sk]
  · rfl

omit hg in
theorem teardownE_sk (e : Nat) (m : MS V X R) : (teardownE g.mg e m).stk.map sk = m.stk.map sk := by
  unfold teardownE; split
  · split
    · rw [wrList_sk]
    · rfl
  · rfl

omit hg in
theorem abortE_sk (why : Why) (e : Nat) (m : MS V X R) : (abortE g.mg why e m).stk.map sk = m.stk.map sk := by
  unfold abortE; split
  · split
    · dsimp only; rw [wrList_sk]
    · rfl
  · rfl

omit hg [Inhabited V] [DecidableEq V] in
theorem clearKids_stk (e : Nat) (m : MS V X R) : (clearKids e m).stk = m.stk := by unfold clearKids; split <;> rfl
omit hg [Inhabited V] [DecidableEq V] in
theorem detach_stk (e : Nat) (m : MS V X R) : (detach e m).stk = m.stk := by unfold detach; split <;> rfl
omit hg [Inhabited V] [DecidableEq V] in
theorem markDead_stk (e : Nat) (m : MS V X R) : (markDead e m).stk = m.stk := by
  unfold markDead kill unlink; repeat' split
  all_goals rfl
omit hg [Inhabited V] [DecidableEq V] in
theorem attachB_stk (e : Nat) (m : MS V X R) : (attachB e m).stk = m.stk := by
  unfold attachB attach; repeat' split
  all_goals rfl
omit hg [Inhabited V] [DecidableEq V] in
theorem schedule_stk (e : Nat) (m : MS V X R) : (schedule m e).stk = m.stk := by unfold schedule; split <;> rfl
omit hg [Inhabited V] [DecidableEq V] in
theorem ensureBatch_stk (m : MS V X R) : (ensureBatch m).stk = m.stk := by unfold ensureBatch; split <;> rfl

omit hg [Inhabited V] [DecidableEq V] in
theorem passW_sk (f : Fr V X) (st : MS V X R) (fs : List (Fr V X)) : (passW g.mg f st fs).map sk = fs.map sk := by
  cases fs with
  | nil => rfl
  | cons f' fs => simp only [passW]; split <;> rfl

end

end SvelteReactivity.Pkg07Reactivity04
