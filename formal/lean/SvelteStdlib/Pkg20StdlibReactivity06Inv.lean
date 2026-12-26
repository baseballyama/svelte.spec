/-
  Annex D.10 (SvelteStdlib), work package 20-stdlib-reactivity-06: invariants of every execution.

  * `Inv`: no recorded version is greater than the current one; [[Count]] is the number of render effects alive and
    of queued tasks.
  * `PhInv`: what the trace says about a reaction and a state record (it called *subscribe* in its last run; then
    *update* was called, or the subscription ended) holds in the state: the reaction has recorded [[VersionSource]], and
    then with an old version.
  * `KeepInv`: what the last evaluation of a derived recorded, while the signals it read do not change.
-/
import SvelteStdlib.Pkg20StdlibReactivity06Steps

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg20StdlibReactivity06

variable {E : Env}

/-- The runs in progress: the reaction, the runes flag and the versions at the start, the reads with their versions. -/
def Core.runs (c : Core) : List (Rx × (Bool × (Sig → Nat)) × List (Sig × Nat)) := c.frames.map Frame.bare

/-- [[Deps]] of a reaction. -/
def Core.depsOf (c : Core) : Rx → List (Sig × Nat)
  | .eff e => ((c.effs[e]?).map (·.deps)).getD []
  | .der d => (c.ders d).deps

theorem running_iff (c : Core) (x : Rx) : c.running x = true ↔ ∃ b ∈ c.runs, b.1 = x := by
  simp only [Core.running, Core.runs, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨f, hf, h⟩; exact ⟨_, ⟨f, hf, rfl⟩, h⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, h⟩; exact ⟨f, hf, h⟩

theorem running_false (c : Core) (x : Rx) : c.running x = false ↔ ∀ b ∈ c.runs, b.1 ≠ x := by
  have := running_iff c x
  cases h : c.running x
  · simp only [h, Bool.false_eq_true, false_iff, not_exists, not_and] at this
    exact ⟨fun _ b hb hx => this b hb hx, fun _ => rfl⟩
  · simp only [h, true_iff] at this
    obtain ⟨b, hb, hx⟩ := this
    exact ⟨fun h => by simp at h, fun h => absurd hx (h b hb)⟩

/-! ### The effect of each step on what the invariants look at -/

theorem Quiet.runs {c c' : Core} (q : Quiet c c') : c'.runs = c.runs := q.frames
theorem Quiet.verOf {c c' : Core} (q : Quiet c c') (x : Sig) : c'.verOf x = c.verOf x := by
  cases x <;> simp [Core.verOf, q.sver, q.vars, (q.ders _).2.1]
theorem Quiet.depsOf {c c' : Core} (q : Quiet c c') (x : Rx) : c'.depsOf x = c.depsOf x := by
  cases x <;> simp [Core.depsOf, q.effs, (q.ders _).2.2]

theorem record_runs (c : Core) (x : Sig) : (c.record x).runs = c.runs ∨
    ∃ y b l bs, c.runs = (y, b, l) :: bs ∧ x ∉ l.map (·.1) ∧ (c.record x).runs = (y, b, l ++ [(x, c.verOf x)]) :: bs := by
  unfold Core.record
  split
  · exact .inl rfl
  · cases h : c.frames with
    | nil => left; simp [Core.runs, h, onTop]
    | cons f fs =>
      by_cases hx : x ∈ f.reads.map (·.1)
      · left; simp only [Core.runs, h, onTop, Frame.read, hx, ite_true]
      · right
        exact ⟨f.rx, (f.runes, f.start), f.reads, fs.map Frame.bare, by simp [Core.runs, h, Frame.bare], hx,
          by simp only [Core.runs, h, onTop, Frame.read, hx, ite_false, List.map_cons, Frame.bare]⟩

theorem record_verOf (c : Core) (x y : Sig) : (c.record x).verOf y = c.verOf y := by
  unfold Core.record; split
  · rfl
  · cases y <;> rfl
theorem record_depsOf (c : Core) (x : Sig) (y : Rx) : (c.record x).depsOf y = c.depsOf y := by
  unfold Core.record; split
  · rfl
  · cases y <;> rfl

theorem seen_le (f : Frame) (p : Sig × Nat) : (f.seen p).1 = p.1 ∧ (f.seen p).2 ≤ p.2 := by
  refine ⟨rfl, ?_⟩
  unfold Frame.seen; split
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

theorem commitEff_eq {c : Core} {f : Frame} {fs : List Frame} (e : Nat) (u : Bool) (h : c.frames = f :: fs) (he : e < c.effs.length) :
    (c.commitEff e u).runs = fs.map Frame.bare ∧ (∀ x, (c.commitEff e u).verOf x = c.verOf x) ∧
    (c.commitEff e u).depsOf (.eff e) = f.reads.map f.seen ∧ (∀ x, x ≠ .eff e → (c.commitEff e u).depsOf x = c.depsOf x) := by
  unfold Core.commitEff
  rw [h]
  refine ⟨rfl, fun x => by cases x <;> rfl, ?_, fun x hx => ?_⟩
  · simp [Core.depsOf, List.getElem?_modify, he]
  · cases x with
    | der d => rfl
    | eff e' =>
      have : e ≠ e' := fun h => hx (by rw [h])
      simp [Core.depsOf, List.getElem?_modify, this]

theorem commitDer_eq {c : Core} {f : Frame} {fs : List Frame} (d : Nat) (r : Res) (u : Bool) (h : c.frames = f :: fs) :
    (c.commitDer d r u).runs = fs.map Frame.bare ∧ (∀ x, x ≠ .der d → (c.commitDer d r u).verOf x = c.verOf x) ∧
    (∀ x, c.verOf x ≤ (c.commitDer d r u).verOf x) ∧
    (c.commitDer d r u).depsOf (.der d) = f.reads.map (fun p => (p.1, c.verOf p.1)) ∧
    (∀ x, x ≠ .der d → (c.commitDer d r u).depsOf x = c.depsOf x) ∧
    ((c.commitDer d r u).ders d).val = some r ∧ (∀ d', d' ≠ d → (c.commitDer d r u).ders d' = c.ders d') := by
  unfold Core.commitDer
  rw [h]
  refine ⟨rfl, fun x hx => ?_, fun x => ?_, by simp [Core.depsOf, put], fun x hx => ?_, by simp [put], fun d' hd => by simp [put, hd]⟩
  · cases x with
    | der d' => have : d' ≠ d := fun h => hx (by rw [h])
                simp [Core.verOf, put, this]
    | _ => rfl
  · cases x with
    | der d' =>
      by_cases hd : d' = d
      · subst hd; simp only [Core.verOf, put, ite_true]; split <;> omega
      · simp [Core.verOf, put, hd]
    | _ => exact Nat.le_refl _
  · cases x with
    | der d' => have : d' ≠ d := fun h => hx (by rw [h])
                simp [Core.depsOf, put, this]
    | eff e => rfl

theorem bump_verOf (c : Core) (s : Nat) (x : Sig) : (c.bump s).verOf x = c.verOf x + if x = .ver s then 1 else 0 := by
  cases x with
  | ver s' => by_cases h : s' = s <;> simp [Core.verOf, Core.bump, put, h]
  | _ => simp [Core.verOf, Core.bump]

theorem create_depsOf (c : Core) (b : Code) (x : Rx) :
    ({ c with effs := c.effs ++ [⟨b, true, false, []⟩] } : Core).depsOf x = c.depsOf x := by
  cases x with
  | der d => rfl
  | eff e =>
    simp only [Core.depsOf, List.getElem?_append]
    split
    · rfl
    · next h =>
      rw [List.getElem?_eq_none (by omega : c.effs.length ≤ e)]
      cases he : e - c.effs.length with
      | zero => simp
      | succ n => simp

theorem kill_depsOf (c : Core) (e : Nat) (x : Rx) :
    ({ c with effs := c.effs.modify e fun x => { x with alive := false } } : Core).depsOf x = c.depsOf x := by
  cases x with
  | der d => rfl
  | eff e' =>
    simp only [Core.depsOf, List.getElem?_modify]
    by_cases h : e = e' <;> cases c.effs[e']? <;> simp [h]

/-! ### Versions and [[Count]] -/

structure Inv (c : Core) : Prop where
  nodup : (c.runs.map (·.1)).Nodup
  valid : ∀ b ∈ c.runs, ∀ e, b.1 = .eff e → e < c.effs.length
  reads : ∀ b ∈ c.runs, ∀ p ∈ b.2.2, p.2 ≤ c.verOf p.1
  starts : ∀ b ∈ c.runs, ∀ x, b.2.1.2 x ≤ c.verOf x
  deps : ∀ x, ∀ p ∈ c.depsOf x, p.2 ≤ c.verOf p.1
  bal : ∀ s, c.count s = c.liveOf s + c.tasks.count s

theorem Inv.congr {c c' : Core} (h : Inv c) (h1 : c'.runs = c.runs) (h2 : c.effs.length ≤ c'.effs.length)
    (h3 : ∀ x, c.verOf x ≤ c'.verOf x) (h4 : ∀ x, c'.depsOf x = c.depsOf x) (h5 : ∀ s, c'.count s = c'.liveOf s + c'.tasks.count s) : Inv c' :=
  ⟨h1 ▸ h.nodup, fun b hb e he => Nat.lt_of_lt_of_le (h.valid b (h1 ▸ hb) e he) h2,
   fun b hb p hp => Nat.le_trans (h.reads b (h1 ▸ hb) p hp) (h3 _), fun b hb x => Nat.le_trans (h.starts b (h1 ▸ hb) x) (h3 _), fun x p hp => Nat.le_trans (h.deps x p (h4 x ▸ hp)) (h3 _), h5⟩

theorem record_fields (c : Core) (x : Sig) : (c.record x).effs = c.effs ∧ (c.record x).liveOf = c.liveOf ∧
    (c.record x).tasks = c.tasks ∧ (c.record x).count = c.count := by
  unfold Core.record; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem inv_init : Inv init.c :=
  ⟨by simp [init, Core.runs], by simp [init, Core.runs], by simp [init, Core.runs], by simp [init, Core.runs],
   fun x p hp => by cases x <;> simp [init, Core.depsOf] at hp, fun s => by simp [init, Core.liveOf]⟩

theorem inv_steps {a b : St} (h : Steps E a b) (hi : Inv a.c) : Inv b.c := by
  induction h with
  | refl => exact hi
  | quiet g _ q ih =>
    exact ih.congr q.runs (Nat.le_of_eq (by simp [St.on, q.effs])) (fun x => Nat.le_of_eq (q.verOf x).symm) q.depsOf (fun s => q.bal s (ih.bal s))
  | @record w x _ ih =>
    obtain ⟨f1, f2, f3, f4⟩ := record_fields w.c x
    have hbal : ∀ s, (w.c.record x).count s = (w.c.record x).liveOf s + (w.c.record x).tasks.count s := by
      intro s; rw [f2, f3, f4]; exact ih.bal s
    rcases record_runs w.c x with h | ⟨y, b, l, bs, h, hx, h'⟩
    · exact ih.congr h (Nat.le_of_eq (by simp [St.on, f1])) (fun y => Nat.le_of_eq (record_verOf _ _ _).symm) (record_depsOf _ _) hbal
    · have hn := ih.nodup; have hv := ih.valid; have hr := ih.reads; have ht := ih.starts
      simp only [h, List.map_cons, List.mem_cons, forall_eq_or_imp] at hn hv hr ht
      refine ⟨?_, ?_, ?_, ?_, fun y p hp => ?_, hbal⟩ <;> simp only [St.on, h', f1, record_verOf, List.map_cons, List.mem_cons, forall_eq_or_imp]
      · exact hn
      · exact hv
      · refine ⟨fun p hp => ?_, hr.2⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hr.1 p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact Nat.le_refl _
      · exact ht
      · exact ih.deps y p (record_depsOf w.c x y ▸ hp)
  | @push w x b _ hr hl ih =>
    have hr := (running_false _ _).mp hr
    refine ⟨?_, ?_, ?_, ?_, ih.deps, ih.bal⟩
    · simp only [St.push, St.on, St.emit, Core.runs, List.map_cons, Frame.bare, List.nodup_cons]
      refine ⟨fun hm => ?_, ih.nodup⟩
      obtain ⟨b, hb, hx⟩ := List.mem_map.mp hm
      exact hr b hb hx
    · intro b' hb' e he
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hl e he
      · exact ih.valid b' hb' e he
    · intro b' hb' p hp
      rcases List.mem_cons.mp hb' with rfl | hb'
      · cases hp
      · exact ih.reads b' hb' p hp
    · intro b' hb' y
      have e : (w.push x b).c.verOf y = w.c.verOf y := by cases y <;> rfl
      rw [e]
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact Nat.le_refl _
      · exact ih.starts b' hb' y
  | @commitEff w f fs e r u _ h1 h2 ih =>
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    have hn := ih.nodup; have hv := ih.valid; have hr := ih.reads
    simp only [hruns, List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hn hv hr
    obtain ⟨e1, e2, e3, e4⟩ := commitEff_eq e u h1 (hv.1 e h2)
    refine ⟨?_, ?_, ?_, ?_, fun x p hp => ?_, ?_⟩ <;> simp only [St.on, St.emit, e1, e2]
    · exact hn.2
    · intro b hb e' he'
      have := hv.2 b hb e' he'
      simpa [Core.commitEff, h1] using this
    · exact hr.2
    · exact fun b hb y => ih.starts b (by rw [hruns]; exact List.mem_cons_of_mem _ hb) y
    · by_cases hx : x = .eff e
      · subst hx; simp only [St.on, St.emit, e3] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact Nat.le_trans (seen_le f q).2 ((seen_le f q).1 ▸ hr.1 q hq)
      · exact ih.deps x p (e4 x hx ▸ hp)
    · intro s; have := ih.bal s; simpa [Core.commitEff, h1, Core.liveOf] using this
  | @commitDer w f fs d r u _ h1 h2 ih =>
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    have hn := ih.nodup; have hv := ih.valid; have hr := ih.reads
    simp only [hruns, List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hn hv hr
    obtain ⟨e1, _, e3, e4, e5, _⟩ := commitDer_eq d r u h1
    refine ⟨?_, ?_, ?_, ?_, fun x p hp => ?_, ?_⟩ <;> simp only [St.on, St.emit, e1]
    · exact hn.2
    · intro b hb e' he'
      have := hv.2 b hb e' he'
      simpa [Core.commitDer, h1] using this
    · exact fun b hb p hp => Nat.le_trans (hr.2 b hb p hp) (e3 _)
    · exact fun b hb y => Nat.le_trans (ih.starts b (by rw [hruns]; exact List.mem_cons_of_mem _ hb) y) (e3 _)
    · refine Nat.le_trans ?_ (e3 _)
      by_cases hx : x = .der d
      · subst hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp (e4 ▸ hp)
        exact Nat.le_refl _
      · exact ih.deps x p (e5 x hx ▸ hp)
    · intro s; have := ih.bal s; simpa [Core.commitDer, h1, Core.liveOf] using this
  | @wrote w x v _ ih =>
    refine ih.congr rfl (Nat.le_refl _) (fun y => ?_) (fun y => by cases y <;> rfl) ih.bal
    cases y with
    | st y => by_cases h : y = x <;> simp [Core.verOf, St.on, St.emit, put, h]
    | _ => exact Nat.le_refl _
  | updated s _ h ih =>
    refine ih.congr rfl (Nat.le_refl _) (fun y => ?_) (fun y => by cases y <;> rfl) ih.bal
    simp only [St.on, St.emit, bump_verOf]; omega
  | refused s _ h ih => exact ih
  | subscribed s i r _ _ h1 h2 ih1 ih2 => exact ih2
  | started s i r _ h1 h2 ih => exact ih
  | @released w s f _ ih =>
    refine ih.congr rfl (Nat.le_refl _) (fun y => ?_) (fun y => by cases y <;> rfl) ih.bal
    have := bump_verOf ({ w.c with stop := put w.c.stop s none } : Core) s y
    have h' : ({ w.c with stop := put w.c.stop s none } : Core).verOf y = w.c.verOf y := by cases y <;> rfl
    simp only [St.on, St.emit, this, h']; omega
  | plain ev _ h ih => exact ih
  | create b _ ih => exact ih.congr rfl (by simp [St.on]) (fun y => by cases y <;> exact Nat.le_refl _) (create_depsOf _ _) ih.bal
  | kill e _ ih => exact ih.congr rfl (by simp [St.on]) (fun y => by cases y <;> exact Nat.le_refl _) (kill_depsOf _ _) ih.bal

/-- The call of an event of a trace is what the algorithm says, in a state of the invariant. -/
def EvOK (E : Env) : Ev → Prop
  | .subscribed pre s inner r post => Inv pre ∧ SubOK E pre s inner r post
  | .updated pre s r post => UpdOK pre s r post
  | .started s args inner r => E.variant = .client ∧ args = [.update s] ∧ Ran E s args inner r
  | _ => True

theorem evs_steps {a b : St} (h : Steps E a b) (hi : Inv a.c) (ha : ∀ ev ∈ a.tr, EvOK E ev) : ∀ ev ∈ b.tr, EvOK E ev := by
  have app : ∀ {l : List Ev} {e}, (∀ ev ∈ l, EvOK E ev) → EvOK E e → ∀ ev ∈ l ++ [e], EvOK E ev := by
    intro l e h1 h2 ev hev
    rcases List.mem_append.mp hev with h | h
    · exact h1 ev h
    · rw [List.mem_singleton.mp h]; exact h2
  induction h with
  | refl => exact ha
  | quiet g _ q ih => exact ih
  | record x _ ih => exact ih
  | push x b _ _ _ ih => exact app ih trivial
  | commitEff e r u _ h1 h2 ih => exact app ih trivial
  | commitDer d r u _ h1 h2 ih => exact app ih trivial
  | wrote x v _ ih => exact app ih trivial
  | updated s _ h ih => exact app ih ⟨fun h' => (by rw [h] at h'; cases h'), fun _ => ⟨rfl, rfl⟩⟩
  | refused s _ h ih => exact app ih ⟨fun _ => ⟨rfl, rfl⟩, fun h' => (by rw [h] at h'; cases h')⟩
  | subscribed s i r hp _ h1 h2 ih1 ih2 => exact app ih2 ⟨inv_steps hp hi, h2⟩
  | started s i r _ h1 h2 ih => exact app ih ⟨h1, rfl, h2⟩
  | released s f _ ih => exact app ih trivial
  | plain ev _ h ih => exact app ih (by cases ev <;> simp_all [Ev.plain, EvOK])
  | create b _ ih => exact ih
  | kill e _ ih => exact ih

/-! ### What the trace says about a reaction and a record -/

/-- Of the last run of a reaction `x`, for the record `s`: it has not called *subscribe* (`out`); it has; it has and
    it has ended; and after the call (for a derived: after the end) [[VersionSource]] was incremented. -/
inductive Ph where
  | out | sub | done | low
deriving DecidableEq

def Ph.bump (x : Rx) : Ph → Ph
  | .out => .out
  | .sub => match x with | .eff _ => .low | .der _ => .sub
  | _ => .low

def next (E : Env) (x : Rx) (s : Nat) (p : Ph) : Ev → Ph
  | .began y => if y = x then .out else p
  | .ended y _ => if y = x ∧ p = .sub then .done else p
  | .subscribed pre s' _ _ _ => if E.variant = .client ∧ s' = s ∧ pre.active = some x ∧ p = .out then .sub else p
  | .updated _ s' (.ok _) _ => if s' = s then p.bump x else p
  | .released s' _ => if s' = s then p.bump x else p
  | _ => p

def phase (E : Env) (x : Rx) (s : Nat) (tr : List Ev) : Ph := tr.foldl (next E x s) .out

theorem phase_snoc (x : Rx) (s : Nat) (tr : List Ev) (ev : Ev) : phase E x s (tr ++ [ev]) = next E x s (phase E x s tr) ev := by
  simp [phase]

structure PhInv (c : Core) (x : Rx) (s : Nat) (p : Ph) : Prop where
  has : p ≠ .out → (∀ b ∈ c.runs, b.1 = x → .ver s ∈ b.2.2.map (·.1)) ∧ (c.running x = false → .ver s ∈ (c.depsOf x).map (·.1))
  ended : p = .done ∨ (p = .low ∧ ∃ d, x = .der d) → c.running x = false
  low : p = .low → (∀ b ∈ c.runs, b.1 = x → ∀ v, (.ver s, v) ∈ b.2.2 → v < c.sver s) ∧
    (c.running x = false → ∀ v, (.ver s, v) ∈ c.depsOf x → v < c.sver s)

theorem PhInv.congr {c c' : Core} {x : Rx} {s : Nat} {p : Ph} (h : PhInv c x s p) (h1 : c'.runs = c.runs)
    (h2 : c'.depsOf x = c.depsOf x) (h3 : c.sver s ≤ c'.sver s) : PhInv c' x s p := by
  have hr : c'.running x = c.running x := by
    cases h : c.running x
    · exact (running_false _ _).mpr (h1 ▸ (running_false _ _).mp h)
    · exact (running_iff _ _).mpr (h1 ▸ (running_iff _ _).mp h)
  refine ⟨fun hp => ?_, fun hp => hr.trans (h.ended hp), fun hp => ?_⟩
  · rw [h1, h2, hr]; exact h.has hp
  · rw [h1, h2, hr]
    exact ⟨fun b hb hx v hv => Nat.lt_of_lt_of_le ((h.low hp).1 b hb hx v hv) h3,
      fun hx v hv => Nat.lt_of_lt_of_le ((h.low hp).2 hx v hv) h3⟩

theorem PhInv.out (c : Core) (x : Rx) (s : Nat) : PhInv c x s .out :=
  ⟨fun h => absurd rfl h, (by rintro (h | ⟨h, _⟩) <;> cases h), fun h => by cases h⟩

/-- The increment of [[VersionSource]] makes every recorded version old. -/
theorem PhInv.incr {c c' : Core} {x : Rx} {s : Nat} {p : Ph} (h : PhInv c x s p) (hi : Inv c) (h1 : c'.runs = c.runs)
    (h2 : c'.depsOf x = c.depsOf x) (h3 : c.sver s < c'.sver s) : PhInv c' x s (p.bump x) := by
  have h' := h.congr h1 h2 (Nat.le_of_lt h3)
  have hall : (∀ b ∈ c'.runs, b.1 = x → ∀ v, (.ver s, v) ∈ b.2.2 → v < c'.sver s) ∧
      (c'.running x = false → ∀ v, (.ver s, v) ∈ c'.depsOf x → v < c'.sver s) := by
    rw [h1, h2]
    exact ⟨fun b hb _ v hv => Nat.lt_of_le_of_lt (hi.reads b hb _ hv) h3, fun _ v hv => Nat.lt_of_le_of_lt (hi.deps x _ hv) h3⟩
  cases p with
  | out => exact .out _ _ _
  | sub =>
    cases x with
    | der d => exact h'
    | eff e => exact ⟨fun _ => h'.has (by decide), (by rintro (h | ⟨_, d, h⟩) <;> cases h), fun _ => hall⟩
  | done => exact ⟨fun _ => h'.has (by decide), fun _ => h'.ended (.inl rfl), fun _ => hall⟩
  | low => exact ⟨fun _ => h'.has (by decide), fun hp => h'.ended hp, fun _ => hall⟩

theorem ph_steps {a b : St} (h : Steps E a b) (hi : Inv a.c) (x : Rx) (s : Nat) (ha : PhInv a.c x s (phase E x s a.tr)) :
    PhInv b.c x s (phase E x s b.tr) := by
  induction h with
  | refl => exact ha
  | quiet g _ q ih => exact ih.congr q.runs (q.depsOf x) (Nat.le_of_eq (congrFun q.sver s).symm)
  | @record w x' _ ih =>
    have hsv : (w.c.record x').sver s = w.c.sver s := record_verOf w.c x' (.ver s)
    rcases record_runs w.c x' with h | ⟨y, b, l, bs, h, hx, h'⟩
    · exact ih.congr h (record_depsOf _ _ _) (Nat.le_of_eq hsv.symm)
    · have hr : (w.c.record x').running x = w.c.running x := by
        have : ∀ c c' : Core, c'.runs.map (·.1) = c.runs.map (·.1) → c'.running x = c.running x := by
          intro c c' h
          have e : ∀ c : Core, c.frames.map (·.rx) = c.runs.map (·.1) := by intro c; simp [Core.runs, Frame.bare, Function.comp_def]
          simp only [Core.running, e, h]
        exact this _ _ (by rw [h, h']; rfl)
      refine ⟨fun hp => ?_, fun hp => hr.trans (ih.ended hp), fun hp => ?_⟩
      · have ih := ih.has hp
        simp only [St.on, h', hr, record_depsOf]
        rw [h] at ih
        refine ⟨?_, ih.2⟩
        simp only [List.mem_cons, forall_eq_or_imp] at ih ⊢
        exact ⟨fun hy => by simp only [List.map_append, List.mem_append]; exact .inl (ih.1.1 hy), ih.1.2⟩
      · have hh := ih.has (by rw [show phase E x s (w.on (·.record x')).tr = phase E x s w.tr from rfl] at hp; rw [hp]; decide)
        have il := ih.low hp
        simp only [St.on, h', hr, record_depsOf, hsv]
        rw [h] at il hh
        refine ⟨?_, il.2⟩
        simp only [List.mem_cons, forall_eq_or_imp] at il hh ⊢
        refine ⟨fun hy v hv => ?_, il.1.2⟩
        rcases List.mem_append.mp hv with hv | hv
        · exact il.1.1 hy v hv
        · simp only [List.mem_singleton, Prod.mk.injEq] at hv
          exact absurd (hh.1.1 hy) (hv.1 ▸ hx)
  | @push w y b _ hr _ ih =>
    simp only [St.push, St.emit, St.on, phase_snoc, next]
    split
    · exact .out _ _ _
    · next hy =>
      have hr' : (∀ b' ∈ (y, (b, w.c.verOf), ([] : List (Sig × Nat))) :: w.c.runs, b'.1 ≠ x) ↔ ∀ b ∈ w.c.runs, b.1 ≠ x := by simp [hy]
      have hrun : ({ w.c with frames := ⟨y, b, [], [], w.c.verOf⟩ :: w.c.frames, untracking := false } : Core).running x = w.c.running x := by
        cases h : w.c.running x
        · exact (running_false _ _).mpr (hr'.mpr ((running_false _ _).mp h))
        · obtain ⟨b', hb, hx⟩ := (running_iff _ _).mp h
          exact (running_iff _ _).mpr ⟨b', List.mem_cons_of_mem _ hb, hx⟩
      refine ⟨fun hp => ⟨fun b' hb' hx => ?_, fun h => (ih.has hp).2 (hrun ▸ h)⟩, fun hp => hrun.trans (ih.ended hp),
        fun hp => ⟨fun b' hb' hx => ?_, fun h => (ih.low hp).2 (hrun ▸ h)⟩⟩
      · rcases List.mem_cons.mp hb' with rfl | hb'
        · exact absurd hx hy
        · exact (ih.has hp).1 b' hb' hx
      · rcases List.mem_cons.mp hb' with rfl | hb'
        · exact absurd hx hy
        · exact (ih.low hp).1 b' hb' hx
  | @commitEff w f fs e r u hs h1 h2 ih =>
    have hw := inv_steps hs hi
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    have hn := hw.nodup; have hv := hw.valid
    simp only [hruns, List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hn hv
    obtain ⟨e1, e2, e3, e4⟩ := commitEff_eq e u h1 (hv.1 e h2)
    simp only [St.emit, St.on, phase_snoc, next]
    have hsv : (w.c.commitEff e u).sver s = w.c.sver s := e2 (.ver s)
    by_cases hx : Rx.eff e = x
    · subst hx
      have hrun : (w.c.commitEff e u).running (.eff e) = false := by
        rw [running_false, e1]; intro b hb hbx
        exact hn.1 (List.mem_map.mpr ⟨b, hb, hbx.trans h2.symm⟩)
      have hmem : f.bare ∈ w.c.runs := by rw [hruns]; exact List.mem_cons_self
      have key : phase E (.eff e) s w.tr ≠ .out → PhInv (w.c.commitEff e u) (.eff e) s
          (if True ∧ phase E (.eff e) s w.tr = .sub then .done else phase E (.eff e) s w.tr) := by
        intro hp
        refine ⟨fun _ => ⟨fun b hb hbx => absurd hbx ((running_false _ _).mp hrun b hb), fun _ => ?_⟩, fun _ => hrun, fun hl => ?_⟩
        · rw [e3]; simpa [List.map_map, Function.comp_def, Frame.seen, Frame.bare] using (ih.has hp).1 _ hmem h2
        · refine ⟨fun b hb hbx => absurd hbx ((running_false _ _).mp hrun b hb), fun _ => ?_⟩
          rw [e3, hsv]
          have hl : phase E (.eff e) s w.tr = .low := by split at hl <;> simp_all
          intro v hv
          obtain ⟨⟨q, v'⟩, hq, he⟩ := List.mem_map.mp hv
          have h3 := (seen_le f (q, v'))
          rw [he] at h3; cases h3.1
          exact Nat.lt_of_le_of_lt h3.2 ((ih.low hl).1 _ hmem h2 v' hq)
      by_cases hp : phase E (.eff e) s w.tr = .out
      · simp only [hp, reduceCtorEq, and_false, ite_false]; exact .out _ _ _
      · simpa using key hp
    · simp only [hx, false_and, ite_false]
      have hrun : (w.c.commitEff e u).running x = w.c.running x := by
        have : (∀ b ∈ w.c.runs, b.1 ≠ x) ↔ ∀ b ∈ (w.c.commitEff e u).runs, b.1 ≠ x := by
          rw [e1, hruns]; simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun h => h.2, fun h => ⟨fun h' => hx (h2.symm.trans h'), h⟩⟩
        cases h : w.c.running x
        · exact (running_false _ _).mpr (this.mp ((running_false _ _).mp h))
        · cases h' : (w.c.commitEff e u).running x
          · rw [(running_false _ _).mpr (this.mpr ((running_false _ _).mp h'))] at h; cases h
          · rfl
      have hd := e4 x (fun h => hx h.symm)
      have hsub : ∀ b ∈ (w.c.commitEff e u).runs, b ∈ w.c.runs := by
        rw [e1, hruns]; exact fun b hb => List.mem_cons_of_mem _ hb
      refine ⟨fun hp => ?_, fun hp => hrun.trans (ih.ended hp), fun hp => ?_⟩
      · rw [hrun, hd]; exact ⟨fun b hb => (ih.has hp).1 b (hsub b hb), (ih.has hp).2⟩
      · rw [hrun, hd, hsv]; exact ⟨fun b hb => (ih.low hp).1 b (hsub b hb), (ih.low hp).2⟩
  | @commitDer w f fs d r u hs h1 h2 ih =>
    have hw := inv_steps hs hi
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    have hn := hw.nodup
    simp only [hruns, List.map_cons, List.nodup_cons] at hn
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := commitDer_eq d r u h1
    simp only [St.emit, St.on, phase_snoc, next]
    have hsv : (w.c.commitDer d r u).sver s = w.c.sver s := e2 (.ver s) (by simp)
    by_cases hx : Rx.der d = x
    · subst hx
      have hrun : (w.c.commitDer d r u).running (.der d) = false := by
        rw [running_false, e1]; intro b hb hbx
        exact hn.1 (List.mem_map.mpr ⟨b, hb, hbx.trans h2.symm⟩)
      have hmem : f.bare ∈ w.c.runs := by rw [hruns]; exact List.mem_cons_self
      have hwr : w.c.running (.der d) = true := (running_iff _ _).mpr ⟨_, hmem, h2⟩
      have hno : ¬ (phase E (.der d) s w.tr = .done ∨ phase E (.der d) s w.tr = .low) := by
        intro h
        have := ih.ended (h.imp id fun h => ⟨h, d, rfl⟩)
        rw [hwr] at this; cases this
      cases hp : phase E (.der d) s w.tr with
      | out => simp only [reduceCtorEq, and_false, ite_false]; exact .out _ _ _
      | done => exact absurd (.inl hp) hno
      | low => exact absurd (.inr hp) hno
      | sub =>
        simp only [and_self, ite_true]
        refine ⟨fun _ => ⟨fun b hb hbx => absurd hbx ((running_false _ _).mp hrun b hb), fun _ => ?_⟩, fun _ => hrun, fun hl => by cases hl⟩
        rw [e4]
        have := (ih.has (by rw [hp]; decide)).1 _ hmem h2
        simpa [Frame.bare] using this
    · simp only [hx, false_and, ite_false]
      have hrun : (w.c.commitDer d r u).running x = w.c.running x := by
        have : (∀ b ∈ w.c.runs, b.1 ≠ x) ↔ ∀ b ∈ (w.c.commitDer d r u).runs, b.1 ≠ x := by
          rw [e1, hruns]; simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun h => h.2, fun h => ⟨fun h' => hx (h2.symm.trans h'), h⟩⟩
        cases h : w.c.running x
        · exact (running_false _ _).mpr (this.mp ((running_false _ _).mp h))
        · cases h' : (w.c.commitDer d r u).running x
          · rw [(running_false _ _).mpr (this.mpr ((running_false _ _).mp h'))] at h; cases h
          · rfl
      have hd := e5 x (fun h => hx h.symm)
      have hsub : ∀ b ∈ (w.c.commitDer d r u).runs, b ∈ w.c.runs := by
        rw [e1, hruns]; exact fun b hb => List.mem_cons_of_mem _ hb
      refine ⟨fun hp => ?_, fun hp => hrun.trans (ih.ended hp), fun hp => ?_⟩
      · rw [hrun, hd]; exact ⟨fun b hb => (ih.has hp).1 b (hsub b hb), (ih.has hp).2⟩
      · rw [hrun, hd, hsv]; exact ⟨fun b hb => (ih.low hp).1 b (hsub b hb), (ih.low hp).2⟩
  | wrote x' v _ ih =>
    simp only [St.emit, St.on, phase_snoc, next]
    exact ih.congr rfl (by cases x <;> rfl) (Nat.le_refl _)
  | @updated w s' hs h ih =>
    simp only [St.emit, St.on, phase_snoc, next]
    have hd : (w.c.bump s').depsOf x = w.c.depsOf x := by cases x <;> rfl
    split
    · next he => subst he; exact ih.incr (inv_steps hs hi) rfl hd (by simp [Core.bump, put])
    · next he => exact ih.congr rfl hd (by simp [Core.bump, put, Ne.symm he])
  | refused s' _ h ih => simp only [St.emit, phase_snoc, next]; exact ih
  | @subscribed wp w s' i r _ hs h1 h2 ih1 ih2 =>
    simp only [St.emit, phase_snoc, next]
    split
    · next hc =>
      obtain ⟨hv, rfl, ha, _⟩ := hc
      obtain ⟨_, hf, _⟩ := h2.2 hv (by rw [ha]; simp)
      have hw := inv_steps hs hi
      have hun : wp.c.untracking = false := by
        cases h : wp.c.untracking
        · rfl
        · simp [Core.active, h] at ha
      cases hfr : wp.c.frames with
      | nil => simp [Core.active, hun, hfr] at ha
      | cons f fs =>
        have hfx : f.rx = x := by simpa [Core.active, hun, hfr] using ha
        have hruns : w.c.runs = (f.read (.ver s') (wp.c.verOf (.ver s'))).bare :: fs.map Frame.bare := by
          simp [Core.runs, hf, Core.record, hun, hfr, onTop]
        have hrx : ∀ v, (f.read (.ver s') v).rx = x ∧ Sig.ver s' ∈ (f.read (.ver s') v).reads.map (·.1) := by
          intro v; unfold Frame.read; split
          · next h => exact ⟨hfx, h⟩
          · exact ⟨hfx, by simp⟩
        have hrun : w.c.running x = true := (running_iff _ _).mpr ⟨_, hruns ▸ List.mem_cons_self, (hrx _).1⟩
        refine ⟨fun _ => ⟨fun b hb hbx => ?_, fun h => by rw [hrun] at h; cases h⟩, ?_, fun h => by cases h⟩
        · rw [hruns] at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact (hrx _).2
          · have hn := hw.nodup
            simp only [hruns, List.map_cons, List.nodup_cons] at hn
            exact absurd (List.mem_map.mpr ⟨b, hb, hbx.trans (hrx _).1.symm⟩) hn.1
        · rintro (h | ⟨h, _⟩) <;> cases h
    · exact ih2
  | started s' i r _ h1 h2 ih => simp only [St.emit, phase_snoc, next]; exact ih
  | @released w s' f hs ih =>
    simp only [St.emit, St.on, phase_snoc, next]
    have hd : (({ w.c with stop := put w.c.stop s' none } : Core).bump s').depsOf x = w.c.depsOf x := by cases x <;> rfl
    split
    · next he => subst he; exact ih.incr (inv_steps hs hi) rfl hd (by simp [Core.bump, put])
    · next he => exact ih.congr rfl hd (by simp [Core.bump, put, Ne.symm he])
  | plain ev _ h ih =>
    simp only [St.emit, phase_snoc]
    cases ev <;> first | exact ih | exact absurd h (by simp [Ev.plain])
  | create b _ ih => exact ih.congr rfl (create_depsOf _ _ _) (Nat.le_refl _)
  | kill e _ ih => exact ih.congr rfl (kill_depsOf _ _ _) (Nat.le_refl _)

/-! ### Increments during the run of an effect -/

/-- [[VersionSource]] of `s` was incremented since the last run of the effect `e` began. -/
def nextHit (e s : Nat) (p : Bool) : Ev → Bool
  | .began y => if y = .eff e then false else p
  | .updated _ s' (.ok _) _ => p || s' = s
  | .released s' _ => p || s' = s
  | _ => p

def hit (e s : Nat) (tr : List Ev) : Bool := tr.foldl (nextHit e s) false

theorem hit_snoc (e s : Nat) (tr : List Ev) (ev : Ev) : hit e s (tr ++ [ev]) = nextHit e s (hit e s tr) ev := by simp [hit]

/-- Then the run recorded, or will record, an old version. -/
def HitInv (c : Core) (e s : Nat) : Prop :=
  (∀ b ∈ c.runs, b.1 = .eff e → b.2.1.2 (.ver s) < c.sver s) ∧
  (c.running (.eff e) = false → ∀ v, (.ver s, v) ∈ c.depsOf (.eff e) → v < c.sver s)

theorem runs_keys_running {c c' : Core} (h : c'.runs.map (·.1) = c.runs.map (·.1)) (x : Rx) : c'.running x = c.running x := by
  have e : ∀ c : Core, c.frames.map (·.rx) = c.runs.map (·.1) := by intro c; simp [Core.runs, Frame.bare, Function.comp_def]
  simp only [Core.running, e, h]

theorem HitInv.congr {c c' : Core} {e s : Nat} (h : HitInv c e s) (h1 : c'.runs = c.runs)
    (h2 : c'.depsOf (.eff e) = c.depsOf (.eff e)) (h3 : c.sver s ≤ c'.sver s) : HitInv c' e s := by
  have hr := runs_keys_running (congrArg (List.map (·.1)) h1) (.eff e)
  refine ⟨fun b hb hx => Nat.lt_of_lt_of_le (h.1 b (h1 ▸ hb) hx) h3, fun hn v hv => Nat.lt_of_lt_of_le (h.2 (hr ▸ hn) v (h2 ▸ hv)) h3⟩

theorem HitInv.incr {c c' : Core} {e s : Nat} (hi : Inv c) (h1 : c'.runs = c.runs)
    (h2 : c'.depsOf (.eff e) = c.depsOf (.eff e)) (h3 : c.sver s < c'.sver s) : HitInv c' e s :=
  ⟨fun b hb _ => Nat.lt_of_le_of_lt (hi.starts b (h1 ▸ hb) _) h3, fun _ _ hv => Nat.lt_of_le_of_lt (hi.deps _ _ (h2 ▸ hv)) h3⟩

theorem hit_steps {a b : St} (h : Steps E a b) (hi : Inv a.c) (e s : Nat) (ha : hit e s a.tr = true → HitInv a.c e s) :
    hit e s b.tr = true → HitInv b.c e s := by
  induction h with
  | refl => exact ha
  | quiet g _ q ih => exact fun h => (ih h).congr q.runs (q.depsOf _) (Nat.le_of_eq (congrFun q.sver s).symm)
  | @record w x' _ ih =>
    intro hh
    have ih := ih hh
    have hsv : (w.c.record x').sver s = w.c.sver s := record_verOf w.c x' (.ver s)
    rcases record_runs w.c x' with h | ⟨y, b, l, bs, h, hx, h'⟩
    · exact ih.congr h (record_depsOf _ _ _) (Nat.le_of_eq hsv.symm)
    · have hr : (w.c.record x').running (.eff e) = w.c.running (.eff e) := runs_keys_running (by rw [h, h']; rfl) _
      unfold HitInv at ih ⊢
      simp only [St.on, h', hr, record_depsOf, hsv]
      simp only [h, List.mem_cons, forall_eq_or_imp] at ih ⊢
      exact ih
  | @push w y b _ hr _ ih =>
    intro hh
    simp only [St.push, St.emit, St.on, hit_snoc, nextHit] at hh
    split at hh
    · cases hh
    · next hy =>
      have ih := ih hh
      have hrun : (w.push y b).c.running (.eff e) = w.c.running (.eff e) := by
        simp [Core.running, St.push, St.on, St.emit, show ¬ Rx.eff e = y from fun h => hy h.symm]
      refine ⟨fun b' hb' hx => ?_, fun hn v hv => ih.2 (hrun ▸ hn) v hv⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact absurd hx hy
      · exact ih.1 b' hb' hx
  | @commitEff w f fs e' r u hs h1 h2 ih =>
    intro hh
    simp only [St.emit, St.on, hit_snoc, nextHit] at hh
    have ih := ih hh
    have hw := inv_steps hs hi
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    have hv := hw.valid
    simp only [hruns, List.mem_cons, forall_eq_or_imp] at hv
    obtain ⟨e1, e2, e3, e4⟩ := commitEff_eq e' u h1 (hv.1 e' h2)
    have hsv : (w.c.commitEff e' u).sver s = w.c.sver s := e2 (.ver s)
    have hmem : f.bare ∈ w.c.runs := by rw [hruns]; exact List.mem_cons_self
    refine ⟨fun b hb hbx => ?_, fun hn v hv => ?_⟩
    · simp only [St.on, St.emit, e1] at hb
      simp only [St.on, St.emit, hsv]
      exact ih.1 b (by rw [hruns]; exact List.mem_cons_of_mem _ hb) hbx
    · simp only [St.on, St.emit] at hn hv ⊢
      rw [hsv]
      by_cases he : e' = e
      · subst he
        rw [e3] at hv
        obtain ⟨⟨q, v'⟩, _, hq⟩ := List.mem_map.mp hv
        simp only [Frame.seen, Prod.mk.injEq] at hq
        obtain ⟨rfl, rfl⟩ := hq
        exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (ih.1 _ hmem h2)
      · have hne : Rx.eff e ≠ .eff e' := fun h => he (by cases h; rfl)
        refine ih.2 ?_ v (e4 _ hne ▸ hv)
        rw [running_false] at hn ⊢
        rw [hruns]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun h => hne (h.symm.trans h2)
        · exact hn b (by rw [e1]; exact hb)
  | @commitDer w f fs d r u hs h1 h2 ih =>
    intro hh
    simp only [St.emit, St.on, hit_snoc, nextHit] at hh
    have ih := ih hh
    have hruns : w.c.runs = f.bare :: fs.map Frame.bare := by simp [Core.runs, h1]
    obtain ⟨e1, e2, e3, e4, e5, _⟩ := commitDer_eq d r u h1
    have hsv : (w.c.commitDer d r u).sver s = w.c.sver s := e2 (.ver s) (by simp)
    refine ⟨fun b hb hbx => ?_, fun hn v hv => ?_⟩
    · simp only [St.on, St.emit, e1] at hb
      simp only [St.on, St.emit, hsv]
      exact ih.1 b (by rw [hruns]; exact List.mem_cons_of_mem _ hb) hbx
    · simp only [St.on, St.emit] at hn hv ⊢
      rw [hsv]
      refine ih.2 ?_ v (e5 (.eff e) (by simp) ▸ hv)
      rw [running_false] at hn ⊢
      rw [hruns]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun h => by have := h.symm.trans h2; cases this
      · exact hn b (by rw [e1]; exact hb)
  | wrote x v _ ih => exact fun hh => (ih (by simpa [St.emit, St.on, hit_snoc, nextHit] using hh)).congr rfl rfl (Nat.le_refl _)
  | @updated w s' hs hb ih =>
    intro hh
    simp only [St.emit, St.on, hit_snoc, nextHit, Bool.or_eq_true, decide_eq_true_eq] at hh
    by_cases he : s' = s
    · subst he; exact HitInv.incr (inv_steps hs hi) rfl rfl (by simp [St.emit, St.on, Core.bump, put])
    · exact (ih (hh.resolve_right he)).congr rfl rfl (by simp [St.emit, St.on, Core.bump, put, Ne.symm he])
  | refused s' _ h ih => exact fun hh => ih (by simpa [St.emit, hit_snoc, nextHit] using hh)
  | subscribed s' i r _ _ h1 h2 ih1 ih2 => exact fun hh => ih2 (by simpa [St.emit, hit_snoc, nextHit] using hh)
  | started s' i r _ h1 h2 ih => exact fun hh => ih (by simpa [St.emit, hit_snoc, nextHit] using hh)
  | @released w s' f hs ih =>
    intro hh
    simp only [St.emit, St.on, hit_snoc, nextHit, Bool.or_eq_true, decide_eq_true_eq] at hh
    by_cases he : s' = s
    · subst he; exact HitInv.incr (inv_steps hs hi) rfl rfl (by simp [St.emit, St.on, Core.bump, put])
    · exact (ih (hh.resolve_right he)).congr rfl rfl (by simp [St.emit, St.on, Core.bump, put, Ne.symm he])
  | plain ev _ h ih =>
    intro hh
    simp only [St.emit, hit_snoc] at hh
    cases ev <;> first | exact ih hh | exact absurd h (by simp [Ev.plain])
  | create b _ ih => exact fun hh => (ih hh).congr rfl (create_depsOf _ _ _) (Nat.le_refl _)
  | kill e' _ ih => exact fun hh => (ih hh).congr rfl (kill_depsOf _ _ _) (Nat.le_refl _)

end Pkg20StdlibReactivity06
end SvelteStdlib
