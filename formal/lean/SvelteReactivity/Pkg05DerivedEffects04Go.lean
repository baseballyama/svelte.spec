/-
  Annex D.1, package 05-derived-effects-04: `go` performs only primitive changes whose conditions hold (`go_good`), and
  the runs in progress are the same before and after an operation (`Shape`).

  Clause references: those of `Pkg05DerivedEffects04Machine.lean`.
-/
import SvelteReactivity.Pkg05DerivedEffects04Inv

namespace SvelteReactivity.Pkg05DerivedEffects04

open SvelteReactivity
open SvelteReactivity.Pkg05DerivedEffects03 (Dp Acc note stamp)

variable {V : Type} {cf : Cfg V} {lv : Nat}

/-- The runs in progress and the deriveds that are being connected are the same. -/
def Shape (st st' : St V) : Prop :=
  st'.runs.map (fun F => (F.id, F.rx, F.done)) = st.runs.map (fun F => (F.id, F.rx, F.done)) ∧ st'.recs = st.recs

theorem Shape.refl (st : St V) : Shape st st := ⟨rfl, rfl⟩

theorem Shape.trans {a b c : St V} (h1 : Shape a b) (h2 : Shape b c) : Shape a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem Shape.of_eq {st st' : St V} (h : st'.runs = st.runs) (h' : st'.recs = st.recs) : Shape st st' :=
  ⟨by rw [h], h'⟩

theorem Shape.nil {a b : St V} (h : Shape a b) (ha : a.runs = []) : b.runs = [] := by
  have := h.1; rw [ha] at this; simpa using this

theorem running_map (st : St V) : running st = (st.runs.map (fun F => (F.id, F.rx, F.done))).filterMap (fun p => p.2.1.eff?) := by
  unfold running; rw [List.filterMap_map]; rfl

theorem Shape.running {a b : St V} (h : Shape a b) : running b = running a := by
  rw [running_map, running_map, h.1]

/-- What `go` keeps: primitive changes only, and the runs in progress. -/
structure Ok (cf : Cfg V) (lv : Nat) (st st' : St V) : Prop where
  steps : Steps cf lv st st'
  shape : Shape st st'

theorem Ok.refl (st : St V) : Ok cf lv st st := ⟨.refl, .refl st⟩

theorem Ok.trans {a b c : St V} (h1 : Ok cf lv a b) (h2 : Ok cf lv b c) : Ok cf lv a c :=
  ⟨h1.steps.trans h2.steps, h1.shape.trans h2.shape⟩

theorem Ok.mono {l l' : Nat} (hl : l ≤ l') {a b : St V} (h : Ok cf l a b) : Ok cf l' a b := ⟨h.steps.mono hl, h.shape⟩

theorem Steps.inv {a b : St V} (h : Steps cf lv a b) (ha : InvE a) : InvE b := h.keep (fun _ _ => mic_invE) ha

theorem Ok.inv {a b : St V} (h : Ok cf lv a b) (ha : InvE a) : InvE b := h.steps.inv ha

/-- A primitive change that touches neither the runs nor `recs`. -/
theorem Mic.ok {a b : St V} (m : Mic cf lv a b) (h : b.runs = a.runs) (h' : b.recs = a.recs) : Ok cf lv a b :=
  ⟨m.one, .of_eq h h'⟩

/-! ### Properties of effects that last -/

theorem fset_get {α β : Type} (f : Nat → α) (e : Nat) (r : α) (p : α → β) (h : p r = p (f e)) (x : Nat) :
    p (fset f e r x) = p (f x) := by
  by_cases hx : x = e
  · subst hx; simpa using h
  · rw [fset_ne _ _ hx]

/-- What a primitive change keeps for each effect that exists: the effect, its kind, its maker, that it is destroyed;
  and the log grows. -/
structure Mono (st st' : St V) : Prop where
  ne : st.ne ≤ st'.ne
  nd : st.nd ≤ st'.nd
  nr : st.nr ≤ st'.nr
  wv : st.wv ≤ st'.wv
  kind : ∀ e, e < st.ne → (st'.effs e).kind = (st.effs e).kind
  fn : ∀ e, e < st.ne → (st'.effs e).fn = (st.effs e).fn
  maker : ∀ e, e < st.ne → (st'.effs e).maker = (st.effs e).maker
  dead : ∀ e, e < st.ne → (st.effs e).dead = true → (st'.effs e).dead = true
  log : ∃ l, st'.log = st.log ++ l

theorem Mono.refl (st : St V) : Mono st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, [], by simp⟩

theorem Mono.trans {a b c : St V} (h1 : Mono a b) (h2 : Mono b c) : Mono a c := by
  refine ⟨Nat.le_trans h1.ne h2.ne, Nat.le_trans h1.nd h2.nd, Nat.le_trans h1.nr h2.nr, Nat.le_trans h1.wv h2.wv, ?_, ?_, ?_, ?_, ?_⟩
  · intro e h; rw [h2.kind e (Nat.lt_of_lt_of_le h h1.ne), h1.kind e h]
  · intro e h; rw [h2.fn e (Nat.lt_of_lt_of_le h h1.ne), h1.fn e h]
  · intro e h; rw [h2.maker e (Nat.lt_of_lt_of_le h h1.ne), h1.maker e h]
  · intro e h hd; exact h2.dead e (Nat.lt_of_lt_of_le h h1.ne) (h1.dead e h hd)
  · obtain ⟨l1, e1⟩ := h1.log; obtain ⟨l2, e2⟩ := h2.log; exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

/-- A change of the record of one effect. -/
theorem Mono.setE {st st' : St V} (e : Nat) (r : ER V) (he : st'.effs = fset st.effs e r) (h1 : r.kind = (st.effs e).kind)
    (h2 : r.fn = (st.effs e).fn) (h3 : r.maker = (st.effs e).maker) (h4 : (st.effs e).dead = true → r.dead = true)
    (hne : st'.ne = st.ne) (hnd : st'.nd = st.nd) (hnr : st.nr ≤ st'.nr) (hwv : st'.wv = st.wv)
    (hl : ∃ l, st'.log = st.log ++ l) : Mono st st' := by
  refine ⟨by omega, by omega, hnr, by omega, ?_, ?_, ?_, ?_, hl⟩
  · intro x _; rw [he]; exact fset_get _ _ _ (fun r : ER V => r.kind) h1 x
  · intro x _; rw [he]; exact fset_get _ _ _ (fun r : ER V => r.fn) h2 x
  · intro x _; rw [he]; exact fset_get _ _ _ (fun r : ER V => r.maker) h3 x
  · intro x _ hd; rw [he]; by_cases hx : x = e
    · subst hx; simpa using h4 hd
    · rwa [fset_ne _ _ hx]

theorem Mono.of {st st' : St V} (he : st'.effs = st.effs) (hne : st'.ne = st.ne) (hnd : st.nd ≤ st'.nd) (hnr : st.nr ≤ st'.nr)
    (hwv : st.wv ≤ st'.wv) (hl : ∃ l, st'.log = st.log ++ l) : Mono st st' :=
  ⟨by omega, hnd, hnr, hwv, fun _ _ => by rw [he], fun _ _ => by rw [he], fun _ _ => by rw [he], fun _ _ h => by rwa [he], hl⟩

theorem ownS_mono (tr : Bool) (s : Sig) (st : St V) : Mono st (ownS tr s st) := by
  unfold ownS; split
  · exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, rfl⟩
  · exact .refl _

theorem mic_monoS {st st' : St V} (m : Mic cf lv st st') : Mono st st' := by
  have L : ∃ l, st.log = st.log ++ l := ⟨[], by simp⟩
  cases m with
  | note e h => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, rfl⟩
  | setSrc i v => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) ⟨_, rfl⟩
  | newSrc tr v =>
    exact Mono.trans (b := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 })
      (.of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L) (ownS_mono _ _ _)
  | newDer tr fn ae =>
    exact Mono.trans (b := { st with ders := fset st.ders st.nd { fn := fn, owner := ae }, nd := st.nd + 1 })
      (.of rfl rfl (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) L) (ownS_mono _ _ _)
  | newEff kind fn c _ =>
    have hne : ∀ x, x < st.ne → (newEff kind fn c st).effs x = st.effs x := fun x hx => fset_ne _ _ (by omega)
    exact ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun x hx => by rw [hne x hx], fun x hx => by rw [hne x hx],
      fun x hx => by rw [hne x hx], fun x hx h => by rwa [hne x hx], _, rfl⟩
  | attach p e _ =>
    unfold attach; split
    · exact .setE _ _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl L
    · exact .refl _
  | track s =>
    unfold track; split
    · exact .refl _
    · exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, rfl⟩
  | stamp s => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | beginD d h => exact .of rfl rfl (Nat.le_refl _) (Nat.le_succ _) (Nat.le_refl _) ⟨_, rfl⟩
  | beginE e h hd ht => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_succ _) rfl ⟨_, rfl⟩
  | commitE e F rest h hx _ =>
    unfold commitE; split
    · exact .refl _
    · exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl L
  | commitD d F rest h hx => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | popRun => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | setVal d r _ =>
    unfold setVal; split
    · exact .refl _
    · exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) L
  | addReact rx s =>
    unfold addReact; repeat' split
    · exact .refl _
    · exact .refl _
    · exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | delReact rx k => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | disconnect k => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, rfl⟩
  | connect d => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, rfl⟩
  | beginRec d => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, rfl⟩
  | endRec => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | takeTd e h ht => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl ⟨_, rfl⟩
  | takeTdDead e ht _ => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl ⟨_, rfl⟩
  | setTd e F rest p hr hx hd => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl ⟨_, rfl⟩
  | endDead e F rest hr hx hd => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ⟨_, List.append_assoc _ _ _⟩
  | suspE e ht => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl ⟨_, rfl⟩
  | clearKids e => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl L
  | detach e => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl L
  | clearDeps e _ => exact .setE e _ rfl rfl rfl rfl id rfl rfl (Nat.le_refl _) rfl L
  | markDead e ht _ hr =>
    unfold markDead; split
    · exact .refl _
    · exact .setE e _ rfl rfl rfl rfl (fun _ => rfl) rfl rfl (Nat.le_refl _) rfl ⟨_, rfl⟩
  | popOwned d e h => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | beginRound h => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | endTrav h => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L
  | reach e h => exact .of rfl rfl (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) L

theorem Steps.monoS {st st' : St V} (h : Steps cf lv st st') : Mono st st' := by
  induction h with
  | refl => exact .refl _
  | snoc _ m ih => exact ih.trans (mic_monoS m)

/-- Effect `e` has no teardown function, has run, is not running and is not suspended: code (level 0) does not change
  this. -/
def Quiet (st : St V) (e : Nat) : Prop :=
  ((st.effs e).td = none ∧ (st.effs e).pending = false ∧ (st.effs e).susp = false ∧ e < st.ne) ∧ e ∉ running st

theorem quiet_set {st st' : St V} {e x : Nat} {r : ER V} (he : st'.effs = fset st.effs x r) (hn : st'.ne = st.ne)
    (hr : running st' = running st)
    (h1 : (st.effs x).td = none → r.td = none)
    (h2 : (st.effs x).pending = false → r.pending = false)
    (h3 : (st.effs x).td = none → (st.effs x).susp = false → r.susp = false) (h : Quiet st e) : Quiet st' e := by
  unfold Quiet at *
  rw [he, hn, hr]
  by_cases hx : e = x
  · subst hx; simp only [fset_same]; exact ⟨⟨h1 h.1.1, h2 h.1.2.1, h3 h.1.1 h.1.2.2.1, h.1.2.2.2⟩, h.2⟩
  · rw [fset_ne _ _ hx]; exact h

theorem quiet_same {st st' : St V} {e : Nat} (he : st'.effs = st.effs) (hn : st'.ne = st.ne)
    (hr : ∀ x, x ∈ running st' → x ∈ running st) (h : Quiet st e) : Quiet st' e := by
  unfold Quiet at *; rw [he, hn]; exact ⟨h.1, fun hx => h.2 (hr e hx)⟩

theorem ownS_running (tr : Bool) (s : Sig) (st : St V) : running (ownS tr s st) = running st := by
  unfold ownS; split
  · rename_i F rest hr; simp [running, hr, St.emit, List.filterMap_cons]
  · rfl

theorem ownS_effs (tr : Bool) (s : Sig) (st : St V) : (ownS tr s st).effs = st.effs ∧ (ownS tr s st).ne = st.ne := by
  unfold ownS; split <;> exact ⟨rfl, rfl⟩

theorem track_running (s : Sig) (st : St V) : running (track s st) = running st := by
  unfold track; split
  · rfl
  · rename_i F rest hr; simp [running, hr, St.emit, List.filterMap_cons]

theorem stampS_running (s : Sig) (v : Nat) (st : St V) : running (stampS s v st) = running st :=
  onTop_running (fun F => { F with acc := stamp F.acc s (some v) }) (fun _ => rfl) st.runs

theorem popRun_running (st : St V) : ∀ x, x ∈ running (popRun st) → x ∈ running st :=
  fun _ h => ((List.tail_sublist _).filterMap _).subset h

theorem mic_quiet {st st' : St V} (m : Mic cf 0 st st') {e : Nat} (h : Quiet st e) : Quiet st' e := by
  cases m with
  | newSrc tr v =>
    exact quiet_same (ownS_effs _ _ _).1 (ownS_effs _ _ _).2 (fun x hx => by unfold newSrc at hx; rwa [ownS_running] at hx) h
  | newDer tr fn ae =>
    exact quiet_same (ownS_effs _ _ _).1 (ownS_effs _ _ _).2 (fun x hx => by unfold newDer at hx; rwa [ownS_running] at hx) h
  | newEff kind fn c _ =>
    have hne : (newEff kind fn c st).effs e = st.effs e := fset_ne _ _ (by have := h.1.2.2.2; omega)
    unfold Quiet; rw [hne]; exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, Nat.lt_succ_of_lt h.1.2.2.2⟩, h.2⟩
  | attach p a _ =>
    unfold attach; split
    · exact quiet_set rfl rfl rfl id id (fun _ h => h) h
    · exact h
  | track s =>
    refine quiet_same ?_ ?_ (fun x hx => by rwa [track_running] at hx) h <;> (unfold track; split <;> rfl)
  | stamp s => exact quiet_same (st := st) rfl rfl (fun x hx => by rwa [stampS_running] at hx) h
  | beginD d hd => exact quiet_same rfl rfl (fun x hx => hx) h
  | beginE a hm hd ht =>
    have hae : e ≠ a := by
      rintro rfl
      rcases hm with hm | ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [h.1.2.1] at hm; cases hm
      · rw [h.1.2.2.1] at hm; cases hm
      · omega
    unfold Quiet
    rw [show (beginE a st).effs = fset st.effs a _ from rfl, fset_ne _ _ hae]
    refine ⟨h.1, fun hx => ?_⟩
    rw [running_cons { id := st.nr, rx := .eff a } st.runs _ rfl] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hae (by simpa [Rx.eff?] using hx)
    · exact h.2 hx
  | commitE a F rest hr hx _ =>
    unfold commitE; split
    · exact h
    · exact quiet_set (st := st) (x := a) rfl rfl (onTop_running (fun F => { F with done := true }) (fun _ => rfl) st.runs) id id (fun _ h => h) h
  | popRun => exact quiet_same (st := st) rfl rfl (popRun_running st) h
  | setVal d r _ => unfold setVal; split <;> exact h
  | addReact rx s => unfold addReact; repeat' split
                     all_goals exact h
  | takeTd a hl ht => omega
  | takeTdDead a ht _ => exact quiet_set (x := a) rfl rfl rfl (fun _ => rfl) id (fun _ h => h) h
  | setTd a F rest p hr hx hd =>
    have hae : e ≠ a := by
      rintro rfl; apply h.2; rw [running_cons F rest st hr, hx]; simp [Rx.eff?]
    unfold Quiet; rw [show (setTd a F.id p st).effs = fset st.effs a _ from rfl, fset_ne _ _ hae]
    exact ⟨h.1, fun hx => h.2 (popRun_running st e hx)⟩
  | endDead a F rest hr hx hd => exact quiet_same (st := st) rfl rfl (popRun_running st) h
  | suspE a ht =>
    refine quiet_set (x := a) rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun h' _ => ?_) h
    rw [h'] at ht; cases ht
  | clearKids a => exact quiet_set (x := a) rfl rfl rfl id id (fun _ h => h) h
  | detach a => exact quiet_set (x := a) rfl rfl rfl id id (fun _ h => h) h
  | clearDeps a _ => exact quiet_set (x := a) rfl rfl rfl id id (fun _ h => h) h
  | markDead a ht _ hr =>
    unfold markDead; split
    · exact h
    · exact quiet_set (x := a) rfl rfl rfl (fun _ => rfl) id (fun _ h => h) h
  | beginRound hl => omega
  | endTrav hl => omega
  | reach a hl => omega
  | _ => exact h

theorem Steps.quiet {st st' : St V} (h : Steps cf 0 st st') {e : Nat} (hq : Quiet st e) : Quiet st' e :=
  h.keep (P := fun s => Quiet s e) (fun _ _ m hq => mic_quiet m hq) hq

/-! ### The operations -/

/-- What performs the primitive changes of an operation (see `Mic`). -/
def lvl : Task V → Nat
  | .users _ => 1
  | .trav _ => 2
  | .round | .flush => 3
  | .runE _ _ w => if w = .dirty then 1 else 0
  | .tear _ _ w => if w then 1 else 0
  | _ => 0

/-- What the callers of an operation provide. -/
def Pre : Task V → St V → Prop
  | .runE _ e .resume, st => e < st.ne ∧ ∃ d, d ∈ st.recs ∧ (st.effs e).maker = some d
  | .runE _ _ .dirty, st => st.runs = []
  | .evalD _ d, st => d < st.nd
  | .tear _ e w, st => w = false → Ev.destroying e ∈ st.log
  | .destroy _ e, st => (st.effs e).kind = .root → (st.effs e).dead = false → Ev.stop e ∈ st.log ∨ Ev.failed e ∈ st.log
  | .resume _ es, st => ∃ d, d ∈ st.recs ∧ ∀ e, e ∈ es → e < st.ne ∧ (st.effs e).maker = some d
  | .trav _, st | .users _, st | .round, st | .flush, st => st.runs = []
  | _, _ => True

/-- An event of the log of `b` that is not in that of `a`, a state before it. -/
def New (a b : St V) (x : Ev V) : Prop := ∃ l, b.log = a.log ++ l ∧ x ∈ l

theorem New.left {a b c : St V} {x : Ev V} (h : New a b x) (m : Mono b c) : New a c x := by
  obtain ⟨l, hl, hx⟩ := h; obtain ⟨l', hl'⟩ := m.log
  exact ⟨l ++ l', by rw [hl', hl, List.append_assoc], List.mem_append_left _ hx⟩

theorem New.right {a b c : St V} {x : Ev V} (m : Mono a b) (h : New b c x) : New a c x := by
  obtain ⟨l, hl, hx⟩ := h; obtain ⟨l', hl'⟩ := m.log
  exact ⟨l' ++ l, by rw [hl, hl', List.append_assoc], List.mem_append_right _ hx⟩

theorem New.last {a b : St V} {x : Ev V} (h : b.log = a.log ++ [x]) : New a b x := ⟨_, h, List.mem_singleton.mpr rfl⟩

theorem New.mem {a b : St V} {x : Ev V} (h : New a b x) : x ∈ b.log := by
  obtain ⟨l, hl, hx⟩ := h; rw [hl]; exact List.mem_append_right _ hx

theorem Mono.mem {a b : St V} {x : Ev V} (m : Mono a b) (h : x ∈ a.log) : x ∈ b.log := by
  obtain ⟨l, hl⟩ := m.log; rw [hl]; exact List.mem_append_left _ h

/-- What an operation that completes normally has done between `st` and `st'`. -/
def Post : Task V → St V → St V → Prop
  | .tear _ e _, _, st' => (st'.effs e).td = none
  | .destroy _ e, _, st' => (st'.effs e).dead = true
  | .destroyOwned _ d, _, st' => (st'.ders d).owned = []
  | .runE _ e w, st, st' => (∃ r, New st st' (.start e r)) ∨ (st'.effs e).dead = true ∨ ready w (st'.effs e) = false
  | _, _, _ => True

/-- The contract of the operations. -/
def Good (cf : Cfg V) (rec : Task V → St V → Res V) : Prop :=
  ∀ t st, InvE st → Pre t st → Ok cf (lvl t) st (rec t st).1 ∧ ∀ o st', rec t st = (st', .ok o) → Post t st st'

theorem andThen_ok {st : St V} {r : Res V} {f : Out V → St V → Res V} (h : Ok cf lv st r.1)
    (hf : ∀ o st1, r = (st1, .ok o) → Ok cf lv st1 (f o st1).1) : Ok cf lv st (andThen r f).1 := by
  obtain ⟨st1, x | o⟩ := r
  · exact h
  · exact h.trans (hf o st1 rfl)

theorem andThen_eq {r : Res V} {f : Out V → St V → Res V} {st' : St V} {o : Out V} (h : andThen r f = (st', .ok o)) :
    ∃ o1 st1, r = (st1, .ok o1) ∧ f o1 st1 = (st', .ok o) := by
  obtain ⟨st1, x | o1⟩ := r
  · cases h
  · exact ⟨o1, st1, rfl, h⟩

theorem noteOk (st : St V) {e : Ev V} (h : plain e = true) : Ok cf lv st (st.emit e) := (Mic.note e h).ok rfl rfl

theorem ownS_shape (tr : Bool) (s : Sig) (st : St V) : Shape st (ownS tr s st) := by
  unfold ownS; split
  · rename_i F rest hr; exact ⟨by simp [St.emit, hr], rfl⟩
  · exact .refl _

theorem track_shape (s : Sig) (st : St V) : Shape st (track s st) := by
  unfold track; split
  · exact .refl _
  · rename_i F rest hr; exact ⟨by simp [St.emit, hr], rfl⟩

theorem stamp_shape (s : Sig) (v : Nat) (st : St V) : Shape st (stampS s v st) := by
  refine ⟨?_, rfl⟩
  show (onTop _ st.runs).map _ = _
  cases st.runs <;> rfl

theorem setVal_ok (d : Nat) (r : Except (Err V) V) (st : St V) (h : d < st.nd) : Ok cf lv st (setVal cf d r st) := by
  refine ⟨(Mic.setVal d r h).one, ?_⟩
  unfold setVal; split
  · exact .refl _
  · exact .of_eq rfl rfl

theorem addReact_ok (rx : Rx) (s : Sig) (st : St V) : Ok cf lv st (addReact rx s st) := by
  refine ⟨(Mic.addReact rx s).one, ?_⟩
  unfold addReact; repeat' split
  all_goals exact .of_eq rfl rfl

theorem addReacts_ok (rx : Rx) (ss : List Sig) : ∀ st : St V, Ok cf lv st (addReacts rx ss st) := by
  induction ss with
  | nil => intro st; exact .refl st
  | cons s ss ih => intro st; exact (addReact_ok rx s st).trans (ih _)

theorem attach_ok (p : Option Nat) (e : Nat) (st : St V) (h : e < st.ne) : Ok cf lv st (attach p e st) := by
  refine ⟨(Mic.attach p e h).one, ?_⟩
  unfold attach; split <;> exact .of_eq rfl rfl

/-- CommitDependencies keeps the runs in progress, but for the mark of the innermost one. -/
theorem commitE_runs {e : Nat} {F : Run} {rest : List Run} {st : St V} (h : st.runs = F :: rest) :
    ∃ G, (commitE e F st).runs = G :: rest ∧ G.id = F.id ∧ G.rx = F.rx ∧ G.acc = F.acc ∧ G.own = F.own ∧
      (commitE e F st).recs = st.recs ∧ ((st.effs e).dead = false → G.done = true) := by
  unfold commitE; split
  · rename_i hd; exact ⟨F, h, rfl, rfl, rfl, rfl, rfl, fun h => by rw [hd] at h; cases h⟩
  · exact ⟨{ F with done := true }, by simp [St.setE, h, onTop], rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem markDead_ok {e : Nat} {st : St V} (ht : (st.effs e).td = none) (hy : Ev.destroying e ∈ st.log)
    (hr : (st.effs e).kind = .root → (st.effs e).dead = false → Ev.stop e ∈ st.log ∨ Ev.failed e ∈ st.log) :
    Ok cf lv st (markDead e st) := by
  refine ⟨(Mic.markDead e ht (fun _ => hy) hr).one, ?_⟩
  unfold markDead; split <;> exact .of_eq rfl rfl

/-- The innermost run at the end of what it called. -/
theorem shape_top {b c : St V} {F0 : Run} {rest0 : List Run} (ha : b.runs = F0 :: rest0)
    (h : Shape b c) : ∃ F rest, c.runs = F :: rest ∧ F.id = F0.id ∧ F.rx = F0.rx ∧ F.done = F0.done ∧
      rest.map (fun F => (F.id, F.rx, F.done)) = rest0.map (fun F => (F.id, F.rx, F.done)) := by
  have := h.1; rw [ha] at this
  cases hc : c.runs with
  | nil => rw [hc] at this; simp at this
  | cons F rest =>
    rw [hc] at this; simp at this
    exact ⟨F, rest, rfl, this.1.1, this.1.2.1, this.1.2.2, by simpa using this.2⟩

/-- When the innermost run ends, the runs in progress are those from before it. -/
theorem shape_pop {a b c : St V} {F0 : Run} (ha : b.runs = F0 :: a.runs)
    (hr : b.recs = a.recs) (h : Shape b c) : Shape a (popRun c) := by
  obtain ⟨F, rest, hc, _, _, _, hm⟩ := shape_top ha h
  exact ⟨by show c.runs.tail.map _ = _; rw [hc]; exact hm, by rw [← hr]; exact h.2⟩

theorem Pre.of_mono {st st' : St V} {e : Nat} (hm : Mono st st') (hi : InvE st)
    (h : (st.effs e).kind = .root → (st.effs e).dead = false → Ev.stop e ∈ st.log ∨ Ev.failed e ∈ st.log)
    (hd : (st.effs e).dead = false) :
    (st'.effs e).kind = .root → (st'.effs e).dead = false → Ev.stop e ∈ st'.log ∨ Ev.failed e ∈ st'.log := by
  have hlt : e < st.ne := by
    apply Nat.lt_of_not_le; intro hle; rw [hi.fresh e hle] at hd; cases hd
  intro hk _
  rw [hm.kind e hlt] at hk
  obtain ⟨l, hl⟩ := hm.log
  rw [hl]
  exact (h hk hd).imp (List.mem_append_left _) (List.mem_append_left _)

theorem good_tear {rec : Task V → St V → Res V} (H : Good cf rec) (c : Ctx) (e : Nat) (w : Bool) (st : St V)
    (hi : InvE st) (hy : w = false → Ev.destroying e ∈ st.log) : Ok cf (lvl (.tear c e w : Task V)) st (body cf rec (.tear c e w) st).1 ∧
      ∀ o st', body cf rec (.tear c e w) st = (st', .ok o) → (st'.effs e).td = none := by
  unfold body; dsimp only
  split
  · rename_i ht; exact ⟨.refl st, fun o st' h => by cases h; exact ht⟩
  · rename_i p ht
    have hs : (st.effs e).td.isSome = true := by rw [ht]; rfl
    have hlt : e < st.ne := by
      apply Nat.lt_of_not_le; intro hle; rw [hi.deadTd e (hi.fresh e hle)] at ht; cases ht
    have hnr : e ∉ running st := fun hr => by rw [(hi.runs e hr).2.2.2] at ht; cases ht
    have hnp : (st.effs e).pending = false := by
      cases hp : (st.effs e).pending with
      | false => rfl
      | true => rw [(hi.pend e hp).1] at ht; cases ht
    have hns : (st.effs e).susp = false := by
      cases hp : (st.effs e).susp with
      | false => rfl
      | true => rw [hi.susp e hp] at ht; cases ht
    have h1 : Ok cf (lvl (.tear c e w : Task V)) st (if w then takeTd e st else takeTdDead e st) ∧
        Quiet (if w then takeTd e st else takeTdDead e st) e := by
      cases w with
      | true => exact ⟨(Mic.takeTd e (Nat.le_refl 1) hs).ok rfl rfl,
          ⟨by simp [takeTd, St.setE, St.emit], by simpa [takeTd, St.setE, St.emit] using hnp,
            by simpa [takeTd, St.setE, St.emit] using hns, hlt⟩, hnr⟩
      | false => exact ⟨(Mic.takeTdDead e hs (hy rfl)).ok rfl rfl,
          ⟨by simp [takeTdDead, St.setE, St.emit], by simpa [takeTdDead, St.setE, St.emit] using hnp,
            by simpa [takeTdDead, St.setE, St.emit] using hns, hlt⟩, hnr⟩
    have h2 := (H (.exec (ctxT c) p) _ (h1.1.inv hi) trivial).1
    exact ⟨h1.1.trans (h2.mono (Nat.zero_le _)), fun o st' h => by
      have := (h2.steps.quiet h1.2).1.1; rw [h] at this; exact this⟩

theorem good_runE {rec : Task V → St V → Res V} (H : Good cf rec) (c : Ctx) (e : Nat) (w : Why) (st : St V)
    (hi : InvE st) (hp : Pre (.runE c e w : Task V) st) :
    Ok cf (lvl (.runE c e w : Task V)) st (body cf rec (.runE c e w) st).1 ∧
      ∀ o st', body cf rec (.runE c e w) st = (st', .ok o) → Post (.runE c e w : Task V) st st' := by
  have K : ∀ {r : Res V}, Ok cf (lvl (.runE c e w : Task V)) st r.1 ∧ ((∃ x, New st r.1 (.start e x)) ∨
      (r.1.effs e).dead = true ∨ ready w (r.1.effs e) = false ∨ ∃ x, r.2 = .error x) →
      Ok cf (lvl (.runE c e w : Task V)) st r.1 ∧ ∀ o st', r = (st', .ok o) → Post (.runE c e w : Task V) st st' := by
    intro r h
    refine ⟨h.1, fun o st' hr => ?_⟩
    subst hr
    rcases h.2 with h | h | h | ⟨x, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · cases h
  have KE : ∀ {r : Res V} {f : Out V → St V → Res V}, Ok cf (lvl (.runE c e w : Task V)) st r.1 →
      (∀ o s, r = (s, .ok o) → Ok cf (lvl (.runE c e w : Task V)) st s → Ok cf (lvl (.runE c e w : Task V)) st (f o s).1 ∧
        ((∃ x, New st (f o s).1 (.start e x)) ∨ ((f o s).1.effs e).dead = true ∨ ready w ((f o s).1.effs e) = false ∨
          ∃ x, (f o s).2 = .error x)) →
      Ok cf (lvl (.runE c e w : Task V)) st (andThen r f).1 ∧ ((∃ x, New st (andThen r f).1 (.start e x)) ∨
        ((andThen r f).1.effs e).dead = true ∨ ready w ((andThen r f).1.effs e) = false ∨ ∃ x, (andThen r f).2 = .error x) := by
    intro r f h hf
    obtain ⟨s, x | o⟩ := r
    · exact ⟨h, .inr (.inr (.inr ⟨x, rfl⟩))⟩
    · exact hf o s rfl h
  apply K
  unfold body; dsimp only
  split
  · rename_i hdd; exact ⟨.refl st, .inr (.inl hdd)⟩
  rename_i hdf
  have k1 : Ok cf 0 st (clearKids e (st.emit (.rerun e))) := (noteOk st rfl).trans ((Mic.clearKids e).ok rfl rfl)
  have hL : ∀ {a b : St V}, Ok cf 0 a b → Ok cf (lvl (.runE c e w : Task V)) a b := fun h => h.mono (Nat.zero_le _)
  have k2 := (H (.destroyL ⟨some e, c.ar, c.td⟩ (st.effs e).kids) _ (k1.inv hi) trivial).1
  refine KE ((hL k1).trans (hL k2)) (fun o2 s2 e2 k12 => ?_)
  rw [e2] at k2
  have i2 := k2.inv (k1.inv hi)
  have k3 : Ok cf (lvl (.runE c e w : Task V)) s2
      (if w = .dirty then rec (.tear ⟨some e, c.ar, c.td⟩ e true) s2 else (s2, .ok .unit)).1 := by
    split
    · rename_i hw; subst hw; exact (H (.tear ⟨some e, c.ar, c.td⟩ e true) s2 i2 (fun h => by cases h)).1
    · exact .refl s2
  refine KE (k12.trans k3) (fun o3 s3 e3 k13 => ?_)
  have i3 := k13.inv hi
  split
  · rename_i hr; exact ⟨k13, .inr (.inr (.inl (by simpa using hr)))⟩
  rename_i hr
  have hr : ready w (s3.effs e) = true := by simpa using hr
  have ht : (s3.effs e).td = none := by
    unfold ready at hr
    cases w with
    | first => exact (i3.pend e (by simp at hr; exact hr.2)).1
    | resume => exact i3.susp e (by simp at hr; exact hr.2)
    | dirty =>
      rw [ite_eq_left rfl] at e3
      exact (H (.tear ⟨some e, c.ar, c.td⟩ e true) s2 i2 (fun h => by cases h)).2 o3 s3 e3
  have hd3 : (s3.effs e).dead = false := by
    unfold ready at hr; cases h : (s3.effs e).dead <;> simp_all
  have hmono : Mono st s3 := k13.steps.monoS
  have hsh : Shape st s3 := k13.shape
  have hmay : MayRun (lvl (.runE c e w : Task V)) s3 e := by
    unfold ready at hr; rw [hd3] at hr
    cases w with
    | first => exact .inl (by simpa using hr)
    | resume =>
      obtain ⟨hlt, d, hd, hm⟩ := hp
      exact .inr (.inl ⟨by simpa using hr, d, by rw [hsh.2]; exact hd, by rw [hmono.maker e hlt]; exact hm⟩)
    | dirty =>
      have hr' : (s3.effs e).deps ≠ [] ∧ (s3.effs e).pending = false := by simpa using hr
      exact .inr (.inr ⟨Nat.le_refl 1, hr'.1, hsh.nil hp, hr'.2⟩)
  have m4 : Mic cf (lvl (.runE c e w : Task V)) s3 (beginE e s3) := .beginE e hmay hd3 ht
  have i4 := mic_invE m4 i3
  have k5 := (H (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) _ i4 trivial).1
  generalize hq : rec (.exec (ctxE c e (st.effs e).kind) (st.effs e).fn) (beginE e s3) = q at k5 ⊢
  have hb : (beginE e s3).runs = { id := s3.nr, rx := .eff e } :: s3.runs := rfl
  obtain ⟨F, rest, hF, hid, hrx, hdn, hrest⟩ := shape_top hb k5.shape
  rw [hF]; dsimp only
  have k6 : Steps cf 0 q.1 (commitE e F q.1) := (Mic.commitE e F rest hF hrx hdn).one
  obtain ⟨G, hG, hGi, hGx, _, _, hGr, _⟩ := commitE_runs (e := e) hF
  have k7 : ∀ r1 : Res V, r1 = (if (q.1.effs e).dead then (commitE e F q.1, .ok .unit)
      else rec (.drop ⟨some e, c.ar, c.td⟩ (.eff e) (leaves (q.1.effs e).deps F.acc))
        (addReacts (.eff e) (F.acc.map (·.1)) (commitE e F q.1))) → Ok cf 0 (commitE e F q.1) r1.1 := by
    intro r1 h; subst h; split
    · exact .refl _
    · have k := addReacts_ok (cf := cf) (lv := 0) (.eff e) (F.acc.map (·.1)) (commitE e F q.1)
      exact k.trans (H (.drop _ _ _) _ (k.inv (k6.inv (k5.inv i4))) trivial).1
  generalize hr1 : (if (q.1.effs e).dead then ((commitE e F q.1, .ok .unit) : Res V)
      else rec (.drop ⟨some e, c.ar, c.td⟩ (.eff e) (leaves (q.1.effs e).deps F.acc))
        (addReacts (.eff e) (F.acc.map (·.1)) (commitE e F q.1))) = r1
  have k7 := k7 r1 hr1.symm
  have k8 : Steps cf 0 (beginE e s3) r1.1 := k5.steps.trans (k6.trans k7.steps)
  obtain ⟨F', rest', hF', hid', hrx', _, hrest'⟩ := shape_top hG k7.shape
  have hid' : F'.id = s3.nr := hid'.trans (hGi.trans hid)
  have hrx' : F'.rx = .eff e := hrx'.trans (hGx.trans hrx)
  have hsp : Shape s3 (popRun r1.1) :=
    ⟨by show r1.1.runs.tail.map _ = _; rw [hF']; exact hrest'.trans hrest, k7.shape.2.trans (hGr.trans k5.shape.2)⟩
  have hpop : Ok cf (lvl (.runE c e w : Task V)) s3 (popRun r1.1) :=
    ⟨(m4.one.trans (k8.mono (Nat.zero_le _))).snoc .popRun, hsp⟩
  have hNp : ∃ x, New st (popRun r1.1) (.start e x) :=
    ⟨s3.nr, New.right hmono ((New.last rfl : New s3 (beginE e s3) _).left (k8.monoS.trans (mic_monoS (cf := cf) (lv := 0) .popRun)))⟩
  split
  · exact ⟨k13.trans hpop, .inl hNp⟩
  · exact ⟨k13.trans hpop, .inl hNp⟩
  · split
    · rename_i p _ _ hd
      have m : Mic cf (lvl (.runE c e w : Task V)) r1.1 (endDead e F'.id r1.1) := .endDead e F' rest' hF' hrx' hd
      rw [hid'] at m
      have k9 : Ok cf (lvl (.runE c e w : Task V)) s3 (endDead e s3.nr r1.1) :=
        ⟨(m4.one.trans (k8.mono (Nat.zero_le _))).snoc m, hsp⟩
      have k10 := hL (H (.exec (ctxT c) p) _ (k9.inv i3) trivial).1
      refine ⟨k13.trans (k9.trans k10), .inl ⟨s3.nr, New.right hmono ?_⟩⟩
      exact (New.last rfl : New s3 (beginE e s3) _).left (k8.monoS.trans ((mic_monoS m).trans k10.steps.monoS))
    · rename_i p _ _ hd
      have m : Mic cf (lvl (.runE c e w : Task V)) r1.1 (setTd e F'.id p r1.1) :=
        .setTd e F' rest' p hF' hrx' (by simpa using hd)
      rw [hid'] at m
      refine ⟨k13.trans ⟨(m4.one.trans (k8.mono (Nat.zero_le _))).snoc m, hsp⟩, .inl ?_⟩
      exact ⟨s3.nr, New.right hmono ((New.last rfl : New s3 (beginE e s3) _).left (k8.monoS.trans (mic_monoS m)))⟩
  · have k9 : Ok cf (lvl (.runE c e w : Task V)) (popRun r1.1) _ := noteOk _ (e := .ended e s3.nr false) rfl
    exact ⟨k13.trans (hpop.trans k9), .inl (hNp.imp fun _ h => h.left k9.steps.monoS)⟩

theorem good_evalD {rec : Task V → St V → Res V} (H : Good cf rec) (c : Ctx) (d : Nat) (st : St V) (hi : InvE st)
    (hdn : d < st.nd) : Ok cf 0 st (body cf rec (.evalD c d) st).1 := by
  unfold body; dsimp only
  split
  · exact noteOk st rfl
  split
  · exact .refl st
  have k0 : Ok cf 0 st (st.emit (.renew d)) := noteOk st rfl
  obtain ⟨k1, p1⟩ := H (.destroyOwned ⟨(st.ders d).owner, c.ar, c.td⟩ d) _ (k0.inv hi) trivial
  replace k1 := k0.trans k1
  refine andThen_ok k1 (fun o1 s1 e1 => ?_)
  have ho : (s1.ders d).owned = [] := p1 o1 s1 e1
  rw [e1] at k1
  have i1 := k1.inv hi
  have m2 : Mic cf 0 s1 (beginD d s1) := .beginD d ho
  have i2 := mic_invE m2 i1
  have k3 := (H (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) _ i2 trivial).1
  generalize hq : rec (.exec (ctxD c (st.ders d).owner d) (st.ders d).fn) (beginD d s1) = q at k3 ⊢
  have hb : (beginD d s1).runs = { id := s1.nr, rx := .der d } :: s1.runs := rfl
  obtain ⟨F, rest, hF, _, hrx, _, _⟩ := shape_top hb k3.shape
  rw [hF]; dsimp only
  have k4 : Ok cf 0 q.1 (commitD d F q.1) := (Mic.commitD d F rest hF hrx).ok rfl rfl
  have k5 : ∀ r1 : Res V, r1 = (if ((commitD d F q.1).ders d).conn then
        rec (.drop c (.der d) (leaves (q.1.ders d).deps F.acc)) (addReacts (.der d) (F.acc.map (·.1)) (commitD d F q.1))
      else (commitD d F q.1, .ok .unit)) → Ok cf 0 (commitD d F q.1) r1.1 := by
    intro r1 h; subst h; split
    · have k := addReacts_ok (cf := cf) (lv := 0) (.der d) (F.acc.map (·.1)) (commitD d F q.1)
      exact k.trans (H (.drop _ _ _) _ (k.inv (k4.inv (k3.inv i2))) trivial).1
    · exact .refl _
  generalize hr1 : (if ((commitD d F q.1).ders d).conn then
        rec (.drop c (.der d) (leaves (q.1.ders d).deps F.acc)) (addReacts (.der d) (F.acc.map (·.1)) (commitD d F q.1))
      else ((commitD d F q.1, .ok .unit) : Res V)) = r1
  have k6 : Ok cf 0 (beginD d s1) r1.1 := k3.trans (k4.trans (k5 r1 hr1.symm))
  have hpop : Ok cf 0 s1 (popRun r1.1) := ⟨(m2.one.trans k6.steps).snoc .popRun, shape_pop hb rfl k6.shape⟩
  refine andThen_ok hpop (fun o s h => ?_)
  have hs : s = popRun r1.1 := by have := congrArg Prod.fst h; exact this.symm
  have hdn' : d < s.nd := by
    rw [hs]; exact Nat.lt_of_lt_of_le hdn (Nat.le_trans k1.steps.monoS.nd hpop.steps.monoS.nd)
  exact (setVal_ok d _ s hdn').trans (noteOk _ rfl)

theorem good_body {rec : Task V → St V → Res V} (H : Good cf rec) : Good cf (body cf rec) := by
  intro t st hi hp
  cases t with
  | tear c e w => exact good_tear H c e w st hi hp
  | runE c e w => exact good_runE H c e w st hi hp
  | evalD c d => exact ⟨good_evalD H c d st hi hp, fun _ _ _ => trivial⟩
  | exec c p =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    have next : ∀ {s : St V} (p' : Prog V), Ok cf 0 st s → Ok cf 0 st (rec (.exec c p') s).1 :=
      fun p' h => h.trans (H (.exec c p') _ (h.inv hi) trivial).1
    cases p with
    | ret v => exact .refl st
    | retTd p => exact .refl st
    | throw x => exact .refl st
    | read u s k => exact next _ (H (.get c u s) st hi trivial).1
    | write u i v k =>
      unfold body; dsimp only; split
      · exact next _ (.refl st)
      · split
        · exact next _ (.refl st)
        · exact next _ ((Mic.setSrc i v).ok rfl rfl)
    | assign u d v k =>
      unfold body; dsimp only; split
      · exact next _ (.refl st)
      · split
        · rename_i hdn
          have k1 := (H (.update c d) st hi trivial).1
          split
          · exact next _ (k1.trans (setVal_ok d _ _ (Nat.lt_of_lt_of_le hdn k1.steps.monoS.nd)))
          · exact next _ k1
        · exact next _ (.refl st)
    | mkSrc v k =>
      refine next _ ⟨(Mic.newSrc _ v).one, ?_⟩
      exact Shape.trans (b := { st with sval := fset st.sval st.ns v, ns := st.ns + 1 }) (.of_eq rfl rfl) (ownS_shape _ _ _)
    | mkDer fn k =>
      refine next _ ⟨(Mic.newDer _ fn c.ae).one, ?_⟩
      exact Shape.trans (b := { st with ders := fset st.ders st.nd { fn := fn, owner := c.ae }, nd := st.nd + 1 })
        (.of_eq rfl rfl) (ownS_shape _ _ _)
    | mkEff kind fn k => exact next _ (H (.mk c kind fn) st hi trivial).1
    | stop e k =>
      unfold body; dsimp only; split
      · have k1 : Ok cf 0 st (st.emit (.stop e)) := noteOk st rfl
        exact next _ (k1.trans (H (.destroy c e) _ (k1.inv hi) (fun _ _ => .inl (by simp [St.emit]))).1)
      · exact next _ (.refl st)
    | say v nx => exact next _ (noteOk st rfl)
  | get c u s =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    unfold body; dsimp only
    have k1 : Ok cf 0 st (if tracks c u s st = true then track s st else st) := by
      split
      · exact ⟨(Mic.track s).one, track_shape s st⟩
      · exact .refl st
    refine Ok.trans k1 ?_
    have i1 := k1.inv hi
    generalize (if tracks c u s st = true then track s st else st) = s1 at i1 ⊢
    have kst : ∀ (s2 : St V), Ok cf 0 s2 (if tracks c u s st = true then stampS s (s2.curVer s) s2 else s2) := by
      intro s2; split
      · exact ⟨(Mic.stamp s).one, stamp_shape _ _ _⟩
      · exact .refl s2
    cases s with
    | src i => exact kst s1
    | der d =>
      dsimp only; split
      · have k2 : Ok cf 0 s1 (if (!(s1.ders d).conn && !u && s1.connected c.ar) = true then connect d s1 else s1) := by
          split
          · exact (Mic.connect d).ok rfl rfl
          · exact .refl s1
        have i2 := k2.inv i1
        have k3 := (H (.update c d) _ i2 trivial).1
        refine andThen_ok (k2.trans k3) (fun o3 s3 e3 => ?_)
        rw [e3] at k3
        have i3 := k3.inv i2
        refine andThen_ok ?_ (fun o4 s4 e4 => kst s4)
        split
        · exact (H (.reconn c d) s3 i3 trivial).1
        · exact .refl s3
      · exact .refl s1
  | update c d =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    unfold body; dsimp only
    split
    · rename_i hdn
      split
      · exact (H (.evalD c d) st hi hdn).1
      · have k1 := (H (.check c (st.ders d).deps) st hi trivial).1
        refine andThen_ok k1 (fun o s1 e1 => ?_)
        rw [e1] at k1
        split
        · exact (H (.evalD c d) s1 (k1.inv hi) (Nat.lt_of_lt_of_le hdn k1.steps.monoS.nd)).1
        · exact .refl s1
    · exact .refl st
  | check c ps =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases ps with
    | nil => exact .refl st
    | cons p ps =>
      unfold body; dsimp only
      split
      · split
        · exact (H (.check c ps) st hi trivial).1
        · exact .refl st
      · rename_i k _
        have k1 := (H (.update c k) st hi trivial).1
        refine andThen_ok k1 (fun o s1 e1 => ?_)
        rw [e1] at k1
        split
        · exact (H (.check c ps) s1 (k1.inv hi) trivial).1
        · exact .refl s1
  | destroyOwned c d =>
    unfold body; dsimp only
    split
    · rename_i ho; exact ⟨.refl st, fun o st' h => by cases h; exact ho⟩
    · rename_i e es ho
      have hne : (st.effs e).kind ≠ .root := (hi.ownR d e (by rw [ho]; exact List.mem_cons_self)).1
      obtain ⟨k1, p1⟩ := H (.destroy c e) st hi (fun h => absurd h hne)
      have F : ∀ o1 s1, rec (.destroy c e) st = (s1, .ok o1) →
          Ok cf 0 s1 (popOwned d e s1) ∧ InvE (popOwned d e s1) := by
        intro o1 s1 e1
        have hd : (s1.effs e).dead = true := p1 o1 s1 e1
        rw [e1] at k1
        have k : Ok cf 0 s1 (popOwned d e s1) := (Mic.popOwned d e hd).ok rfl rfl
        exact ⟨k, k.inv (k1.inv hi)⟩
      refine ⟨andThen_ok k1 (fun o1 s1 e1 => (F o1 s1 e1).1.trans (H (.destroyOwned c d) _ (F o1 s1 e1).2 trivial).1), ?_⟩
      intro o st' h
      obtain ⟨o1, s1, e1, h⟩ := andThen_eq h
      exact (H (.destroyOwned c d) _ (F o1 s1 e1).2 trivial).2 o st' h
  | mk c kind fn =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    unfold body; dsimp only
    split
    · exact .refl st
    rename_i hv
    have k1 : Ok cf 0 st (newEff kind fn c st) := (Mic.newEff kind fn c hv).ok rfl rfl
    have i1 := k1.inv hi
    have hlt : st.ne < (newEff kind fn c st).ne := Nat.lt_succ_self _
    split
    · exact k1.trans (attach_ok _ _ _ hlt)
    have k2 := (H (.runE c st.ne .first) _ i1 trivial).1
    have k12 := k1.trans k2
    split
    · exact k12.trans (attach_ok _ _ _ (Nat.lt_of_lt_of_le hlt k2.steps.monoS.ne))
    · have k3 : Ok cf 0 (rec (.runE c st.ne .first) (newEff kind fn c st)).1 _ := noteOk _ (e := .failed st.ne) rfl
      have k4 := (H (.destroy c st.ne) _ (k3.inv (k12.inv hi)) (fun _ _ => .inr (by simp [St.emit]))).1
      exact andThen_ok (k12.trans (k3.trans k4)) (fun o s e => .refl s)
  | destroy c e =>
    unfold body; dsimp only
    split
    · rename_i hd; exact ⟨.refl st, fun o st' h => by cases h; exact hd⟩
    rename_i hd
    have hd : (st.effs e).dead = false := by simpa using hd
    have k0 : Ok cf 0 st (st.emit (.destroying e)) := noteOk st rfl
    have k1 : Ok cf 0 st (clearKids e (st.emit (.destroying e))) := k0.trans ((Mic.clearKids e).ok rfl rfl)
    have hy : Ev.destroying e ∈ (clearKids e (st.emit (.destroying e))).log := by simp [clearKids, St.setE, St.emit]
    have k2 := (H (.destroyL c (st.effs e).kids) _ (k1.inv hi) trivial).1
    have A : ∀ o2 s2, rec (.destroyL c (st.effs e).kids) (clearKids e (st.emit (.destroying e))) = (s2, .ok o2) →
        Ok cf 0 st s2 ∧ Ev.destroying e ∈ s2.log ∧ Ok cf 0 s2 (rec (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) (clearDeps e s2)).1 := by
      intro o2 s2 e2
      rw [e2] at k2
      have hy2 := k2.steps.monoS.mem hy
      have k3 : Ok cf 0 s2 (clearDeps e s2) := (Mic.clearDeps e hy2).ok rfl rfl
      have k12 := k1.trans k2
      exact ⟨k12, hy2, k3.trans (H (.drop _ _ _) _ (k3.inv (k12.inv hi)) trivial).1⟩
    have B : ∀ s3, Ok cf 0 st s3 → Ev.destroying e ∈ s3.log → Ok cf 0 s3 (rec (.tear c e false) s3).1 ∧
        ∀ o4 s4, rec (.tear c e false) s3 = (s4, .ok o4) → Ok cf 0 s4 (markDead e s4) := by
      intro s3 k3 hy3
      obtain ⟨k4, p4⟩ := H (.tear c e false) s3 (k3.inv hi) (fun _ => hy3)
      refine ⟨k4, fun o4 s4 e4 => ?_⟩
      have ht : (s4.effs e).td = none := p4 o4 s4 e4
      rw [e4] at k4
      exact markDead_ok ht (k4.steps.monoS.mem hy3) (Pre.of_mono (k3.trans k4).steps.monoS hi hp hd)
    refine ⟨k1.trans (andThen_ok k2 (fun o2 s2 e2 => ?_)), fun o st' h => ?_⟩
    · obtain ⟨a, y, b⟩ := A o2 s2 e2
      refine andThen_ok b (fun o3 s3 e3 => ?_)
      rw [e3] at b
      obtain ⟨c1, c2⟩ := B s3 (a.trans b) (b.steps.monoS.mem y)
      exact andThen_ok c1 (fun o4 s4 e4 => c2 o4 s4 e4)
    · obtain ⟨o2, s2, e2, h⟩ := andThen_eq h
      obtain ⟨o3, s3, e3, h⟩ := andThen_eq h
      obtain ⟨o4, s4, e4, h⟩ := andThen_eq h
      cases h
      show ((markDead e s4).effs e).dead = true
      unfold markDead; split
      · assumption
      · simp [St.setE, St.emit]
  | destroyL c es =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · have k1 : Ok cf 0 st (detach e st) := (Mic.detach e).ok rfl rfl
        exact k1.trans (H (.destroyL c es) _ (k1.inv hi) trivial).1
      · rename_i hk
        have k1 := (H (.destroy c e) st hi (fun h => absurd h hk)).1
        refine andThen_ok k1 (fun o1 s1 e1 => ?_)
        rw [e1] at k1
        exact (H (.destroyL c es) _ (k1.inv hi) trivial).1
  | drop c rx ss =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases ss with
    | nil => exact .refl st
    | cons s ss =>
      unfold body; dsimp only
      cases s with
      | src i => exact (H (.drop c rx ss) st hi trivial).1
      | der k =>
        dsimp only
        have k1 : Ok cf 0 st (delReact rx k st) := (Mic.delReact rx k).ok rfl rfl
        refine k1.trans ?_
        have i1 := k1.inv hi
        generalize delReact rx k st = s1 at i1 ⊢
        split
        · have k2 : Ok cf 0 s1 (disconnect k s1) := (Mic.disconnect k).ok rfl rfl
          have i2 := k2.inv i1
          have k3 := (H (.suspend c (s1.ders k).owned) _ i2 trivial).1
          refine andThen_ok (k2.trans k3) (fun o3 s3 e3 => ?_)
          rw [e3] at k3
          have i3 := k3.inv i2
          have k4 := (H (.drop c (.der k) ((s3.ders k).deps.map (·.sig))) _ i3 trivial).1
          refine andThen_ok k4 (fun o4 s4 e4 => ?_)
          rw [e4] at k4
          exact (H (.drop c rx ss) _ (k4.inv i3) trivial).1
        · exact (H (.drop c rx ss) _ i1 trivial).1
  | suspend c es =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · exact (H (.suspend c es) st hi trivial).1
      · rename_i p ht
        have k1 : Ok cf 0 st (suspE e st) := (Mic.suspE e (by rw [ht]; rfl)).ok rfl rfl
        have k2 := (H (.exec (ctxS c) p) _ (k1.inv hi) trivial).1
        refine andThen_ok (k1.trans k2) (fun o2 s2 e2 => ?_)
        rw [e2] at k2
        have i2 := k2.inv (k1.inv hi)
        have k3 := (H (.drop c (.eff e) ((st.effs e).deps.map (·.sig))) _ i2 trivial).1
        refine andThen_ok k3 (fun o3 s3 e3 => ?_)
        rw [e3] at k3
        have i3 := k3.inv i2
        have k4 := (H (.destroyL c (st.effs e).kids) _ i3 trivial).1
        refine andThen_ok k4 (fun o4 s4 e4 => ?_)
        rw [e4] at k4
        exact (H (.suspend c es) _ (k4.inv i3) trivial).1
  | resume c es =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    obtain ⟨d, hd, hp⟩ := hp
    cases es with
    | nil => exact .refl st
    | cons e es =>
      have he := hp e List.mem_cons_self
      unfold body; dsimp only
      split
      · have k1 : Ok cf 0 _ _ := (H (.runE c e .resume) st hi ⟨he.1, d, hd, he.2⟩).1
        refine andThen_ok k1 (fun o1 s1 e1 => ?_)
        rw [e1] at k1
        have m := k1.steps.monoS
        refine (H (.resume c es) _ (k1.inv hi) ⟨d, by rw [k1.shape.2]; exact hd, fun x hx => ?_⟩).1
        have := hp x (List.mem_cons_of_mem _ hx)
        exact ⟨Nat.lt_of_lt_of_le this.1 m.ne, by rw [m.maker x this.1]; exact this.2⟩
      · exact (H (.resume c es) st hi ⟨d, hd, fun x hx => hp x (List.mem_cons_of_mem _ hx)⟩).1
  | reconn c d =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    unfold body; dsimp only
    have m1 : Mic cf 0 st (beginRec d st) := .beginRec d
    have i1 := mic_invE m1 hi
    have k2 := (H (.resume c (st.ders d).owned) _ i1 ⟨d, List.mem_cons_self, fun e he => by
      have := hi.ownR d e he; exact ⟨this.2.2, this.2.1⟩⟩).1
    have k3 : Ok cf 0 st (endRec (rec (.resume c (st.ders d).owned) (beginRec d st)).1) := by
      refine ⟨(m1.one.trans k2.steps).snoc .endRec, k2.shape.1, ?_⟩
      show List.tail _ = _; rw [k2.shape.2]; rfl
    refine andThen_ok k3 (fun o s3 e3 => ?_)
    have k3 : Ok cf 0 st s3 := by have := congrArg Prod.fst e3; simp only at this; rw [← this]; exact k3
    have k4 : Ok cf 0 s3 (if (s3.ders d).conn = true then s3 else connect d s3) := by
      split
      · exact .refl s3
      · exact (Mic.connect d).ok rfl rfl
    exact k4.trans (H (.relink _ _ _) _ (k4.inv (k3.inv hi)) trivial).1
  | relink c d ps =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    cases ps with
    | nil => exact .refl st
    | cons p ps =>
      unfold body; dsimp only
      have k1 : Ok cf 0 st (addReact (.der d) p.sig st) := addReact_ok _ _ _
      refine k1.trans ?_
      have i1 := k1.inv hi
      generalize addReact (.der d) p.sig st = s1 at i1 ⊢
      split
      · exact (H (.relink c d ps) _ i1 trivial).1
      · split
        · exact (H (.relink c d ps) _ i1 trivial).1
        · rename_i k _ _
          have k2 := (H (.reconn c k) _ i1 trivial).1
          refine andThen_ok k2 (fun o s2 e2 => ?_)
          rw [e2] at k2
          exact (H (.relink c d ps) _ (k2.inv i1) trivial).1
  | trav es =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    have hp : st.runs = [] := hp
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · exact (H (.trav es) st hi hp).1
      have k1 : Ok cf 2 st (reach e st) := (Mic.reach e (Nat.le_refl 2)).ok rfl rfl
      refine Ok.trans k1 ?_
      have i1 := k1.inv hi
      have n1 := k1.shape.nil hp
      generalize reach e st = s1 at i1 n1 ⊢
      split
      · have k2 := (H (.check .top (s1.effs e).deps) _ i1 trivial).1
        refine andThen_ok (k2.mono (Nat.zero_le _)) (fun o2 s2 e2 => ?_)
        rw [e2] at k2
        have i2 := k2.inv i1
        have n2 := k2.shape.nil n1
        have k3 : Ok cf 1 s2 (runDirty rec e o2 s2).1 := by
          unfold runDirty; split
          · exact (H (.runE .top e .dirty) s2 i2 n2).1
          · exact .refl s2
        refine andThen_ok (k3.mono (Nat.le_succ 1)) (fun o3 s3 e3 => ?_)
        rw [e3] at k3
        exact (H (.trav ((s3.effs e).kids ++ es)) s3 (k3.inv i2) (k3.shape.nil n2)).1
      · exact (H (.trav ((s1.effs e).kids ++ es)) _ i1 n1).1
  | users es =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    have hp : st.runs = [] := hp
    cases es with
    | nil => exact .refl st
    | cons e es =>
      unfold body; dsimp only
      split
      · exact (H (.users es) st hi hp).1
      split
      · have k1 := (H (.runE .top e .first) st hi trivial).1
        refine andThen_ok (k1.mono (Nat.zero_le _)) (fun o1 s1 e1 => ?_)
        rw [e1] at k1
        exact (H (.users es) _ (k1.inv hi) (k1.shape.nil hp)).1
      · have k2 := (H (.check .top (st.effs e).deps) _ hi trivial).1
        refine andThen_ok (k2.mono (Nat.zero_le _)) (fun o2 s2 e2 => ?_)
        rw [e2] at k2
        have i2 := k2.inv hi
        have n2 := k2.shape.nil hp
        have k3 : Ok cf 1 s2 (runDirty rec e o2 s2).1 := by
          unfold runDirty; split
          · exact (H (.runE .top e .dirty) s2 i2 n2).1
          · exact .refl s2
        refine andThen_ok k3 (fun o3 s3 e3 => ?_)
        rw [e3] at k3
        exact (H (.users es) s3 (k3.inv i2) (k3.shape.nil n2)).1
  | round =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    have hp : st.runs = [] := hp
    unfold body; dsimp only
    have k1 : Ok cf 3 st (beginRound st) := (Mic.beginRound (Nat.le_refl 3)).ok rfl rfl
    have k2 := (H (.trav st.roots) _ (k1.inv hi) hp).1
    refine andThen_ok (k1.trans (k2.mono (Nat.le_succ 2))) (fun o2 s2 e2 => ?_)
    rw [e2] at k2
    have i2 := k2.inv (k1.inv hi)
    have n2 := k2.shape.nil (k1.shape.nil hp)
    have k3 := (H (.trav s2.all) _ i2 n2).1
    refine andThen_ok (k3.mono (Nat.le_succ 2)) (fun o3 s3 e3 => ?_)
    rw [e3] at k3
    have k4 : Ok cf 3 s3 (endTrav s3) := (Mic.endTrav (Nat.le_refl 3)).ok rfl rfl
    exact k4.trans ((H (.users _) _ (k4.inv (k3.inv i2)) (k4.shape.nil (k3.shape.nil n2))).1.mono (Nat.le_add_left 1 2))
  | flush =>
    refine ⟨?_, fun _ _ _ => trivial⟩
    have hp : st.runs = [] := hp
    unfold body; dsimp only
    have k1 := (H .round st hi hp).1
    refine andThen_ok k1 (fun o s1 e1 => ?_)
    rw [e1] at k1
    split
    · exact .refl s1
    · exact (H .flush _ (k1.inv hi) (k1.shape.nil hp)).1

/-- **Every operation of the machine, for every program and every amount of resources, performs only primitive
  changes whose conditions hold**, and leaves the runs in progress as they were. -/
theorem go_good (cf : Cfg V) (n : Nat) : Good cf (go cf n) := by
  induction n with
  | zero => intro t st _ _; exact ⟨.refl st, fun o st' h => by cases h⟩
  | succ n ih => exact good_body ih

end SvelteReactivity.Pkg05DerivedEffects04
