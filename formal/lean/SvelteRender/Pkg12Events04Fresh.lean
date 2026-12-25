/-
  Annex D.6 (SvelteRender), work package 12-events-04: the values of deriveds and memos
  (event.handler.memoized, event.spread.evaluation).

  * `SInv`: a recorded version determines the value that was read, and the value of every derived is the
    result of an evaluation of its expression whose recorded reads are its dependencies (`EvalOf`). It holds in
    every state that the program reaches, and every task keeps it.
  * `Fresh s b k`: the derived `k` is up to date (sec-isdirty): each dependency has the recorded version, and
    the deriveds among them are up to date; none is in the list `b` of deriveds being evaluated.
  * `go_spec`: a task that does not change a source keeps every derived that is up to date as it is, without
    another evaluation, and after UpdateDerived (sec-updatederived) and Get (sec-get) the derived is up to
    date. Without that restriction the statement is false: the expression of a derived can dispatch an event
    whose handler writes state that another derived has read already.
-/
import SvelteRender.Pkg12Events04Frame

namespace SvelteRender.Pkg12Events04

variable {P : Pr}

/-- The current version of a signal. -/
def St.curVer (s : St) : Sg → Nat
  | .src i => s.sver i
  | .d k => (s.ders k).ver

/-- The current value of a signal; none for a derived that was never evaluated. -/
def St.cur (s : St) : Sg → Option (Except Val Val)
  | .src i => some (.ok (s.src i))
  | .d k => (s.ders k).val

/-- A derived is up to date (sec-isdirty). -/
inductive Fresh (s : St) (b : List DId) : DId → Prop
  | mk {k : DId} {v : Except Val Val} (hb : k ∉ b) (hv : (s.ders k).val = some v)
      (hd : ∀ d ∈ (s.ders k).deps, s.curVer d.sig = d.ver)
      (hr : ∀ d ∈ (s.ders k).deps, ∀ j, d.sig = .d j → Fresh s b j) : Fresh s b k

/-- A recorded read is up to date: the signal has the recorded version, and a derived is up to date. -/
def UpToDate (s : St) (b : List DId) (d : Dep) : Prop :=
  s.curVer d.sig = d.ver ∧ ∀ j, d.sig = .d j → Fresh s b j

/-- A recorded read is consistent: while the signal has the recorded version, it has the value read. -/
def DOK (s : St) (d : Dep) : Prop :=
  d.ver ≤ s.wv ∧ (s.curVer d.sig = d.ver → ∀ v, d.val = some v → s.cur d.sig = some v)

/-- The state `a` is an earlier one of the run that led to `s`, as far as the code of a value can tell: the function
    objects of `a` are those of `s`, and the log of `s` continues that of `a`. -/
def Past (a s : St) : Prop := a.nc ≤ s.nc ∧ (∀ c, c < a.nc → s.clos c = a.clos c) ∧ ∃ lg, s.log = a.log ++ lg

theorem Past.refl (s : St) : Past s s := ⟨Nat.le_refl _, fun _ _ => rfl, [], by simp⟩

theorem Past.trans {a b c : St} (h : Past a b) (h' : Past b c) : Past a c := by
  obtain ⟨h1, h2, l1, h3⟩ := h
  obtain ⟨h4, h5, l2, h6⟩ := h'
  exact ⟨Nat.le_trans h1 h4, fun x hx => (h5 x (Nat.lt_of_lt_of_le hx h1)).trans (h2 x hx), l1 ++ l2,
    by rw [h6, h3, List.append_assoc]⟩

theorem Core.past {a b : St} (h : Core P a b) : Past a b := ⟨h.nc, h.clos, by obtain ⟨l, e, _⟩ := h.log; exact ⟨l, e⟩⟩

/-- `v` is the result of an evaluation of the expression `e` of the derived `k` with the recorded reads
    `deps`, with the derived as ActiveReaction and ActiveEffect not null; it was performed in the run that led to `s`:
    it called the function objects of `s`, and what it logged is in the log of `s` (`Past`). -/
def EvalOf (P : Pr) (s : St) (k : DId) (e : Ex) (deps : List Dep) (v : Except Val Val) : Prop :=
  ∃ n s0 s1, s0.act = some ⟨.d k, []⟩ ∧ s0.aeff = true ∧ go P n (.ex .undef e) s0 = (s1, v) ∧ s1.oof = false ∧
    s1.acc = deps ∧ Past s1 s

theorem EvalOf.keep {s s' : St} {k : DId} {e : Ex} {deps : List Dep} {v : Except Val Val} (h : EvalOf P s k e deps v)
    (p : Past s s') : EvalOf P s' k e deps v := by
  obtain ⟨n, s0, s1, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨n, s0, s1, h1, h2, h3, h4, h5, h6.trans p⟩

/-- The invariant of the deriveds and of the recorded reads. -/
structure SInv (P : Pr) (s : St) : Prop where
  sver : ∀ i, s.sver i ≤ s.wv
  dver : ∀ k, (s.ders k).ver ≤ s.wv
  deps : ∀ k, ∀ d ∈ (s.ders k).deps, DOK s d
  acc : ∀ d ∈ s.acc, DOK s d
  eff : ∀ f, ∀ d ∈ (s.effs f).deps, DOK s d
  run : ∀ k v, (s.ders k).val = some v → EvalOf P s k (s.ders k).e (s.ders k).deps v

/-- A signal has the same version and value, or a version newer than any before. -/
structure Grow (s s' : St) : Prop where
  wv : s.wv ≤ s'.wv
  sig : ∀ x, (s'.curVer x = s.curVer x ∧ s'.cur x = s.cur x) ∨ s.wv < s'.curVer x
  some : ∀ k, (s.ders k).val.isSome → (s'.ders k).val.isSome

theorem Grow.refl (s : St) : Grow s s := ⟨Nat.le_refl _, fun _ => .inl ⟨rfl, rfl⟩, fun _ h => h⟩

theorem Grow.trans {a b c : St} (h : Grow a b) (h' : Grow b c) : Grow a c := by
  refine ⟨Nat.le_trans h.wv h'.wv, fun x => ?_, fun k e => h'.some k (h.some k e)⟩
  rcases h'.sig x with ⟨e1, e2⟩ | e
  · rcases h.sig x with ⟨e3, e4⟩ | e3
    · exact .inl ⟨e1.trans e3, e2.trans e4⟩
    · exact .inr (by rw [e1]; exact e3)
  · exact .inr (Nat.lt_of_le_of_lt h.wv e)

theorem DOK.grow {s s' : St} {d : Dep} (h : DOK s d) (g : Grow s s') : DOK s' d := by
  refine ⟨Nat.le_trans h.1 g.wv, fun e => ?_⟩
  rcases g.sig d.sig with ⟨e1, e2⟩ | e1
  · intro v hv; rw [e2]; exact h.2 (e1.symm.trans e) v hv
  · have := h.1; omega

theorem Fresh.notMem {s : St} {b : List DId} {k : DId} (h : Fresh s b k) : k ∉ b := by cases h; assumption

theorem Fresh.isSome {s : St} {b : List DId} {k : DId} (h : Fresh s b k) : (s.ders k).val.isSome := by
  cases h with | mk _ hv _ _ => rw [hv]; rfl

theorem Fresh.dep {s : St} {b : List DId} {k : DId} (h : Fresh s b k) {d : Dep}
    (hd : d ∈ (s.ders k).deps) : UpToDate s b d := by
  cases h with | mk _ _ h1 h2 => exact ⟨h1 d hd, h2 d hd⟩

/-- A derived stays up to date when no source and no up-to-date derived changes. -/
theorem Fresh.keep {s s' : St} {b : List DId} (hv : s'.sver = s.sver)
    (hk : ∀ j, Fresh s b j → s'.ders j = s.ders j) {k : DId} (h : Fresh s b k) : Fresh s' b k := by
  induction h with
  | @mk k v hb hval hd hr ih =>
    have e := hk k (.mk hb hval hd hr)
    refine .mk hb (e ▸ hval) (fun d hm => ?_) (fun d hm j hj => ih d (e ▸ hm) j hj)
    rw [e] at hm
    have h1 := hd d hm
    cases hs : d.sig with
    | src i => rw [hs] at h1; simpa only [St.curVer, hv] using h1
    | d j => rw [hs] at h1; simpa only [St.curVer, hk j (hr d hm j hs)] using h1

theorem UpToDate.keep {s s' : St} {b : List DId} (hv : s'.sver = s.sver)
    (hk : ∀ j, Fresh s b j → s'.ders j = s.ders j) {d : Dep} (h : UpToDate s b d) : UpToDate s' b d := by
  refine ⟨?_, fun j hj => (h.2 j hj).keep hv hk⟩
  have h1 := h.1
  cases hs : d.sig with
  | src i => rw [hs] at h1; simpa only [St.curVer, hv] using h1
  | d j => rw [hs] at h1; simpa only [St.curVer, hk j (h.2 j hs)] using h1

/-- A derived that is up to date does not depend on one that is not. -/
theorem Fresh.cons {s : St} {b : List DId} {k j : DId} (h : Fresh s b j) (hk : ¬ Fresh s b k) :
    Fresh s (k :: b) j := by
  induction h with
  | @mk j v hb hval hd hr ih =>
    refine .mk (fun hm => ?_) hval hd ih
    rcases List.mem_cons.mp hm with e | hm
    · subst e; exact hk (.mk hb hval hd hr)
    · exact hb hm

theorem Fresh.uncons {s : St} {b : List DId} {k j : DId} (h : Fresh s (k :: b) j) : Fresh s b j := by
  induction h with
  | mk hb hval hd _ ih => exact .mk (fun hm => hb (List.mem_cons_of_mem _ hm)) hval hd ih

theorem UpToDate.uncons {s : St} {b : List DId} {k : DId} {d : Dep} (h : UpToDate s (k :: b) d) :
    UpToDate s b d := ⟨h.1, fun j hj => (h.2 j hj).uncons⟩

/-- `j` is a dependency of `k`, directly or through other deriveds. -/
inductive Path (s : St) : DId → DId → Prop
  | one {k j : DId} {d : Dep} (hd : d ∈ (s.ders k).deps) (hj : d.sig = .d j) : Path s k j
  | cons {k j i : DId} {d : Dep} (hd : d ∈ (s.ders k).deps) (hj : d.sig = .d j) (p : Path s j i) : Path s k i

theorem Path.snoc {s : St} {k i j : DId} {d : Dep} (p : Path s k i) (hd : d ∈ (s.ders i).deps)
    (hj : d.sig = .d j) : Path s k j := by
  induction p with
  | one h1 h2 => exact .cons h1 h2 (.one hd hj)
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih hd)

/-- A derived that is up to date does not depend on itself. -/
theorem Fresh.no_cycle {s : St} {b : List DId} {k : DId} (h : Fresh s b k) : ¬ Path s k k := by
  induction h with
  | mk _ _ _ _ ih =>
    intro p
    cases p with
    | one hd hj => exact ih _ hd _ hj (.one hd hj)
    | cons hd hj p => exact ih _ hd _ hj (p.snoc hd hj)

theorem Fresh.avoid {s : St} {b : List DId} {k j : DId} (h : Fresh s b j) (hj : j ≠ k)
    (hp : ¬ Path s j k) : Fresh s (k :: b) j := by
  induction h with
  | @mk j v hb hval hd hr ih =>
    refine .mk (fun hm => ?_) hval hd fun d hm i hi => ih d hm i hi (fun e => ?_) fun p => ?_
    · rcases List.mem_cons.mp hm with e | hm
      · exact hj e
      · exact hb hm
    · subst e; exact hp (.one hm hi)
    · exact hp (.cons hm hi p)

/-- The dependencies of a derived that is up to date are up to date without it. -/
theorem Fresh.dep_avoid {s : St} {b : List DId} {k : DId} (h : Fresh s b k) {d : Dep}
    (hd : d ∈ (s.ders k).deps) : UpToDate s (k :: b) d := by
  have h1 := h.dep hd
  refine ⟨h1.1, fun j hj => (h1.2 j hj).avoid (fun e => ?_) fun p => h.no_cycle (.cons hd hj p)⟩
  subst e; exact h.no_cycle (.one hd hj)

/-- Freshness does not depend on the other parts of the state. -/
theorem Fresh.congr {s s' : St} {b : List DId} (h1 : s'.ders = s.ders) (h2 : s'.sver = s.sver) {k : DId}
    (h : Fresh s b k) : Fresh s' b k := h.keep h2 fun j _ => by rw [h1]

/-! ## What a task does to the deriveds -/

/-- What a task does: the invariant holds after it, the versions only grow, and if no source was changed, the
    deriveds that were up to date are unchanged, the new reads that ActiveReaction recorded are up to date, and
    every derived that was evaluated is up to date. -/
structure Nice (P : Pr) (s s' : St) : Prop where
  inv : SInv P s'
  grow : Grow s s'
  keep : s'.ch = s.ch → (∀ j, Fresh s s.busy j → s'.ders j = s.ders j) ∧
    (∀ d ∈ s'.acc, d ∈ s.acc ∨ UpToDate s' s.busy d) ∧ ∀ j, s'.ders j = s.ders j ∨ Fresh s' s.busy j

theorem Nice.refl {s : St} (h : SInv P s) : Nice P s s := ⟨h, Grow.refl s, fun _ => ⟨fun _ _ => rfl, fun _ h => .inl h, fun _ => .inl rfl⟩⟩

theorem Nice.trans {a b c : St} (l1 : Le P a b) (l2 : Le P b c) (h1 : Nice P a b) (h2 : Nice P b c) :
    Nice P a c := by
  refine ⟨h2.inv, h1.grow.trans h2.grow, fun e => ?_⟩
  have m1 := l1.toCore.ch; have m2 := l2.toCore.ch
  have e1 : b.ch = a.ch := by omega
  have e2 : c.ch = b.ch := by omega
  obtain ⟨k1, n1, f1⟩ := h1.keep e1
  obtain ⟨k2, n2, f2⟩ := h2.keep e2
  have hv1 := (l1.src e1).2
  have hv2 := (l2.src e2).2
  rw [l1.busy] at k2 n2 f2
  refine ⟨fun j hj => (k2 j (hj.keep hv1 k1)).trans (k1 j hj), fun d hd => ?_, fun j => ?_⟩
  rcases n2 d hd with hd | hd
  · rcases n1 d hd with hd | hd
    · exact .inl hd
    · exact .inr (hd.keep hv2 k2)
  · exact .inr hd
  · rcases f2 j with e | e
    · rcases f1 j with e' | e'
      · exact .inl (e.trans e')
      · exact .inr (e'.keep hv2 k2)
    · exact .inr e

/-- Freshness after a task that changed no source. -/
theorem Nice.fresh {s s' : St} (l : Le P s s') (h : Nice P s s') (e : s'.ch = s.ch) {j : DId}
    (hj : Fresh s s.busy j) : Fresh s' s.busy j := hj.keep (l.src e).2 (h.keep e).1

theorem Nice.upToDate {s s' : St} (l : Le P s s') (h : Nice P s s') (e : s'.ch = s.ch) {d : Dep}
    (hj : UpToDate s s.busy d) : UpToDate s' s.busy d := hj.keep (l.src e).2 (h.keep e).1

/-- The invariant depends on these parts of the state only. -/
theorem SInv.congr {s s' : St} (h : SInv P s) (h1 : s'.src = s.src) (h2 : s'.sver = s.sver)
    (h3 : s'.wv = s.wv) (h4 : s'.ders = s.ders) (h5 : s'.effs = s.effs) (h6 : ∀ d ∈ s'.acc, DOK s d)
    (h7 : Past s s' := by
      first
        | exact ⟨Nat.le_refl _, fun _ _ => rfl, [], (List.append_nil _).symm⟩
        | exact ⟨Nat.le_refl _, fun _ _ => rfl, _, rfl⟩) :
    SInv P s' := by
  have hc : ∀ d, DOK s d → DOK s' d := fun d hd => by
    refine ⟨h3 ▸ hd.1, fun e => ?_⟩
    have e' : s.curVer d.sig = d.ver := by rw [← e]; cases d.sig <;> simp [St.curVer, h2, h4]
    intro v hv
    rw [← hd.2 e' v hv]; cases d.sig <;> simp [St.cur, h1, h4]
  refine ⟨fun i => by rw [h2, h3]; exact h.sver i, fun k => by rw [h4, h3]; exact h.dver k,
    fun k d hd => hc d (h.deps k d (h4 ▸ hd)), fun d hd => hc d (h6 d hd),
    fun f d hd => hc d (h.eff f d (h5 ▸ hd)), fun k v hv => ?_⟩
  rw [h4] at hv ⊢; exact (h.run k v hv).keep h7

theorem Grow.congr {s s' : St} (h1 : s'.src = s.src) (h2 : s'.sver = s.sver) (h3 : s'.wv = s.wv)
    (h4 : s'.ders = s.ders) : Grow s s' := by
  refine ⟨Nat.le_of_eq h3.symm, fun x => .inl ⟨?_, ?_⟩, fun k h => h4 ▸ h⟩ <;>
    cases x <;> simp [St.curVer, St.cur, h1, h2, h4]

/-- A step that changes none of these parts. -/
theorem Nice.congr {s s' : St} (h : SInv P s) (h1 : s'.src = s.src) (h2 : s'.sver = s.sver)
    (h3 : s'.wv = s.wv) (h4 : s'.ders = s.ders) (h5 : s'.effs = s.effs) (h6 : s'.act = s.act)
    (h7 : Past s s' := by
      first
        | exact ⟨Nat.le_refl _, fun _ _ => rfl, [], (List.append_nil _).symm⟩
        | exact ⟨Nat.le_refl _, fun _ _ => rfl, _, rfl⟩) :
    Nice P s s' := by
  have ha : s'.acc = s.acc := by unfold St.acc; rw [h6]
  exact ⟨h.congr h1 h2 h3 h4 h5 (fun d hd => h.acc d (ha ▸ hd)) h7, Grow.congr h1 h2 h3 h4,
    fun _ => ⟨fun _ _ => by rw [h4], fun d hd => .inl (ha ▸ hd), fun _ => .inl (by rw [h4])⟩⟩

theorem nice_obs {s : St} (h : SInv P s) (l : List Obs) : Nice P s (s.obs l) :=
  Nice.congr h rfl rfl rfl rfl rfl rfl

theorem acc_record (s : St) (d : Dep) {x : Dep} (h : x ∈ (record s d).acc) : x ∈ s.acc ∨ x = d := by
  unfold record at h
  cases ha : s.act with
  | none => simp only [ha] at h; exact .inl h
  | some f =>
    simp only [ha, St.acc] at h ⊢
    split at h
    · exact .inl h
    · simpa using h

theorem record_parts (s : St) (d : Dep) : (record s d).src = s.src ∧ (record s d).sver = s.sver ∧
    (record s d).wv = s.wv ∧ (record s d).ders = s.ders ∧ (record s d).effs = s.effs ∧
    (record s d).busy = s.busy ∧ (record s d).ch = s.ch := by
  unfold record; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem past_record (s : St) (d : Dep) : Past s (record s d) := (le_record (P := ⟨fun _ => .this, fun _ => .this, fun _ => .undef,
  fun _ => .undef, true, true⟩) s d).toCore.past

theorem nice_record {s : St} (h : SInv P s) (d : Dep) (hd : DOK s d) (hu : UpToDate s s.busy d) :
    Nice P s (record s d) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := record_parts s d
  refine ⟨h.congr h1 h2 h3 h4 h5 (fun x hx => ?_) (past_record s d), Grow.congr h1 h2 h3 h4,
    fun _ => ⟨fun _ _ => by rw [h4], fun x hx => ?_, fun _ => .inl (by rw [h4])⟩⟩
  · rcases acc_record s d hx with hx | rfl
    · exact h.acc x hx
    · exact hd
  · rcases acc_record s d hx with hx | rfl
    · exact .inl hx
    · exact .inr (hu.keep h2 fun _ _ => by rw [h4])

/-- A read of a derived whose version is current, without the claim that it is up to date. -/
theorem nice_record' {s : St} (h : SInv P s) (d : Dep) (hd : DOK s d) :
    SInv P (record s d) ∧ Grow s (record s d) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := record_parts s d
  refine ⟨h.congr h1 h2 h3 h4 h5 (fun x hx => ?_) (past_record s d), Grow.congr h1 h2 h3 h4⟩
  rcases acc_record s d hx with hx | rfl
  · exact h.acc x hx
  · exact hd

/-- A read of a derived that is being evaluated: it is recorded; nothing is claimed about the deriveds. -/
theorem nice_selfRead {s : St} (h : SInv P s) (k : DId) : Nice P s (selfRead s k).1 := by
  obtain ⟨h1, h2⟩ := nice_record' h ⟨.d k, (s.ders k).ver, none⟩ ⟨h.dver k, fun _ v hv => by cases hv⟩
  have e : (record s ⟨.d k, (s.ders k).ver, none⟩).sw = s.sw := by unfold record; split <;> rfl
  refine ⟨h1.congr rfl rfl rfl rfl rfl h1.acc, h2.trans (Grow.congr rfl rfl rfl rfl), fun e' => ?_⟩
  have : (record s ⟨.d k, (s.ders k).ver, none⟩).sw + (s.sr + 1) = s.sw + s.sr := e'
  omega

theorem nice_writeS {s : St} (h : SInv P s) (i : Nat) (v w : Val) : Nice P s (writeS s i v w).1 := by
  unfold writeS
  split
  · exact Nice.refl h
  · split
    · exact Nice.refl h
    · have hg : Grow s
          { s with src := upd s.src i v, sver := upd s.sver i (s.wv + 1), wv := s.wv + 1, sw := s.sw + 1 } := by
        refine ⟨Nat.le_succ _, fun x => ?_, fun _ h => h⟩
        cases x with
        | d k => exact .inl ⟨rfl, rfl⟩
        | src j =>
          by_cases e : j = i
          · subst e; exact .inr (by simp [St.curVer, upd])
          · exact .inl ⟨by simp [St.curVer, upd, e], by simp [St.cur, upd, e]⟩
      refine ⟨⟨fun j => ?_, fun k => Nat.le_succ_of_le (h.dver k), fun k d hd => (h.deps k d hd).grow hg,
        fun d hd => (h.acc d hd).grow hg, fun f d hd => (h.eff f d hd).grow hg, h.run⟩, hg,
        fun e => by simp only [St.ch] at e; omega⟩
      simp only [upd]
      split
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (h.sver j)

/-- The specification of each task (see `Nice`). -/
def Spec (P : Pr) (s : St) (r : R) : Task → Prop
  | .get (.d k) => Nice P s r.1 ∧ (k ∉ s.busy → (r.1.ders k).val = some r.2 ∧
      (r.1.ch = s.ch → Fresh r.1 s.busy k))
  | .upd k => Nice P s r.1 ∧ r.1.act = s.act ∧ (k ∈ s.busy → ∃ x, r = (s, .error x)) ∧
      (k ∉ s.busy → r.2 = .ok .undef ∧ (r.1.ders k).val.isSome ∧ (r.1.ch = s.ch → Fresh r.1 s.busy k))
  | .chk ds => Nice P s r.1 ∧ r.1.act = s.act ∧ (r.1.ch = s.ch →
      (isClean r.2 = true → ∀ d ∈ ds, UpToDate r.1 s.busy d) ∧
      ((∀ d ∈ ds, UpToDate s s.busy d) → isClean r.2 = true))
  | .exec k => k ∉ s.busy → SInv P r.1 ∧ Grow s r.1 ∧ r.1.act = s.act ∧ r.2 = .ok .undef ∧
      (r.1.ders k).val.isSome ∧ (r.1.ch = s.ch →
        (∀ j, Fresh s (k :: s.busy) j → r.1.ders j = s.ders j) ∧ Fresh r.1 s.busy k ∧
        ∀ j, r.1.ders j = s.ders j ∨ Fresh r.1 s.busy j)
  | _ => Nice P s r.1

theorem nice_andThen {s : St} {r : R} {f : St → Val → R} (l1 : Le P s r.1)
    (l2 : ∀ s v, Le P s (f s v).1) (h : (r.andThen f).1.oof = false) (h1 : r.1.oof = false → Nice P s r.1)
    (h2 : ∀ v, r.2 = .ok v → SInv P r.1 → (f r.1 v).1.oof = false → Nice P r.1 (f r.1 v).1) :
    Nice P s (r.andThen f).1 := by
  have h0 := h1 (andThen_oof l2 h)
  unfold R.andThen at h ⊢
  cases hr : r.2 with
  | ok v =>
    simp only [hr] at h ⊢
    exact h0.trans l1 (l2 _ _) (h2 v hr h0.inv h)
  | error x => exact h0

theorem commitD_parts (s : St) (k : DId) (v : Except Val Val) (ds : List Dep) :
    (commitD s k v ds).src = s.src ∧ (commitD s k v ds).sver = s.sver ∧ (commitD s k v ds).effs = s.effs ∧
    (commitD s k v ds).ch = s.ch := by
  unfold commitD; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem sameVal_eq {o : Option (Except Val Val)} {v : Except Val Val} (h : sameVal o v = true) :
    o = some v := by
  unfold sameVal at h
  split at h
  · simp only [decide_eq_true_eq] at h; rw [h]
  · cases h

theorem commitD_self (s : St) (k : DId) (v : Except Val Val) (ds : List Dep) :
    ((commitD s k v ds).ders k).val = some v ∧ ((commitD s k v ds).ders k).deps = ds := by
  unfold commitD
  dsimp only
  split
  · rename_i h; exact ⟨by simp [upd, sameVal_eq h], by simp [upd]⟩
  · exact ⟨by simp [upd], by simp [upd]⟩

theorem commitD_other (s : St) (k : DId) (v : Except Val Val) (ds : List Dep) {j : DId} (h : j ≠ k) :
    (commitD s k v ds).ders j = s.ders j := by
  unfold commitD; dsimp only; split <;> simp [upd, h]

theorem grow_commitD {s : St} (k : DId) (v : Except Val Val) (ds : List Dep) :
    Grow s (commitD s k v ds) := by
  by_cases hs : sameVal (s.ders k).val v = true
  · have e : commitD s k v ds = { s with ders := upd s.ders k { (s.ders k) with deps := ds } } := by
      unfold commitD; simp [hs]
    rw [e]
    refine ⟨Nat.le_refl _, fun x => .inl ?_, fun j h => ?_⟩
    · cases x with
      | src i => exact ⟨rfl, rfl⟩
      | d j => by_cases hj : j = k <;> simp [St.curVer, St.cur, upd, hj]
    · by_cases hj : j = k
      · subst hj; simpa [upd] using h
      · simpa [upd, hj] using h
  · have e : commitD s k v ds = { s with ders := upd s.ders k { (s.ders k) with
        val := some v, ver := s.wv + 1, deps := ds }, wv := s.wv + 1 } := by
      unfold commitD; simp [hs]
    rw [e]
    refine ⟨Nat.le_succ _, fun x => ?_, fun j h => ?_⟩
    · cases x with
      | src i => exact .inl ⟨rfl, rfl⟩
      | d j =>
        by_cases hj : j = k
        · exact .inr (by simp [St.curVer, upd, hj])
        · exact .inl (by simp [St.curVer, St.cur, upd, hj])
    · by_cases hj : j = k
      · simp [upd, hj]
      · simpa [upd, hj] using h

theorem commitD_dver {s : St} (h : ∀ k, (s.ders k).ver ≤ s.wv) (k : DId) (v : Except Val Val)
    (ds : List Dep) (j : DId) : ((commitD s k v ds).ders j).ver ≤ (commitD s k v ds).wv := by
  unfold commitD
  dsimp only
  split
  · by_cases hj : j = k
    · subst hj; simpa [upd] using h j
    · simpa [upd, hj] using h j
  · by_cases hj : j = k
    · simp [upd, hj]
    · simpa [upd, hj] using Nat.le_succ_of_le (h j)

/-- The end of the evaluation of the derived `k` (see `Spec`). -/
theorem spec_exec {n : Nat} {k : DId} {s : St} {r : R}
    (hr : go P n (.ex .undef (s.ders k).e) (s.enterD k) = r) (h : SInv P s) (ho : r.1.oof = false)
    (hn : Nice P (s.enterD k) r.1) (hk : k ∉ s.busy) : SInv P (leaveD s k r) ∧ Grow s (leaveD s k r) ∧
      ((leaveD s k r).ders k).val.isSome ∧ ((leaveD s k r).ch = s.ch →
        (∀ j, Fresh s (k :: s.busy) j → (leaveD s k r).ders j = s.ders j) ∧ Fresh (leaveD s k r) s.busy k ∧
        ∀ j, (leaveD s k r).ders j = s.ders j ∨ Fresh (leaveD s k r) s.busy j) := by
  have hle : Le P (s.enterD k) r.1 := by rw [← hr]; exact go_le _ _ _
  let s1 : St := { r.1 with act := s.act, aeff := s.aeff, busy := s.busy }
  have e : leaveD s k r = commitD s1 k r.2 r.1.acc := rfl
  obtain ⟨p1, p2, p3, p4⟩ := commitD_parts s1 k r.2 r.1.acc
  obtain ⟨c1, c2⟩ := commitD_self s1 k r.2 r.1.acc
  have g0 : Grow s s1 := (Grow.congr (s := s) (s' := s.enterD k) rfl rfl rfl rfl).trans
    (hn.grow.trans (Grow.congr (s := r.1) (s' := s1) rfl rfl rfl rfl))
  have g1 : Grow s1 (leaveD s k r) := grow_commitD k r.2 r.1.acc
  have dok : ∀ d, DOK r.1 d → DOK (leaveD s k r) d := fun d hd =>
    (hd.grow (Grow.congr (s' := s1) rfl rfl rfl rfl)).grow g1
  have hexp : (r.1.ders k).e = (s.ders k).e := (hle.expr k).1
  have hpast : Past r.1 (commitD s1 k r.2 r.1.acc) :=
    (core_ctx (P := P) r.1 _ _ _).past.trans (core_commitD (P := P) s1 k r.2 r.1.acc).past
  refine ⟨?_, g0.trans g1, by rw [e, c1]; rfl, fun hsw => ?_⟩
  · refine ⟨fun i => ?_, commitD_dver (s := s1) hn.inv.dver k r.2 r.1.acc, fun j d hd => ?_, fun d hd => ?_,
      fun f d hd => ?_, fun j v hv => ?_⟩
    · have := (commitD_parts s1 k r.2 r.1.acc).2.1
      rw [e, this]; exact Nat.le_trans (hn.inv.sver i) g1.wv
    · by_cases hj : j = k
      · subst hj; rw [e, c2] at hd; exact dok d (hn.inv.acc d hd)
      · rw [e, commitD_other _ _ _ _ hj] at hd; exact dok d (hn.inv.deps j d hd)
    · have ha : (leaveD s k r).acc = s.acc := by
        unfold St.acc; rw [e, (commitD_ctx s1 k r.2 r.1.acc).1]
      exact (h.acc d (ha ▸ hd)).grow (g0.trans g1)
    · rw [e, p3] at hd; exact dok d (hn.inv.eff f d hd)
    · by_cases hj : j = k
      · subst hj
        rw [e, c1] at hv; cases hv
        rw [e, c2, show ((commitD s1 j r.2 r.1.acc).ders j).e = (s.ders j).e from
          ((core_commitD (P := P) s1 j r.2 r.1.acc).expr j).1.trans hexp]
        exact ⟨n, s.enterD j, r.1, rfl, rfl, hr, ho, rfl, hpast⟩
      · rw [e, commitD_other _ _ _ _ hj] at hv ⊢; exact (hn.inv.run j v hv).keep hpast
  · have hsw' : r.1.ch = (s.enterD k).ch := by rw [e, p4] at hsw; exact hsw
    obtain ⟨k1, n1, f1⟩ := hn.keep hsw'
    have hsv : r.1.sver = s.sver := (hle.src hsw').2
    have hin : ∀ {j}, Fresh s (k :: s.busy) j → r.1.ders j = s.ders j := fun hj =>
      k1 _ (Fresh.congr (s := s) (s' := s.enterD k) rfl rfl hj)
    -- a derived that is up to date without `k` is unchanged by the commit of `k`
    have hout : ∀ j, Fresh r.1 (k :: s.busy) j → (leaveD s k r).ders j = r.1.ders j := fun j hj => by
      have hjk : j ≠ k := fun e => hj.notMem (by simp [e])
      rw [e, commitD_other _ _ _ _ hjk]
    have hfk : Fresh (leaveD s k r) s.busy k := by
      have hd : ∀ d ∈ r.1.acc, UpToDate (leaveD s k r) s.busy d := fun d hd => by
        rcases n1 d hd with hd | hd
        · simp [St.acc, St.enterD] at hd
        · exact (hd.keep (by rw [e, p2]) hout).uncons
      refine .mk hk (by rw [e]; exact c1) (fun d hm => (hd d ?_).1) (fun d hm => (hd d ?_).2) <;>
        (rw [e, c2] at hm; exact hm)
    refine ⟨fun j hj => ?_, hfk, fun j => ?_⟩
    · rw [hout j (hj.keep hsv fun i hi => hin hi), hin hj]
    · by_cases hj : j = k
      · subst hj; exact .inr hfk
      · rcases f1 j with e' | e'
        · exact .inl (by rw [e, commitD_other _ _ _ _ hj]; exact e')
        · exact .inr (e'.keep (by rw [e, p2]) hout).uncons

/-- A handler function runs in another context, which is restored. -/
theorem nice_restore {s s0 : St} {r : R} (h : SInv P s) (h1 : s0.src = s.src) (h2 : s0.sver = s.sver)
    (h3 : s0.wv = s.wv) (h4 : s0.ders = s.ders) (h6 : s0.ch = s.ch) (h7 : s0.busy = s.busy)
    (hn : Nice P s0 r.1) : Nice P s (restore s r).1 := by
  have g : Grow s (restore s r).1 := (Grow.congr h1 h2 h3 h4).trans (hn.grow.trans (Grow.congr rfl rfl rfl rfl))
  refine ⟨hn.inv.congr rfl rfl rfl rfl rfl (fun d hd => ?_), g, fun e => ⟨fun j hj => ?_, fun d hd => .inl hd, fun j => ?_⟩⟩
  · exact ((h.acc d hd).grow (Grow.congr h1 h2 h3 h4)).grow hn.grow
  · have := (hn.keep (e.trans h6.symm)).1 j (by rw [h7]; exact hj.congr h4 h2)
    exact this.trans (by rw [h4])
  · rcases (hn.keep (e.trans h6.symm)).2.2 j with e' | e'
    · exact .inl (e'.trans (by rw [h4]))
    · rw [h7] at e'; exact .inr (Fresh.congr (s := r.1) (s' := (restore s r).1) rfl rfl e')

theorem SInv.quiet {s : St} (h : SInv P s) (l : List Obs) : SInv P (s.quiet.obs l) :=
  h.congr rfl rfl rfl rfl rfl (by simp [St.acc, St.quiet, St.obs])

section

variable {n : Nat} (ih : ∀ t s, SInv P s → (go P n t s).1.oof = false → Spec P s (go P n t s) t)

include ih

theorem nice_callVal (x : Nat) (v : Val) {s : St} (h : SInv P s)
    (ho : (callVal (go P n) x v s).1.oof = false) : Nice P s (callVal (go P n) x v s).1 := by
  unfold callVal at ho ⊢
  split
  · exact ih _ _ h ho
  · exact nice_obs h _
  · exact Nice.refl h

theorem nice_finishH (x : Nat) (key : String) (e : Ex) {r : R} (h : SInv P r.1)
    (ho : (finishH P (go P n) x key e r).1.oof = false) :
    Nice P r.1 (finishH P (go P n) x key e r).1 := by
  have h1 : Nice P r.1 (if warns P e r.2 then r.1.obs [.warn x key] else r.1) := by
    split
    · exact nice_obs h _
    · exact Nice.refl h
  have l1 : Le P r.1 (if warns P e r.2 then r.1.obs [.warn x key] else r.1) := by
    split
    · rename_i hw
      exact le_obs _ _ (fun hd => by simp [warns, hd] at hw)
    · exact Le.refl _
  unfold finishH at ho ⊢
  dsimp only at ho ⊢
  split
  · exact h1
  · rename_i v hv
    split
    · exact h1
    · rename_i hn
      refine h1.trans l1 (le_callVal (go_le n) x _ _) (nice_callVal ih x v h1.inv ?_)
      simpa [hv, hn] using ho

theorem nice_runH (x : Nat) (l : Lis) (cur : Val) {s : St} (h : SInv P s)
    (ho : (runH P (go P n) x l cur s).1.oof = false) : Nice P s (runH P (go P n) x l cur s).1 := by
  unfold runH at ho ⊢
  split
  · rename_i e; simp only [e] at ho; exact nice_callVal ih x _ h ho
  · rename_i e; simp only [e] at ho; exact nice_callVal ih x _ h ho
  · rename_i e; simp only [e] at ho
    have h1 := ih _ _ h ((le_finishH (go_le n) x _ _ _).oof ho)
    exact h1.trans (go_le n _ _) (le_finishH (go_le n) x _ _ _) (nice_finishH ih x _ _ h1.inv ho)
  · rename_i e; simp only [e] at ho
    have h1 := (ih _ _ h ((le_finishH (go_le n) x _ _ _).oof ho)).1
    exact h1.trans (go_le n _ _) (le_finishH (go_le n) x _ _ _) (nice_finishH ih x _ _ h1.inv ho)
  · exact nice_obs h _

end

/-- **UpdateDerived of a derived that is up to date does nothing** (sec-updatederived, sec-isdirty): its
    expression is not evaluated. -/
theorem fresh_noop : ∀ (n : Nat) (s : St), s.oof = false →
    (∀ k, Fresh s s.busy k → (go P n (.upd k) s).1.oof = false → go P n (.upd k) s = (s, .ok .undef)) ∧
    (∀ ds, (∀ d ∈ ds, UpToDate s s.busy d) → (go P n (.chk ds) s).1.oof = false →
      go P n (.chk ds) s = (s, .ok (.bool false)))
  | 0, s, _ => ⟨fun k _ h => by simp [go] at h, fun ds _ h => by simp [go] at h⟩
  | n + 1, s, hs => by
    refine ⟨fun k hf ho => ?_, fun ds hd ho => ?_⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hf.isSome
      rw [go_upd] at ho ⊢
      simp only [hf.notMem, ↓reduceIte, hv] at ho ⊢
      let sb : St := { s with busy := k :: s.busy }
      have hc : (go P n (.chk (s.ders k).deps) sb).1.oof = false := by
        split at ho
        · exact ho
        · exact (go_le n (.exec k) (checkIn (go P n) k s).1).oof ho
      have := (fresh_noop n sb hs).2 (s.ders k).deps (fun d hm => by
        have := hf.dep_avoid hm
        exact ⟨this.1, fun j hj => Fresh.congr (s := s) (s' := sb) rfl rfl (this.2 j hj)⟩) hc
      have e : checkIn (go P n) k s = (s, .ok (.bool false)) := by
        show ({ (go P n (.chk (s.ders k).deps) sb).1 with busy := s.busy },
          (go P n (.chk (s.ders k).deps) sb).2) = _
        rw [this]
      rw [e]; rfl
    · cases ds with
      | nil => rfl
      | cons d ds =>
        have h1 := hd d (List.mem_cons_self ..)
        have h2 := fun d hm => hd d (List.mem_cons_of_mem _ hm)
        obtain ⟨sig, ver, v⟩ := d
        cases sig with
        | src i =>
          have hv : s.sver i = ver := h1.1
          rw [go_chk_src, ite_eq_left hv] at ho ⊢
          exact (fresh_noop n s hs).2 ds h2 ho
        | d k =>
          have hf := h1.2 k rfl
          rw [go_chk_d, ite_eq_right hf.notMem] at ho ⊢
          have ho1 : (go P n (.upd k) s).1.oof = false := by
            split at ho
            · exact (go_le n _ _).oof ho
            · exact ho
          have e := (fresh_noop n s hs).1 k hf ho1
          have hv : (s.ders k).ver = ver := h1.1
          rw [e] at ho ⊢
          rw [ite_eq_left (by exact hv)] at ho ⊢
          exact (fresh_noop n s hs).2 ds h2 ho

/-- **What every task does to the deriveds** (sec-get, sec-updatederived, sec-isdirty), see `Spec`. -/
theorem go_spec : ∀ (n : Nat) (t : Task) (s : St), SInv P s → (go P n t s).1.oof = false →
    Spec P s (go P n t s) t
  | 0, t, s, _, ho => by simp [go] at ho
  | n + 1, .ex t e, s, h, ho => by
    have ih := go_spec n
    have le := go_le (P := P) n
    have ihe : ∀ t e s, SInv P s → (go P n (.ex t e) s).1.oof = false → Nice P s (go P n (.ex t e) s).1 :=
      fun t e s => ih (.ex t e) s
    show Nice P s _
    cases e with
    | lit v => exact Nice.refl h
    | func a b => exact Nice.congr h rfl rfl rfl rfl rfl rfl (le (.ex t (.func a b)) s |> fun _ => (go_le (P := P) (n + 1) (.ex t (.func a b)) s).toCore.past)
    | sv i =>
      cases n with
      | zero => simp [go] at ho
      | succ m => exact ih (.get (.src i)) s h ho
    | dv j => exact (ih (.get (.d (.der j))) s h ho).1
    | cell i => exact Nice.refl h
    | this => exact Nice.refl h
    | tracking => exact Nice.refl h
    | mkEffect => simp only [go]; split <;> exact Nice.refl h
    | out l a => exact nice_andThen (le _ _) (fun s v => le_obs s _ (by simp)) ho (ihe _ _ _ h) fun v _ h _ => nice_obs h _
    | fail a => exact nice_andThen (le _ _) (fun s v => Le.refl s) ho (ihe _ _ _ h) fun v _ h _ => Nice.refl h
    | call f =>
      refine nice_andThen (le _ _) (fun s v => le_applyV le v s) ho (ihe _ _ _ h) fun v _ h ho => ?_
      unfold applyV at ho ⊢
      split
      · exact ih _ _ h ho
      · exact Nice.refl h
    | tagged f =>
      refine nice_andThen (le _ _) (fun s v => le_applyV le v s) ho (ihe _ _ _ h) fun v _ h ho => ?_
      unfold applyV at ho ⊢
      split
      · exact ih _ _ h ho
      · exact Nice.refl h
    | pick a => exact ihe _ _ _ h ho
    | new_ => exact Nice.refl h
    | setS i a =>
      exact nice_andThen (le _ _) (fun s v => le_writeS s i v v) ho (ihe _ _ _ h) fun v _ h _ => nice_writeS h i v v
    | setC i a =>
      exact nice_andThen (P := P) (le _ _) (fun s v => ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _,
        rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩,
        ActLe.refl _, rfl, rfl⟩) ho (ihe _ _ _ h) fun v _ h _ => Nice.congr h rfl rfl rfl rfl rfl rfl
    | incr i =>
      exact nice_andThen (le _ _) (fun s v => le_writeS s i v.succ v) ho (ih (.get (.src i)) s h)
        fun v _ h _ => nice_writeS h i _ _
    | seq a b =>
      exact nice_andThen (le _ _) (fun s v => le (.ex t b) s) ho (ihe _ _ _ h) fun v _ h ho => ihe _ _ _ h ho
    | cond c a b =>
      exact nice_andThen (le _ _) (fun s v => le (.ex t (if v.truthy then a else b)) s) ho (ihe _ _ _ h)
        fun v _ h ho => ihe _ _ _ h ho
    | fire x ty => exact ih (.disp (handlersAt s x ty)) s h ho
  | n + 1, .call c t, s, h, ho => by
    have h1 := nice_obs h [.enter c (if (s.clos c).arrow then (s.clos c).lex else t)]
    exact h1.trans (le_obs s _ (by simp)) (go_le n _ _) (go_spec n (.ex _ _) _ h1.inv ho)
  | n + 1, .get (.src i), s, h, _ => by
    refine nice_record h _ ⟨h.sver i, fun _ v hv => by cases hv; rfl⟩ ⟨rfl, fun j hj => by cases hj⟩
  | n + 1, .get (.d k), s, h, ho => by
    by_cases hk : k ∈ s.busy
    · have e : go P (n + 1) (.get (.d k)) s = selfRead s k := by rw [go_get_d, ite_eq_left hk]
      show Nice P s (go P (n + 1) (.get (.d k)) s).1 ∧ (_ → _)
      rw [e]
      exact ⟨nice_selfRead h k, fun hk' => absurd hk hk'⟩
    · have ho1 : (go P n (.upd k) s).1.oof = false := by
        rw [go_get_d, ite_eq_right hk] at ho
        exact andThen_oof (P := P) (fun s v => le_record s _) ho
      obtain ⟨h1, _, h2, h3⟩ := go_spec n (.upd k) s h ho1
      have l1 := go_le (P := P) n (.upd k) s
      obtain ⟨e2, hsm, hf⟩ := h3 hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsm
      have e : go P (n + 1) (.get (.d k)) s = (record (go P n (.upd k) s).1 ⟨.d k,
          ((go P n (.upd k) s).1.ders k).ver, some v⟩, v) := by
        rw [go_get_d, ite_eq_right hk]
        unfold R.andThen
        simp only [e2, hv, Option.getD_some]
      show Nice P s (go P (n + 1) (.get (.d k)) s).1 ∧ (_ → _)
      rw [e]
      have hd : DOK (go P n (.upd k) s).1 ⟨.d k, ((go P n (.upd k) s).1.ders k).ver, some v⟩ :=
        ⟨h1.inv.dver k, fun _ v' hv' => by cases hv'; exact hv⟩
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := record_parts (go P n (.upd k) s).1 ⟨.d k,
          ((go P n (.upd k) s).1.ders k).ver, some v⟩
      obtain ⟨i1, g1⟩ := nice_record' h1.inv _ hd
      refine ⟨⟨i1, h1.grow.trans g1, fun e => ?_⟩, fun _ => ⟨by rw [q4]; exact hv, fun e => ?_⟩⟩
      · rw [q7] at e
        have hu : UpToDate (go P n (.upd k) s).1 (go P n (.upd k) s).1.busy ⟨.d k,
            ((go P n (.upd k) s).1.ders k).ver, some v⟩ :=
          ⟨rfl, fun j hj => by cases hj; rw [l1.busy]; exact hf e⟩
        have h4 := nice_record h1.inv _ hd hu
        exact (h1.trans l1 (le_record _ _) h4).keep (by rw [q7]; exact e)
      · rw [q7] at e; exact (hf e).congr q4 q2
  | n + 1, .upd k, s, h, ho => by
    have ih := go_spec n
    have le := go_le (P := P) n
    show Nice P s _ ∧ _ ∧ _ ∧ _
    have ho0 := ho
    rw [go_upd] at ho ⊢
    by_cases hk : k ∈ s.busy
    · simp only [hk, ↓reduceIte]
      exact ⟨Nice.refl h, trivial, fun _ => ⟨_, rfl⟩, fun h => absurd trivial h⟩
    simp only [hk, ↓reduceIte] at ho ⊢
    -- the evaluation of `k` from the state `s1` after the check of its dependencies
    have hex : ∀ s1, Le P s s1 → SInv P s1 → Grow s s1 → s1.act = s.act →
        (s1.ch = s.ch → ¬ Fresh s s.busy k ∧ (∀ j, Fresh s (k :: s.busy) j → s1.ders j = s.ders j) ∧
          ∀ j, s1.ders j = s.ders j ∨ Fresh s1 (k :: s.busy) j) → (go P n (.exec k) s1).1.oof = false →
        Nice P s (go P n (.exec k) s1).1 ∧ (go P n (.exec k) s1).1.act = s.act ∧
        (go P n (.exec k) s1).2 = .ok .undef ∧ ((go P n (.exec k) s1).1.ders k).val.isSome ∧
        ((go P n (.exec k) s1).1.ch = s.ch → Fresh (go P n (.exec k) s1).1 s.busy k) := by
      intro s1 l1 i1 g1 ha hs ho
      obtain ⟨i2, g2, a2, r2, v2, f2⟩ := ih (.exec k) s1 i1 ho (by rw [l1.busy]; exact hk)
      have l2 := le (.exec k) s1
      have m1 := l1.toCore.ch; have m2 := l2.toCore.ch
      rw [l1.busy] at f2
      refine ⟨⟨i2, g1.trans g2, fun e => ?_⟩, a2.trans ha, r2, v2, fun e => (f2 (by omega)).2.1⟩
      have e1 : s1.ch = s.ch := by omega
      have e2 : (go P n (.exec k) s1).1.ch = s1.ch := by omega
      obtain ⟨hnf, k1, c1⟩ := hs e1
      obtain ⟨k2, f3, c2⟩ := f2 e2
      refine ⟨fun j hj => ?_, fun d hd => .inl ?_, fun j => ?_⟩
      · have hj1 := hj.cons hnf
        rw [k2 j (hj1.keep (l1.src e1).2 k1), k1 j hj1]
      · have : (go P n (.exec k) s1).1.acc = s.acc := by unfold St.acc; rw [a2, ha]
        exact this ▸ hd
      · rcases c2 j with e' | e'
        · rcases c1 j with e'' | e''
          · exact .inl (e'.trans e'')
          · exact .inr (e''.keep (l2.src e2).2 k2).uncons
        · exact .inr e'
    cases hv : (s.ders k).val with
    | none =>
      simp only [hv] at ho ⊢
      obtain ⟨a, b, c, d, e⟩ := hex s (Le.refl s) h (Grow.refl s) rfl
        (fun _ => ⟨fun hf => (by have := hf.isSome; simp [hv] at this), fun _ _ => rfl, fun _ => .inl rfl⟩) ho
      exact ⟨a, b, fun h => h.elim, fun _ => ⟨c, d, e⟩⟩
    | some v =>
      by_cases hnf : Fresh s s.busy k
      · have e := (fresh_noop (n + 1) s ((oof_before ho0))).1 k hnf ho0
        rw [go_upd, ite_eq_right hk, hv] at e
        simp only at e ⊢
        rw [e]
        exact ⟨Nice.refl h, rfl, fun h => h.elim, fun _ => ⟨rfl, hnf.isSome, fun _ => hnf⟩⟩
      simp only [hv] at ho ⊢
      let sb : St := { s with busy := k :: s.busy }
      have hb : SInv P sb := h.congr rfl rfl rfl rfl rfl h.acc
      have hc : (go P n (.chk (s.ders k).deps) sb).1.oof = false := by
        split at ho
        · exact ho
        · exact (le (.exec k) (checkIn (go P n) k s).1).oof ho
      obtain ⟨n1, a1, f1⟩ := ih (.chk (s.ders k).deps) sb hb hc
      have l0 := le (.chk (s.ders k).deps) sb
      have l1 := le_checkIn le k s
      -- the state after the check, with the list of deriveds being evaluated of `s`
      have i1 : SInv P (checkIn (go P n) k s).1 := n1.inv.congr rfl rfl rfl rfl rfl n1.inv.acc
      have g1 : Grow s (checkIn (go P n) k s).1 := (Grow.congr (s := s) (s' := sb) rfl rfl rfl rfl).trans
        (n1.grow.trans (Grow.congr rfl rfl rfl rfl))
      have k1 : (checkIn (go P n) k s).1.ch = s.ch →
          (∀ j, Fresh s (k :: s.busy) j → (checkIn (go P n) k s).1.ders j = s.ders j) ∧
          ∀ j, (checkIn (go P n) k s).1.ders j = s.ders j ∨ Fresh (checkIn (go P n) k s).1 (k :: s.busy) j :=
        fun e => ⟨fun j hj => (n1.keep e).1 j (Fresh.congr (s := s) (s' := sb) rfl rfl hj), fun j =>
          ((n1.keep e).2.2 j).imp id (Fresh.congr (s := (go P n (.chk (s.ders k).deps) sb).1)
            (s' := (checkIn (go P n) k s).1) rfl rfl)⟩
      split
      · rename_i hcl
        have hf : (checkIn (go P n) k s).1.ch = s.ch → Fresh (checkIn (go P n) k s).1 s.busy k := fun e => by
          have hd := (f1 e).1 hcl
          have hdk : (checkIn (go P n) k s).1.ders k = s.ders k := by
            rcases (k1 e).2 k with e' | e'
            · exact e'
            · exact absurd (List.mem_cons_self ..) e'.notMem
          have hd' : ∀ d ∈ ((checkIn (go P n) k s).1.ders k).deps,
              UpToDate (checkIn (go P n) k s).1 s.busy d := fun d hm => by
            rw [hdk] at hm
            have := (hd d hm).uncons
            exact ⟨this.1, fun j hj => Fresh.congr (s := (go P n (.chk (s.ders k).deps) sb).1)
              (s' := (checkIn (go P n) k s).1) rfl rfl (this.2 j hj)⟩
          exact .mk hk (hdk ▸ hv) (fun d hm => (hd' d hm).1) fun d hm => (hd' d hm).2
        refine ⟨⟨i1, g1, fun e => ⟨fun j hj => ?_, fun d hd => .inl ?_, fun j => ?_⟩⟩, a1, fun h => h.elim,
          fun _ => ⟨rfl, g1.some k (by rw [hv]; rfl), hf⟩⟩
        · exact (k1 e).1 j (hj.cons hnf)
        · have : (checkIn (go P n) k s).1.acc = s.acc := by
            have a1' : (checkIn (go P n) k s).1.act = s.act := a1
            unfold St.acc; rw [a1']
          exact this ▸ hd
        · rcases (k1 e).2 j with e' | e'
          · exact .inl e'
          · exact .inr e'.uncons
      · rename_i hcl
        rw [ite_eq_right hcl] at ho
        obtain ⟨a, b, c, d, e⟩ := hex _ l1 i1 g1 a1 (fun e => ⟨hnf, k1 e⟩) ho
        exact ⟨a, b, fun h => h.elim, fun _ => ⟨c, d, e⟩⟩
  | n + 1, .chk [], s, h, _ =>
    ⟨Nice.refl h, rfl, fun _ => ⟨fun _ d hd => (by cases hd), fun _ => rfl⟩⟩
  | n + 1, .chk (⟨.src i, ver, v⟩ :: ds), s, h, ho => by
    show Nice P s _ ∧ _ ∧ _
    rw [go_chk_src] at ho ⊢
    split
    · rename_i hi
      rw [ite_eq_left hi] at ho
      obtain ⟨n1, a1, f1⟩ := go_spec n (.chk ds) s h ho
      refine ⟨n1, a1, fun e => ⟨fun hc d hd => ?_, fun hd => (f1 e).2 fun d hm => hd d (List.mem_cons_of_mem _ hm)⟩⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨?_, fun j hj => by cases hj⟩
        show (go P n (.chk ds) s).1.sver i = ver
        rw [((go_le n _ _).src e).2]; exact hi
      · exact (f1 e).1 hc d hd
    · rename_i hi
      exact ⟨Nice.refl h, rfl, fun _ => ⟨fun hc => absurd hc (by simp [isClean]), fun hd => absurd (hd _ (List.mem_cons_self ..)).1 hi⟩⟩
  | n + 1, .chk (⟨.d k, ver, v⟩ :: ds), s, h, ho => by
    have ih := go_spec n
    have le := go_le (P := P) n
    show Nice P s _ ∧ _ ∧ _
    rw [go_chk_d] at ho ⊢
    by_cases hk : k ∈ s.busy
    · simp only [hk, ↓reduceIte]
      exact ⟨Nice.refl h, trivial, fun _ => ⟨fun hc => absurd hc (by simp [isClean]), fun hd =>
        absurd hk ((hd _ (List.mem_cons_self ..)).2 k rfl).notMem⟩⟩
    simp only [hk, ↓reduceIte] at ho ⊢
    have ho1 : (go P n (.upd k) s).1.oof = false := by
      split at ho
      · exact (le _ _).oof ho
      · exact ho
    obtain ⟨n1, a1, _, f1⟩ := ih (.upd k) s h ho1
    have l1 := le (.upd k) s
    split
    · rename_i hv
      rw [ite_eq_left hv] at ho
      obtain ⟨n2, a2, f2⟩ := ih (.chk ds) _ n1.inv ho
      have l2 := le (.chk ds) (go P n (.upd k) s).1
      have m1 := l1.toCore.ch; have m2 := l2.toCore.ch
      rw [l1.busy] at f2
      refine ⟨n1.trans l1 l2 n2, a2.trans a1, fun e => ?_⟩
      have e1 : (go P n (.upd k) s).1.ch = s.ch := by omega
      have e2 : (go P n (.chk ds) (go P n (.upd k) s).1).1.ch = (go P n (.upd k) s).1.ch := by omega
      refine ⟨fun hc d hd => ?_, fun hd => (f2 e2).2 fun d hm => n1.upToDate l1 e1 (hd d (List.mem_cons_of_mem _ hm))⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · have : UpToDate (go P n (.upd k) s).1 (go P n (.upd k) s).1.busy ⟨.d k, ver, v⟩ :=
          ⟨hv, fun j hj => by cases hj; rw [l1.busy]; exact (f1 hk).2.2 e1⟩
        have := n2.upToDate l2 e2 this
        rwa [l1.busy] at this
      · exact (f2 e2).1 hc d hd
    · rename_i hv
      refine ⟨n1, a1, fun e => ⟨fun hc => absurd hc (by simp [isClean]), fun hd => ?_⟩⟩
      have hd := hd _ (List.mem_cons_self ..)
      refine absurd ?_ hv
      rw [(n1.keep e).1 k (hd.2 k rfl)]; exact hd.1
  | n + 1, .exec k, s, h, ho => by
    intro hk
    have ho1 : (go P n (.ex .undef (s.ders k).e) (s.enterD k)).1.oof = false :=
      ((core_ctx (P := P) _ _ _ _).trans (core_commitD _ k _ _)).oof ho
    have h0 : SInv P (s.enterD k) := h.congr rfl rfl rfl rfl rfl (by simp [St.acc, St.enterD])
    obtain ⟨a, b, c, d⟩ := spec_exec rfl h ho1 (go_spec n (.ex .undef (s.ders k).e) (s.enterD k) h0 ho1) hk
    exact ⟨a, b, (commitD_ctx _ k _ _).1, rfl, c, d⟩
  | n + 1, .hnd x l, s, h, ho => by
    refine nice_restore h rfl rfl rfl rfl rfl rfl ?_ (s0 := s.quiet.obs [.run x l.key])
    exact nice_runH (go_spec n) x l _ (h.quiet _) ho
  | n + 1, .disp [], s, h, _ => Nice.refl h
  | n + 1, .disp ((x, l) :: hs), s, h, ho => by
    have ho1 : (report (go P n (.hnd x l) s)).oof = false := (go_le n _ _).oof ho
    have ho2 : (go P n (.hnd x l) s).1.oof = false := by
      unfold report at ho1; split at ho1 <;> exact ho1
    have h1 : Nice P s (go P n (.hnd x l) s).1 := go_spec n (.hnd x l) s h ho2
    have h2 : Nice P s (report (go P n (.hnd x l) s)) := by
      unfold report
      split
      · exact h1
      · exact h1.trans (go_le n _ _) ⟨⟨id, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, rfl, rfl, rfl, rfl,
          rfl, fun _ => ⟨rfl, rfl⟩, Nat.le_refl _, fun _ _ => rfl, [], by simp, by simp⟩, ActLe.refl _, rfl, rfl⟩
          (Nice.congr h1.inv rfl rfl rfl rfl rfl rfl)
    exact h2.trans (le_report s _ (go_le n _ _)) (go_le n _ _) (go_spec n (.disp hs) _ h2.inv ho)

/-! ## Reads of a derived that is being evaluated -/

/-- An evaluation that completes normally has not read a derived that was being evaluated: such a read throws, and the
    expressions of the programs do not catch exceptions. The other tasks leave ActiveReaction as it is. -/
def SomeSpec (s : St) (r : R) : Task → Prop
  | .ex .. | .call .. | .get _ => (∀ d ∈ s.acc, d.val ≠ none) → ∀ v, r.2 = .ok v → ∀ d ∈ r.1.acc, d.val ≠ none
  | _ => r.1.act = s.act

theorem some_andThen {r : R} {f : St → Val → R}
    (h1 : ∀ v, r.2 = .ok v → ∀ d ∈ r.1.acc, d.val ≠ none)
    (h2 : ∀ v, (∀ d ∈ r.1.acc, d.val ≠ none) → ∀ w, (f r.1 v).2 = .ok w → ∀ d ∈ (f r.1 v).1.acc, d.val ≠ none) :
    ∀ w, (r.andThen f).2 = .ok w → ∀ d ∈ (r.andThen f).1.acc, d.val ≠ none := by
  intro w
  unfold R.andThen
  split
  · rename_i v hv; exact h2 v (h1 v hv) w
  · intro h; cases h

theorem some_record {s : St} (h : ∀ d ∈ s.acc, d.val ≠ none) (g : Sg) (n : Nat) (v : Except Val Val) :
    ∀ d ∈ (record s ⟨g, n, some v⟩).acc, d.val ≠ none := by
  intro d hd
  rcases acc_record s _ hd with hd | rfl
  · exact h d hd
  · simp

theorem go_someSpec : ∀ (n : Nat) (t : Task) (s : St), SomeSpec s (go P n t s) t
  | 0, t, s => by cases t <;> simp [SomeSpec, go]
  | n + 1, .ex t e, s => by
    intro h
    have ih : ∀ t e s, (∀ d ∈ s.acc, d.val ≠ none) → ∀ v, (go P n (.ex t e) s).2 = .ok v →
        ∀ d ∈ (go P n (.ex t e) s).1.acc, d.val ≠ none := fun t e s => go_someSpec n (.ex t e) s
    have ihg : ∀ g s, (∀ d ∈ s.acc, d.val ≠ none) → ∀ v, (go P n (.get g) s).2 = .ok v →
        ∀ d ∈ (go P n (.get g) s).1.acc, d.val ≠ none := fun g s => go_someSpec n (.get g) s
    have ha : ∀ v s, (∀ d ∈ s.acc, d.val ≠ none) → ∀ w, (applyV (go P n) v s).2 = .ok w →
        ∀ d ∈ (applyV (go P n) v s).1.acc, d.val ≠ none := fun v s h => by
      unfold applyV; split
      · exact go_someSpec n (.call _ _) s h
      · exact fun _ _ => h
    have hw : ∀ s i v w, (∀ d ∈ s.acc, d.val ≠ none) → ∀ d ∈ (writeS s i v w).1.acc, d.val ≠ none := fun s i v w h => by
      unfold writeS; split
      · exact h
      · split <;> exact h
    cases e with
    | func a b => exact fun _ _ => h
    | sv i => exact ihg _ _ h
    | dv j => exact ihg _ _ h
    | mkEffect => simp only [go]; split <;> exact fun _ _ => h
    | out l a => exact some_andThen (ih _ _ _ h) fun _ h _ _ => h
    | fail a => exact some_andThen (ih _ _ _ h) fun _ h _ _ => h
    | call f => exact some_andThen (ih _ _ _ h) fun v h => ha v _ h
    | tagged f => exact some_andThen (ih _ _ _ h) fun v h => ha v _ h
    | pick a => exact ih _ _ _ h
    | setS i a => exact some_andThen (ih _ _ _ h) fun v h _ _ => hw _ _ _ _ h
    | setC i a => exact some_andThen (ih _ _ _ h) fun v h _ _ => h
    | incr i => exact some_andThen (ihg _ _ h) fun v h _ _ => hw _ _ _ _ h
    | seq a b => exact some_andThen (ih _ _ _ h) fun v h => ih _ _ _ h
    | cond c a b => exact some_andThen (ih _ _ _ h) fun v h => ih _ _ _ h
    | fire x ty =>
      have e : (go P n (.disp (handlersAt s x ty)) s).1.act = s.act := go_someSpec n (.disp (handlersAt s x ty)) s
      intro v _ d hd
      refine h d ?_
      have hd : d ∈ (go P n (.disp (handlersAt s x ty)) s).1.acc := hd
      unfold St.acc at hd ⊢; rw [e] at hd; exact hd
    | _ => exact fun _ _ => h
  | n + 1, .call c t, s => fun h => go_someSpec n (.ex _ _) (s.obs [.enter c (if (s.clos c).arrow then (s.clos c).lex else t)]) h
  | n + 1, .get (.src i), s => fun h _ _ => some_record h _ _ _
  | n + 1, .get (.d k), s => by
    intro h
    rw [go_get_d]
    split
    · intro v hv; cases hv
    · have e : (go P n (.upd k) s).1.act = s.act := go_someSpec n (.upd k) s
      have h' : ∀ d ∈ (go P n (.upd k) s).1.acc, d.val ≠ none := by unfold St.acc at h ⊢; rw [e]; exact h
      exact some_andThen (fun _ _ => h') fun _ h _ _ => some_record h _ _ _
  | n + 1, .upd k, s => by
    show (go P (n + 1) (.upd k) s).1.act = s.act
    have hx : ∀ s, (go P n (.exec k) s).1.act = s.act := fun s => go_someSpec n (.exec k) s
    have hc : (checkIn (go P n) k s).1.act = s.act :=
      go_someSpec n (.chk (s.ders k).deps) { s with busy := k :: s.busy }
    rw [go_upd]
    split
    · rfl
    · split
      · exact hx s
      · split
        · exact hc
        · exact (hx _).trans hc
  | n + 1, .chk [], s => rfl
  | n + 1, .chk (⟨.src i, ver, v⟩ :: ds), s => by
    show (go P (n + 1) (.chk (⟨.src i, ver, v⟩ :: ds)) s).1.act = s.act
    rw [go_chk_src]
    split
    · exact go_someSpec n (.chk ds) s
    · rfl
  | n + 1, .chk (⟨.d k, ver, v⟩ :: ds), s => by
    show (go P (n + 1) (.chk (⟨.d k, ver, v⟩ :: ds)) s).1.act = s.act
    have hu : (go P n (.upd k) s).1.act = s.act := go_someSpec n (.upd k) s
    rw [go_chk_d]
    split
    · rfl
    · split
      · exact (go_someSpec n (.chk ds) (go P n (.upd k) s).1).trans hu
      · exact hu
  | n + 1, .exec k, s => (commitD_ctx _ k _ _).1
  | n + 1, .hnd x l, s => rfl
  | n + 1, .disp [], s => rfl
  | n + 1, .disp ((x, l) :: hs), s => by
    have h1 : (go P n (.hnd x l) s).1.act = s.act := go_someSpec n (.hnd x l) s
    have h2 : (report (go P n (.hnd x l) s)).act = s.act := by unfold report; split <;> exact h1
    exact (go_someSpec n (.disp hs) (report (go P n (.hnd x l) s))).trans h2

/-- The recorded reads of an evaluation that completed normally all have a value. -/
theorem go_some (n : Nat) (t : Task) (s : St) (h : ∀ d ∈ s.acc, d.val ≠ none) (v : Val)
    (hv : (go P n t s).2 = .ok v) : ∀ d ∈ (go P n t s).1.acc, d.val ≠ none := by
  have h1 := go_someSpec (P := P) n t s
  have key : (go P n t s).1.act = s.act → ∀ d ∈ (go P n t s).1.acc, d.val ≠ none := fun e => by
    unfold St.acc at h ⊢; rw [e]; exact h
  cases t with
  | ex t e => exact h1 h v hv
  | call c t => exact h1 h v hv
  | get g => exact h1 h v hv
  | upd k => exact key h1
  | chk ds => exact key h1
  | exec k => exact key h1
  | hnd x l => exact key h1
  | disp hs => exact key h1

theorem EvalOf.some {s : St} {k : DId} {e : Ex} {deps : List Dep} {v : Val} (h : EvalOf P s k e deps (.ok v)) :
    ∀ d ∈ deps, d.val ≠ none := by
  obtain ⟨n, s0, s1, h1, _, h3, _, rfl, _⟩ := h
  have := go_some (P := P) n (.ex .undef e) s0 (by simp [St.acc, h1]) v (by rw [h3])
  rwa [h3] at this

end SvelteRender.Pkg12Events04

