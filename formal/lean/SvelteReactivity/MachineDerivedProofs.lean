/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): the invariant of the deriveds of
  `MachineDerived.lean` and its preservation by UpdateDerived, Get, Set, AssignDerived and
  disconnection; consistency, memoization, the frame of a write, untracked reads, exceptions and
  writable deriveds in the graph.

  Clause references: sec-get, sec-isdirty, sec-updatederived, sec-executederived,
  sec-updatereaction, sec-commitdependencies, sec-setderivedvalue, sec-assignderived,
  sec-internalset, sec-untrack, sec-removereaction.
-/
import SvelteReactivity.MachineDerived

set_option linter.unusedSectionVars false

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type}

/-! ### Programs -/

namespace XProg

/-- A program's result and tracked reads depend only on the answers to the tracked reads it
  makes (the untracked reads being answered by the same `u`). -/
theorem eval_congr (o₁ o₂ u : Sig → Except X V) : ∀ (p : XProg V X),
    (∀ s ∈ p.treads o₁ u, o₁ s = o₂ s) →
    p.eval o₁ u = p.eval o₂ u ∧ p.treads o₁ u = p.treads o₂ u ∧ p.ureadsOf o₁ u = p.ureadsOf o₂ u
  | ret _, _ => ⟨rfl, rfl, rfl⟩
  | throw _, _ => ⟨rfl, rfl, rfl⟩
  | read s k, h => by
    have hs : o₁ s = o₂ s := h s (by simp [treads])
    have ih := eval_congr o₁ o₂ u (k (o₁ s)) (fun s' hs' => h s' (by simp [treads, hs']))
    simp only [eval, treads, ureadsOf, ← hs]
    exact ⟨ih.1, by rw [ih.2.1], ih.2.2⟩
  | readU s k, h => by
    have ih := eval_congr o₁ o₂ u (k (u s)) (fun s' hs' => h s' (by simpa [treads] using hs'))
    simp only [eval, treads, ureadsOf]
    exact ⟨ih.1, ih.2.1, by rw [ih.2.2]⟩
  | signal next, h => by
    have ih := eval_congr o₁ o₂ u next (fun s' hs' => h s' (by simpa [treads] using hs'))
    simp only [eval, treads, ureadsOf]
    exact ih

end XProg

/-! ### Dependency lists -/

theorem lookup_recordX_self (acc : List (Dep (Except X V))) (s : Sig) (ver : Nat) (x : Except X V)
    (h : lookup acc s = none) : lookup (recordX acc s ver x) s = some x := by
  unfold recordX
  simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [lookup_append_of_none _ h]
  simp [lookup]

theorem recordX_prefix (acc : List (Dep (Except X V))) (s : Sig) (ver : Nat) (x : Except X V) :
    ∃ t, recordX acc s ver x = acc ++ t := by
  unfold recordX
  split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

theorem mem_recordX {acc : List (Dep (Except X V))} {s : Sig} {ver : Nat} {x : Except X V}
    {d : Dep (Except X V)} (h : d ∈ recordX acc s ver x) : d ∈ acc ∨ d = ⟨s, ver, x⟩ := by
  unfold recordX at h
  split at h
  · exact .inl h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · simp at h; exact .inr h

theorem lookup_isSome_recordX (acc : List (Dep (Except X V))) (s : Sig) (ver : Nat) (x : Except X V) :
    (lookup (recordX acc s ver x) s).isSome := by
  unfold recordX
  split
  · assumption
  · rename_i h
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    rw [lookup_append_of_none _ h]; simp [lookup]

theorem lookup_prefix {l t : List (Dep (Except X V))} {s : Sig} (h : (lookup l s).isSome) :
    lookup (l ++ t) s = lookup l s := lookup_append_of_isSome t h

section
variable [Inhabited V] [DecidableEq V]

/-! ### Freshness -/

/-- The rank of a signal for the recursion on the topological numbering. -/
def sigRank : Sig → Nat
  | .src _ => 0
  | .der j => j + 1

/-- A signal is **up to date** (fresh): a source always; a derived when it has a value, its
  status is not `dirty`, and each of its dependencies has the recorded version and is up to date
  (with a smaller number). A Get of an up-to-date derived runs nothing (sec-isdirty,
  req reactivity.derived.memo). -/
def fresh (st : DS V X R) : Sig → Prop
  | .src _ => True
  | .der j => (st.dval j).isSome = true ∧ st.force j = false ∧
      ∀ d ∈ st.deps j, st.curVer d.sig = d.ver ∧
        ∀ m, d.sig = .der m → ∃ _ : m < j, fresh st (.der m)
termination_by s => sigRank s
decreasing_by simp [sigRank]; omega

theorem fresh_der (st : DS V X R) (j : Nat) : fresh st (.der j) ↔
    ((st.dval j).isSome = true ∧ st.force j = false ∧
      ∀ d ∈ st.deps j, st.curVer d.sig = d.ver ∧
        ∀ m, d.sig = .der m → ∃ _ : m < j, fresh st (.der m)) := by
  rw [fresh]

/-- What a step of the machine leaves unchanged: every up-to-date derived keeps its value,
  version, dependencies and status, and the sources keep their values and versions. -/
structure Frame (st st' : DS V X R) : Prop where
  der : ∀ m, fresh st (.der m) → st'.dval m = st.dval m ∧ st'.dver m = st.dver m ∧
    st'.deps m = st.deps m ∧ st'.force m = st.force m
  sval : st'.sval = st.sval
  sver : st'.sver = st.sver

theorem fresh_frame {st st' : DS V X R} (hF : Frame st st') : ∀ (s : Sig), fresh st s → fresh st' s
  | .src _, _ => by rw [fresh]; trivial
  | .der j, h => by
    rw [fresh_der] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have hj := hF.der j (by rw [fresh_der]; exact ⟨h1, h2, h3⟩)
    refine ⟨by rw [hj.1]; exact h1, by rw [hj.2.2.2]; exact h2, ?_⟩
    intro d hd
    rw [hj.2.2.1] at hd
    obtain ⟨hv, hm⟩ := h3 d hd
    refine ⟨?_, ?_⟩
    · cases hs : d.sig with
      | src i => rw [hs] at hv; simp only [DS.curVer] at hv ⊢; rw [hF.sver]; exact hv
      | der m =>
        obtain ⟨_, hfm⟩ := hm m hs
        have := hF.der m hfm
        rw [hs] at hv; simp only [DS.curVer] at hv ⊢; rw [this.2.1]; exact hv
    · intro m hs
      obtain ⟨hlt, hfm⟩ := hm m hs
      exact ⟨hlt, fresh_frame hF (.der m) hfm⟩
termination_by s => sigRank s
decreasing_by simp [sigRank]; omega

theorem frame_cur {st st' : DS V X R} (hF : Frame st st') {s : Sig} (h : fresh st s) :
    st'.cur s = st.cur s ∧ st'.curVer s = st.curVer s := by
  cases s with
  | src i => simp only [DS.cur, DS.curVer]; rw [hF.sval, hF.sver]; exact ⟨rfl, rfl⟩
  | der m =>
    have := hF.der m h
    simp only [DS.cur, DS.curVer]; rw [this.1, this.2.1]; exact ⟨rfl, rfl⟩

theorem Frame.refl (st : DS V X R) : Frame st st := ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem Frame.trans {a b c : DS V X R} (h1 : Frame a b) (h2 : Frame b c) : Frame a c := by
  refine ⟨fun m hm => ?_, by rw [h2.sval, h1.sval], by rw [h2.sver, h1.sver]⟩
  have e1 := h1.der m hm
  have e2 := h2.der m (fresh_frame h1 _ hm)
  exact ⟨by rw [e2.1, e1.1], by rw [e2.2.1, e1.2.1], by rw [e2.2.2.1, e1.2.2.1], by rw [e2.2.2.2, e1.2.2.2]⟩

/-- The fields of derived `m` that the machine keeps. -/
structure Same (m : Nat) (st st' : DS V X R) : Prop where
  dval : st'.dval m = st.dval m
  dver : st'.dver m = st.dver m
  deps : st'.deps m = st.deps m
  ureads : st'.ureads m = st.ureads m
  asg : st'.asg m = st.asg m
  force : st'.force m = st.force m
  req : st'.req m = st.req m
  runs : st'.runs m = st.runs m

theorem Same.refl (m : Nat) (st : DS V X R) : Same m st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {m : Nat} {a b c : DS V X R} (h1 : Same m a b) (h2 : Same m b c) : Same m a c :=
  ⟨h2.dval.trans h1.dval, h2.dver.trans h1.dver, h2.deps.trans h1.deps, h2.ureads.trans h1.ureads,
   h2.asg.trans h1.asg, h2.force.trans h1.force, h2.req.trans h1.req, h2.runs.trans h1.runs⟩

/-! ### The invariant -/

/-- The invariant of the deriveds of the extended machine (sec-annex-d-lean-machine-ext):
  1. every version is at most WriteVersion;
  2. a version identifies a value: a recorded dependency that still has its recorded version has
     the recorded value;
  3. the dependencies of a derived that are deriveds have smaller numbers;
  4. a derived that is not assigned has the result of its program when its tracked reads are
     answered by the values recorded in its [[Deps]] and its untracked reads by the values its run
     read inside `untrack`; every tracked read of that replay is recorded, and every recorded
     signal is a tracked read of it (req derived.deps.sync, req derived.deps.untrack). -/
structure Inv (g : XGraph V X R) (st : DS V X R) : Prop where
  sverLe : ∀ i, st.sver i ≤ st.wv
  dverLe : ∀ j, st.dver j ≤ st.wv
  depLe : ∀ j, ∀ d ∈ st.deps j, d.ver ≤ st.wv
  verVal : ∀ j, ∀ d ∈ st.deps j, st.curVer d.sig = d.ver → st.cur d.sig = d.val
  below : ∀ j, ∀ d ∈ st.deps j, ∀ m, d.sig = .der m → m < j
  replay : ∀ j r, st.dval j = some r → st.asg j = false →
    (g.fn j).eval (oracleR (st.deps j)) (oracleR (st.ureads j)) = r ∧
    (∀ s ∈ (g.fn j).treads (oracleR (st.deps j)) (oracleR (st.ureads j)), (lookup (st.deps j) s).isSome) ∧
    (∀ d ∈ st.deps j, d.sig ∈ (g.fn j).treads (oracleR (st.deps j)) (oracleR (st.ureads j)))

theorem curVer_le {g : XGraph V X R} {st : DS V X R} (hi : Inv g st) (s : Sig) : st.curVer s ≤ st.wv := by
  cases s with
  | src i => exact hi.sverLe i
  | der j => exact hi.dverLe j

theorem init_inv (g : XGraph V X R) (vals : Nat → V) : Inv g (DS.init vals : DS V X R) := by
  refine ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, ?_, ?_, ?_, ?_⟩ <;>
    simp [DS.init]

/-- **Consistency.** An up-to-date derived that is not assigned has the result of its function
  when every tracked read is answered by the current value of the signal (or the error it holds)
  and every untracked read by the value that its last run read inside `untrack`
  (req reactivity.derived.pull, req derived.read.current, req derived.deps.untrack). -/
theorem consistency (g : XGraph V X R) {st : DS V X R} (hi : Inv g st) {j : Nat} (hf : fresh st (.der j))
    (ha : st.asg j = false) :
    st.dval j = some ((g.fn j).eval st.cur (oracleR (st.ureads j))) ∧
    (∀ s ∈ (g.fn j).treads st.cur (oracleR (st.ureads j)), ∃ d ∈ st.deps j, d.sig = s) := by
  rw [fresh_der] at hf
  obtain ⟨hsome, _, hdeps⟩ := hf
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hev, hrec, _⟩ := hi.replay j r hr ha
  have hag : ∀ s ∈ (g.fn j).treads (oracleR (st.deps j)) (oracleR (st.ureads j)),
      oracleR (st.deps j) s = st.cur s := by
    intro s hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hrec s hs)
    obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hv
    have := hi.verVal j d hd (hdeps d hd).1
    simp only [oracleR, hv, Option.getD_some]
    rw [← hdv, ← this, hds]
  have hc := XProg.eval_congr _ _ _ (g.fn j) hag
  refine ⟨by rw [hr, ← hc.1, hev], ?_⟩
  intro s hs
  rw [← hc.2.1] at hs
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hrec s hs)
  obtain ⟨d, hd, hds, _⟩ := lookup_mem hv
  exact ⟨d, hd, hds⟩

theorem fresh_frame_lt {st st' : DS V X R} (k : Nat)
    (hS : ∀ m, m < k → st'.dval m = st.dval m ∧ st'.dver m = st.dver m ∧ st'.deps m = st.deps m ∧
      st'.force m = st.force m)
    (hv : st'.sver = st.sver) : ∀ (j : Nat), j < k → fresh st (.der j) → fresh st' (.der j)
  | j, hjk, h => by
    rw [fresh_der] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have hj := hS j hjk
    refine ⟨by rw [hj.1]; exact h1, by rw [hj.2.2.2]; exact h2, ?_⟩
    intro d hd
    rw [hj.2.2.1] at hd
    obtain ⟨hver, hm⟩ := h3 d hd
    refine ⟨?_, ?_⟩
    · cases hs : d.sig with
      | src i => rw [hs] at hver; simp only [DS.curVer] at hver ⊢; rw [hv]; exact hver
      | der m =>
        obtain ⟨hlt, _⟩ := hm m hs
        have := hS m (by omega)
        rw [hs] at hver; simp only [DS.curVer] at hver ⊢; rw [this.2.1]; exact hver
    · intro m hs
      obtain ⟨hlt, hfm⟩ := hm m hs
      exact ⟨hlt, fresh_frame_lt k hS hv m (by omega) hfm⟩
termination_by j => j

/-! ### Steps that keep the invariant -/

/-- Versions identify values across steps: a signal that keeps its version keeps its value, and a
  signal that changes version gets a version that no earlier state had (sec-newversion). -/
structure VerStep (a b : DS V X R) : Prop where
  srcLe : ∀ s, a.curVer s ≤ a.wv
  wv : a.wv ≤ b.wv
  valKeep : ∀ s, b.curVer s = a.curVer s → b.cur s = a.cur s
  verFresh : ∀ s, b.curVer s ≠ a.curVer s → a.wv < b.curVer s

theorem VerStep.refl {a : DS V X R} (h : ∀ s, a.curVer s ≤ a.wv) : VerStep a a :=
  ⟨h, Nat.le_refl _, fun _ _ => rfl, fun _ h => absurd rfl h⟩

theorem VerStep.trans {a b c : DS V X R} (h1 : VerStep a b) (h2 : VerStep b c) : VerStep a c := by
  refine ⟨h1.srcLe, Nat.le_trans h1.wv h2.wv, fun s hs => ?_, fun s hs => ?_⟩
  · by_cases hb : b.curVer s = a.curVer s
    · rw [h2.valKeep s (hs.trans hb.symm), h1.valKeep s hb]
    · exfalso
      have h3 := h1.verFresh s hb
      have h4 := h1.srcLe s
      by_cases hc : c.curVer s = b.curVer s
      · omega
      · have := h2.verFresh s hc; have := h1.wv; omega
  · by_cases hb : b.curVer s = a.curVer s
    · have : c.curVer s ≠ b.curVer s := fun h => hs (h.trans hb)
      have := h2.verFresh s this; have := h1.wv; omega
    · have h3 := h1.verFresh s hb
      by_cases hc : c.curVer s = b.curVer s
      · omega
      · have := h2.verFresh s hc; have := h1.wv; omega

/-- A record (signal, version, value) made in a state is still valid after a step: if the signal
  still has the version, it still has the value (sec-newversion). -/
theorem VerStep.record {a b : DS V X R} (h : VerStep a b) {s : Sig} {ver : Nat} {val : Except X V}
    (hle : ver ≤ a.wv) (hv : a.curVer s = ver → a.cur s = val) : b.curVer s = ver → b.cur s = val := by
  intro hb
  by_cases he : b.curVer s = a.curVer s
  · rw [h.valKeep s he]; exact hv (he.symm.trans hb)
  · have := h.verFresh s he; omega

/-- What an operation on the deriveds below `k` guarantees: the invariant, the frame, WriteVersion
  does not decrease, the deriveds from `k` on are unchanged, connection is unchanged, and aborts
  and listener writes are only appended, every abort with the stale reaction error
  (req reactivity.abort.reason). -/
structure Mono (g : XGraph V X R) (k : Nat) (st st' : DS V X R) : Prop where
  inv : Inv g st'
  frame : Frame st st'
  wv : st.wv ≤ st'.wv
  above : ∀ m, k ≤ m → Same m st st'
  conn : st'.conn = st.conn
  aborts : ∃ t, st'.aborts = st.aborts ++ t ∧ ∀ a ∈ t, a.reason = g.stale
  lw : ∃ t, st'.lw = st.lw ++ t
  /-- UpdateDerived never sets the assigned-value mark. -/
  asgF : ∀ m, st'.asg m = true → st.asg m = true
  /-- Versions identify values across the step. -/
  vs : VerStep st st'

theorem Mono.refl {g : XGraph V X R} (k : Nat) {st : DS V X R} (hi : Inv g st) : Mono g k st st :=
  ⟨hi, Frame.refl st, Nat.le_refl _, fun m _ => Same.refl m st, rfl, ⟨[], by simp, by simp⟩, ⟨[], by simp⟩,
   fun _ h => h, VerStep.refl (curVer_le hi)⟩

theorem Mono.trans {g : XGraph V X R} {k : Nat} {a b c : DS V X R} (h1 : Mono g k a b) (h2 : Mono g k b c) :
    Mono g k a c := by
  refine ⟨h2.inv, h1.frame.trans h2.frame, Nat.le_trans h1.wv h2.wv,
    fun m hm => (h1.above m hm).trans (h2.above m hm), h2.conn.trans h1.conn, ?_, ?_, ?_, h1.vs.trans h2.vs⟩
  · obtain ⟨t1, e1, r1⟩ := h1.aborts
    obtain ⟨t2, e2, r2⟩ := h2.aborts
    refine ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact r1 x hx
    · exact r2 x hx
  · obtain ⟨t1, e1⟩ := h1.lw
    obtain ⟨t2, e2⟩ := h2.lw
    exact ⟨t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩
  · exact fun m h => h1.asgF m (h2.asgF m h)

theorem Mono.weaken {g : XGraph V X R} {k k' : Nat} {a b : DS V X R} (h : Mono g k a b) (hk : k ≤ k') :
    Mono g k' a b :=
  ⟨h.inv, h.frame, h.wv, fun m hm => h.above m (Nat.le_trans hk hm), h.conn, h.aborts, h.lw, h.asgF, h.vs⟩

/-- What UpdateDerived of derived `j` guarantees: a step below `j + 1` after which `j` is up to
  date (sec-updatederived). -/
structure UpdOK (g : XGraph V X R) (j : Nat) (st st' : DS V X R) : Prop where
  mono : Mono g (j + 1) st st'
  fresh : fresh st' (.der j)

/-- The records of a run in progress: each recorded signal is up to date, with the recorded
  value and version. -/
def RecOK (st : DS V X R) (l : List (Dep (Except X V))) : Prop :=
  ∀ d ∈ l, fresh st d.sig ∧ st.cur d.sig = d.val ∧ st.curVer d.sig = d.ver

theorem RecOK.frame {st st' : DS V X R} {l : List (Dep (Except X V))} (h : RecOK st l)
    (hF : Frame st st') : RecOK st' l := by
  intro d hd
  obtain ⟨h1, h2, h3⟩ := h d hd
  have hc := frame_cur hF h1
  exact ⟨fresh_frame hF _ h1, by rw [hc.1, h2], by rw [hc.2, h3]⟩

theorem RecOK.lookup_val {st : DS V X R} {l : List (Dep (Except X V))} (h : RecOK st l) {s : Sig}
    {v : Except X V} (hv : lookup l s = some v) : v = st.cur s := by
  obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hv
  rw [← hdv, ← hds]; exact ((h d hd).2.1).symm

/-- Below-`k` bound of the deriveds of a list of records. -/
def BelowL (k : Nat) (l : List (Dep (Except X V))) : Prop := ∀ d ∈ l, ∀ m, d.sig = .der m → m < k

section steps
variable (g : XGraph V X R)

/-- The hypothesis of the recursion: UpdateDerived of each derived below `k`. -/
def RecOKFor (k : Nat) (rec : XRec V X R k) : Prop :=
  ∀ j (h : j < k) st, Inv g st → UpdOK g j st (rec j h st)

theorem getIn_ok {k : Nat} {rec : XRec V X R k} (hrec : RecOKFor g k rec) {st : DS V X R}
    (hi : Inv g st) {s : Sig} (hs : ∀ m, s = .der m → m < k) :
    Mono g k st (getIn k rec s st).1 ∧ fresh (getIn k rec s st).1 s ∧
      (getIn k rec s st).2 = (getIn k rec s st).1.cur s := by
  cases s with
  | src i => exact ⟨Mono.refl k hi, by rw [fresh]; trivial, rfl⟩
  | der j =>
    have hj := hs j rfl
    simp only [getIn, hj, ↓reduceDIte]
    have h := hrec j hj st hi
    exact ⟨h.mono.weaken (by omega), h.fresh, trivial⟩

theorem recOK_record {st : DS V X R} {acc : List (Dep (Except X V))} (h : RecOK st acc) {s : Sig}
    (hf : fresh st s) : RecOK st (recordX acc s (st.curVer s) (st.cur s)) := by
  intro d hd
  rcases mem_recordX hd with hd | hd
  · exact h d hd
  · subst hd; exact ⟨hf, rfl, rfl⟩

theorem lookup_record_val {st : DS V X R} {acc : List (Dep (Except X V))} (h : RecOK st acc) (s : Sig) :
    lookup (recordX acc s (st.curVer s) (st.cur s)) s = some (st.cur s) := by
  cases hl : lookup acc s with
  | none => exact lookup_recordX_self acc s _ _ hl
  | some v =>
    have hv := h.lookup_val hl
    unfold recordX
    simp only [hl, Option.isSome_some, ↓reduceIte]
    rw [hv]

/-- The result of a run of the program of derived `k` (sec-updatereaction). -/
structure RunOK (k : Nat) (p : XProg V X) (st : DS V X R) (acc uacc : List (Dep (Except X V)))
    (rq : Bool) (r : RunRes V X R) : Prop where
  mono : Mono g k st r.st
  recA : RecOK r.st r.acc
  recU : RecOK r.st r.uacc
  accExt : ∃ t, r.acc = acc ++ t ∧ ∀ d ∈ t, d.sig ∈ p.treads (oracleR r.acc) (oracleR r.uacc)
  uaccExt : ∃ t, r.uacc = uacc ++ t
  eval : p.eval (oracleR r.acc) (oracleR r.uacc) = r.res
  reads : ∀ s ∈ p.treads (oracleR r.acc) (oracleR r.uacc), (lookup r.acc s).isSome
  belowA : BelowL k r.acc
  belowU : BelowL k r.uacc
  rq : r.rq = (rq || p.requests (oracleR r.acc) (oracleR r.uacc))

theorem runX_ok {k : Nat} {rec : XRec V X R k} (hrec : RecOKFor g k rec) :
    ∀ (p : XProg V X) (acc uacc : List (Dep (Except X V))) (rq : Bool) (st : DS V X R),
    Inv g st → RecOK st acc → RecOK st uacc → BelowL k acc → BelowL k uacc → p.Below k →
    RunOK g k p st acc uacc rq (runX k rec p acc uacc rq st)
  | .ret v, acc, uacc, rq, st, hi, ha, hu, hba, hbu, _ =>
    (show RunOK g k (.ret v) st acc uacc rq ⟨st, .ok v, acc, uacc, rq⟩ from
    ⟨Mono.refl k hi, ha, hu, ⟨[], by simp, by simp⟩, ⟨[], by simp⟩, rfl, by simp [XProg.treads], hba, hbu,
     by simp [XProg.requests]⟩)
  | .throw x, acc, uacc, rq, st, hi, ha, hu, hba, hbu, _ =>
    (show RunOK g k (.throw x) st acc uacc rq ⟨st, .error x, acc, uacc, rq⟩ from
    ⟨Mono.refl k hi, ha, hu, ⟨[], by simp, by simp⟩, ⟨[], by simp⟩, rfl, by simp [XProg.treads], hba, hbu,
     by simp [XProg.requests]⟩)
  | .read s k', acc, uacc, rq, st, hi, ha, hu, hba, hbu, hb => by
    have hs : ∀ m, s = .der m → m < k := hb.1
    obtain ⟨hm1, hf1, hx⟩ := getIn_ok g hrec hi hs
    generalize hr1 : getIn k rec s st = r1 at hm1 hf1 hx
    obtain ⟨st1, x⟩ := r1
    simp only at hm1 hf1 hx
    subst hx
    have ha1 : RecOK st1 acc := ha.frame hm1.frame
    have hu1 : RecOK st1 uacc := hu.frame hm1.frame
    have hrecA := recOK_record ha1 hf1 (s := s)
    have hba1 : BelowL k (recordX acc s (st1.curVer s) (st1.cur s)) := by
      intro d hd m hm
      rcases mem_recordX hd with hd | hd
      · exact hba d hd m hm
      · subst hd; exact hs m hm
    have ih := runX_ok hrec (k' (st1.cur s)) _ uacc rq st1 hm1.inv hrecA hu1 hba1 hbu (hb.2 _)
    have hrun : runX k rec (.read s k') acc uacc rq st =
        runX k rec (k' (st1.cur s)) (recordX acc s (st1.curVer s) (st1.cur s)) uacc rq st1 := by
      simp only [runX, hr1]
    rw [hrun]
    generalize hR : runX k rec (k' (st1.cur s)) (recordX acc s (st1.curVer s) (st1.cur s)) uacc rq st1 = r at ih
    obtain ⟨t, ht, htr⟩ := ih.accExt
    have hos : oracleR r.acc s = st1.cur s := by
      have h1 := lookup_record_val ha1 s
      simp only [oracleR]
      rw [ht, lookup_prefix (by rw [h1]; rfl), h1]; rfl
    have ev : (XProg.read s k').eval (oracleR r.acc) (oracleR r.uacc) =
        (k' (st1.cur s)).eval (oracleR r.acc) (oracleR r.uacc) := by
      simp only [XProg.eval, hos]
    have tr : (XProg.read s k').treads (oracleR r.acc) (oracleR r.uacc) =
        s :: (k' (st1.cur s)).treads (oracleR r.acc) (oracleR r.uacc) := by
      simp only [XProg.treads, hos]
    obtain ⟨t0, ht0⟩ := recordX_prefix acc s (st1.curVer s) (st1.cur s)
    refine ⟨hm1.trans ih.mono, ih.recA, ih.recU, ⟨t0 ++ t, by rw [ht, ht0, List.append_assoc], ?_⟩, ih.uaccExt,
      by rw [ev]; exact ih.eval, ?_, ih.belowA, ih.belowU, ?_⟩
    · intro d hd
      rw [tr]
      rcases List.mem_append.mp hd with hd | hd
      · have : d ∈ recordX acc s (st1.curVer s) (st1.cur s) := by rw [ht0]; exact List.mem_append_right _ hd
        rcases mem_recordX this with h | h
        · exfalso
          -- an entry of `t0` is not in `acc`: `recordX` appends at most the new entry
          unfold recordX at ht0
          split at ht0
          · have : t0 = [] := by simpa using ht0
            subst this; simp at hd
          · have : t0 = [⟨s, st1.curVer s, st1.cur s⟩] := (List.append_cancel_left ht0).symm
            subst this; simp at hd; subst hd
            rename_i hn
            simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
            have := lookup_isSome_of_mem h
            simp [hn] at this
        · subst h; simp
      · exact List.mem_cons_of_mem _ (htr d hd)
    · intro s' hs'
      rw [tr] at hs'
      rcases List.mem_cons.mp hs' with h | h
      · subst h; rw [ht, lookup_prefix (by rw [lookup_record_val ha1 s']; rfl)]
        rw [lookup_record_val ha1 s']; rfl
      · exact ih.reads s' h
    · rw [ih.rq]; simp only [XProg.requests, hos]
  | .readU s k', acc, uacc, rq, st, hi, ha, hu, hba, hbu, hb => by
    have hs : ∀ m, s = .der m → m < k := hb.1
    obtain ⟨hm1, hf1, hx⟩ := getIn_ok g hrec hi hs
    generalize hr1 : getIn k rec s st = r1 at hm1 hf1 hx
    obtain ⟨st1, x⟩ := r1
    simp only at hm1 hf1 hx
    subst hx
    have ha1 : RecOK st1 acc := ha.frame hm1.frame
    have hu1 : RecOK st1 uacc := hu.frame hm1.frame
    have hrecU := recOK_record hu1 hf1 (s := s)
    have hbu1 : BelowL k (recordX uacc s (st1.curVer s) (st1.cur s)) := by
      intro d hd m hm
      rcases mem_recordX hd with hd | hd
      · exact hbu d hd m hm
      · subst hd; exact hs m hm
    have ih := runX_ok hrec (k' (st1.cur s)) acc _ rq st1 hm1.inv ha1 hrecU hba hbu1 (hb.2 _)
    have hrun : runX k rec (.readU s k') acc uacc rq st =
        runX k rec (k' (st1.cur s)) acc (recordX uacc s (st1.curVer s) (st1.cur s)) rq st1 := by
      simp only [runX, hr1]
    rw [hrun]
    generalize hR : runX k rec (k' (st1.cur s)) acc (recordX uacc s (st1.curVer s) (st1.cur s)) rq st1 = r at ih
    obtain ⟨t, ht⟩ := ih.uaccExt
    have hus : oracleR r.uacc s = st1.cur s := by
      have h1 := lookup_record_val hu1 s
      simp only [oracleR]
      rw [ht, lookup_prefix (by rw [h1]; rfl), h1]; rfl
    have ev : (XProg.readU s k').eval (oracleR r.acc) (oracleR r.uacc) =
        (k' (st1.cur s)).eval (oracleR r.acc) (oracleR r.uacc) := by
      simp only [XProg.eval, hus]
    have tr : (XProg.readU s k').treads (oracleR r.acc) (oracleR r.uacc) =
        (k' (st1.cur s)).treads (oracleR r.acc) (oracleR r.uacc) := by
      simp only [XProg.treads, hus]
    obtain ⟨t0, ht0⟩ := recordX_prefix uacc s (st1.curVer s) (st1.cur s)
    refine ⟨hm1.trans ih.mono, ih.recA, ih.recU, ?_, ⟨t0 ++ t, by rw [ht, ht0, List.append_assoc]⟩,
      by rw [ev]; exact ih.eval, by rw [tr]; exact ih.reads, ih.belowA, ih.belowU, ?_⟩
    · obtain ⟨ta, hta, htr⟩ := ih.accExt
      exact ⟨ta, hta, by rw [tr]; exact htr⟩
    · rw [ih.rq]; simp only [XProg.requests, hus]
  | .signal next, acc, uacc, rq, st, hi, ha, hu, hba, hbu, hb => by
    have ih := runX_ok hrec next acc uacc true st hi ha hu hba hbu hb
    have hrun : runX k rec (.signal next) acc uacc rq st = runX k rec next acc uacc true st := by
      simp only [runX]
    rw [hrun]
    refine ⟨ih.mono, ih.recA, ih.recU, ?_, ih.uaccExt, ?_, ?_, ih.belowA, ih.belowU, ?_⟩
    · obtain ⟨t, ht, htr⟩ := ih.accExt
      exact ⟨t, ht, by simpa [XProg.treads] using htr⟩
    · simpa [XProg.eval] using ih.eval
    · simpa [XProg.treads] using ih.reads
    · rw [ih.rq]; simp [XProg.requests]


theorem checkDepsX_ok {k : Nat} {rec : XRec V X R k} (hrec : RecOKFor g k rec) :
    ∀ (l : List (Dep (Except X V))) (st : DS V X R), Inv g st → BelowL k l →
    Mono g k st (checkDepsX k rec l st).2 ∧
    ((checkDepsX k rec l st).1 = false →
      ∀ d ∈ l, fresh (checkDepsX k rec l st).2 d.sig ∧ (checkDepsX k rec l st).2.curVer d.sig = d.ver) ∧
    ((∀ d ∈ l, fresh st d.sig ∧ st.curVer d.sig = d.ver) → (checkDepsX k rec l st).1 = false)
  | [], st, hi, _ => ⟨Mono.refl k hi, fun _ d h => absurd h (List.not_mem_nil), fun _ => rfl⟩
  | d :: rest, st, hi, hb => by
    have hbr : BelowL k rest := fun d' hd' => hb d' (List.mem_cons_of_mem _ hd')
    cases hs : d.sig with
    | src i =>
      by_cases hv : st.sver i = d.ver
      · have e : checkDepsX k rec (d :: rest) st = checkDepsX k rec rest st := by
          simp [checkDepsX, hs, hv]
        rw [e]
        obtain ⟨ih1, ih2, ih3⟩ := checkDepsX_ok hrec rest st hi hbr
        refine ⟨ih1, fun hf d' hd' => ?_, fun hall => ih3 (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd'))⟩
        rcases List.mem_cons.mp hd' with h | h
        · subst h; rw [hs]
          refine ⟨by rw [fresh]; trivial, ?_⟩
          simp only [DS.curVer]; rw [ih1.frame.sver]; exact hv
        · exact ih2 hf d' h
      · have e : checkDepsX k rec (d :: rest) st = (true, st) := by simp [checkDepsX, hs, hv]
        rw [e]
        refine ⟨Mono.refl k hi, fun h => (by cases h), fun hall => ?_⟩
        have := (hall d (List.mem_cons_self ..)).2
        rw [hs] at this; exact absurd this hv
    | der j =>
      have hj : j < k := hb d (List.mem_cons_self ..) j hs
      have hu := hrec j hj st hi
      by_cases hv : (rec j hj st).dver j = d.ver
      · have e : checkDepsX k rec (d :: rest) st = checkDepsX k rec rest (rec j hj st) := by
          simp [checkDepsX, hs, hj, hv]
        rw [e]
        obtain ⟨ih1, ih2, ih3⟩ := checkDepsX_ok hrec rest (rec j hj st) hu.mono.inv hbr
        have hm : Mono g k st (rec j hj st) := hu.mono.weaken (by omega)
        refine ⟨hm.trans ih1, fun hf d' hd' => ?_, fun hall => ih3 (fun d' hd' => ?_)⟩
        · rcases List.mem_cons.mp hd' with h | h
          · subst h; rw [hs]
            have hfr := fresh_frame ih1.frame _ hu.fresh
            refine ⟨hfr, ?_⟩
            rw [(frame_cur ih1.frame hu.fresh).2]; simpa [DS.curVer] using hv
          · exact ih2 hf d' h
        · obtain ⟨h1, h2⟩ := hall d' (List.mem_cons_of_mem _ hd')
          exact ⟨fresh_frame hu.mono.frame _ h1, by rw [(frame_cur hu.mono.frame h1).2, h2]⟩
      · have e : checkDepsX k rec (d :: rest) st = (true, rec j hj st) := by
          simp [checkDepsX, hs, hj, hv]
        rw [e]
        refine ⟨hu.mono.weaken (by omega), fun h => (by cases h), fun hall => ?_⟩
        obtain ⟨h1, h2⟩ := hall d (List.mem_cons_self ..)
        rw [hs] at h1 h2
        have := (frame_cur hu.mono.frame h1).2
        simp only [DS.curVer] at this h2
        exact absurd (this.trans h2) hv

theorem isDirtyX_ok {k : Nat} {rec : XRec V X R k} (hrec : RecOKFor g k rec) (st : DS V X R)
    (hi : Inv g st) :
    Mono g k st (isDirtyX k rec st).2 ∧
    ((isDirtyX k rec st).1 = false → fresh (isDirtyX k rec st).2 (.der k)) ∧
    (fresh st (.der k) → (isDirtyX k rec st).1 = false) := by
  unfold isDirtyX
  by_cases hc : ((st.dval k).isNone || st.force k) = true
  · simp only [hc, ↓reduceIte]
    refine ⟨Mono.refl k hi, fun h => (by cases h), fun hf => ?_⟩
    rw [fresh_der] at hf
    obtain ⟨h1, h2, _⟩ := hf
    simp [h2, Option.isSome_iff_ne_none.mp h1] at hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hb : BelowL k (st.deps k) := fun d hd m hm => hi.below k d hd m hm
    obtain ⟨h1, h2, h3⟩ := checkDepsX_ok g hrec (st.deps k) st hi hb
    refine ⟨h1, fun hf => ?_, fun hf => h3 ?_⟩
    · have hS := h1.above k (Nat.le_refl _)
      rw [fresh_der]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      refine ⟨?_, by rw [hS.force]; exact hc.2, fun d hd => ?_⟩
      · rw [hS.dval]; cases h : st.dval k <;> simp_all
      · rw [hS.deps] at hd
        obtain ⟨hfd, hvd⟩ := h2 hf d hd
        refine ⟨hvd, fun m hm => ⟨hi.below k d hd m hm, ?_⟩⟩
        rw [hm] at hfd; exact hfd
    · rw [fresh_der] at hf
      obtain ⟨_, _, h3'⟩ := hf
      intro d hd
      obtain ⟨hv, hm⟩ := h3' d hd
      refine ⟨?_, hv⟩
      cases hs : d.sig with
      | src _ => rw [fresh]; trivial
      | der m => obtain ⟨_, hfm⟩ := hm m hs; exact hfm

/-- A step that changes only the fields of abort signals keeps the invariant and the frame. -/
theorem inv_congr {st st' : DS V X R} (hi : Inv g st) (h1 : st'.sval = st.sval) (h2 : st'.sver = st.sver)
    (h3 : st'.wv = st.wv) (h4 : st'.dval = st.dval) (h5 : st'.dver = st.dver) (h6 : st'.deps = st.deps)
    (h7 : st'.ureads = st.ureads) (h8 : st'.asg = st.asg) : Inv g st' := by
  have hc : st'.cur = st.cur := by funext s; cases s <;> simp [DS.cur, h1, h4]
  have hv : st'.curVer = st.curVer := by funext s; cases s <;> simp [DS.curVer, h2, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, h3]; exact hi.sverLe
  · rw [h5, h3]; exact hi.dverLe
  · rw [h6, h3]; exact hi.depLe
  · rw [h6, hc, hv]; exact hi.verVal
  · rw [h6]; exact hi.below
  · rw [h4, h6, h7, h8]; exact hi.replay

theorem abortD_fields (k : Nat) (w : Why) (st : DS V X R) :
    let st' := abortD g k w st
    st'.sval = st.sval ∧ st'.sver = st.sver ∧ st'.wv = st.wv ∧ st'.dval = st.dval ∧
    st'.dver = st.dver ∧ st'.deps = st.deps ∧ st'.ureads = st.ureads ∧ st'.asg = st.asg ∧
    st'.force = st.force ∧ st'.conn = st.conn ∧ st'.runs = st.runs ∧
    (∀ m, m ≠ k → st'.req m = st.req m) ∧
    (∃ t, st'.aborts = st.aborts ++ t ∧ ∀ a ∈ t, a.reason = g.stale) ∧ (∃ t, st'.lw = st.lw ++ t) := by
  unfold abortD
  split
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun m hm => fset_ne _ _ hm, ?_, ⟨_, rfl⟩⟩
    exact ⟨_, rfl, by simp⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ⟨[], by simp, by simp⟩,
      ⟨[], by simp⟩⟩

theorem sameR_some [DecidableEq V] {o : Option (Except X V)} {r : Except X V} (h : sameR o r = true) :
    o = some r := by
  match o, r, h with
  | some (.ok w), .ok v, h => simp [sameR] at h; subst h; rfl

theorem commitX_fields (k : Nat) (r : RunRes V X R) :
    let st' := commitX k r
    st'.sval = r.st.sval ∧ st'.sver = r.st.sver ∧ st'.conn = r.st.conn ∧ st'.aborts = r.st.aborts ∧
    st'.lw = r.st.lw ∧
    (∀ m, m ≠ k → Same m r.st st') ∧
    st'.dval k = some r.res ∧ st'.deps k = r.acc ∧ st'.ureads k = r.uacc ∧ st'.asg k = false ∧
    st'.force k = false ∧ st'.req k = r.rq ∧ st'.runs k = r.st.runs k + 1 ∧
    ((st'.dver k = r.st.dver k ∧ st'.wv = r.st.wv ∧ r.st.dval k = some r.res) ∨
      (st'.dver k = r.st.wv + 1 ∧ st'.wv = r.st.wv + 1)) := by
  dsimp only [commitX]
  split
  · rename_i hs
    have hs' : r.st.dval k = some r.res := by simpa using sameR_some hs
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun m hm => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simpa using hs', ?_, ?_,
      ?_, ?_, ?_, ?_, .inl ⟨rfl, rfl, by simpa using hs'⟩⟩ <;> first | rfl | simp [fset, *]
  · refine ⟨rfl, rfl, rfl, rfl, rfl, fun m hm => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, .inr ⟨by simp [fset], rfl⟩⟩ <;> first | rfl | simp [fset, *]


theorem executeX_ok {k : Nat} {rec : XRec V X R k} (hrec : RecOKFor g k rec) (hk : (g.fn k).Below k)
    {st0 st1 : DS V X R} (hm : Mono g k st0 st1) (hnf : ¬ fresh st0 (.der k)) :
    UpdOK g k st0 (executeX g k rec st1) ∧ (executeX g k rec st1).runs k = st0.runs k + 1 ∧
      (executeX g k rec st1).asg k = false := by
  unfold executeX
  have hA := abortD_fields g k .rerun st1
  generalize hst2 : abortD g k .rerun st1 = st2 at hA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hA
  have hi2 : Inv g st2 := inv_congr g hm.inv a1 a2 a3 a4 a5 a6 a7 a8
  have hF12 : Frame st1 st2 := ⟨fun m _ => ⟨by rw [a4], by rw [a5], by rw [a6], by rw [a9]⟩, a1, a2⟩
  have hR := runX_ok g hrec (g.fn k) [] [] false st2 hi2 (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) hk
  generalize hr : runX k rec (g.fn k) [] [] false st2 = r at hR
  have hC := commitX_fields k r
  generalize hst4 : commitX k r = st4 at hC
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := hC
  have hS3 : Same k st2 r.st := hR.mono.above k (Nat.le_refl _)
  have hS0 : Same k st0 st1 := hm.above k (Nat.le_refl _)
  have hir := hR.mono.inv
  -- the signals other than `k` are unchanged by the commit
  have hne : ∀ s, s ≠ .der k → st4.cur s = r.st.cur s ∧ st4.curVer s = r.st.curVer s := by
    intro s hs
    cases s with
    | src i => simp only [DS.cur, DS.curVer]; rw [c1, c2]; exact ⟨rfl, rfl⟩
    | der m =>
      have hmk : m ≠ k := fun h => hs (by rw [h])
      have := c6 m hmk
      simp only [DS.cur, DS.curVer]; rw [this.dval, this.dver]; exact ⟨rfl, rfl⟩
  have hwv : r.st.wv ≤ st4.wv := by rcases c14 with h | h <;> omega
  have hacc_ne : ∀ d ∈ r.acc, d.sig ≠ .der k := by
    intro d hd h; have := hR.belowA d hd k h; omega
  have hinv : Inv g st4 := by
    refine ⟨fun i => ?_, fun j => ?_, fun j d hd => ?_, fun j d hd hv => ?_, fun j d hd m hm' => ?_,
      fun j r' hr' ha' => ?_⟩
    · rw [c2]; exact Nat.le_trans (hir.sverLe i) hwv
    · by_cases hj : j = k
      · subst hj; rcases c14 with h | h
        · rw [h.1]; exact Nat.le_trans (hir.dverLe _) hwv
        · omega
      · rw [(c6 j hj).dver]; exact Nat.le_trans (hir.dverLe j) hwv
    · by_cases hj : j = k
      · subst hj; rw [c8] at hd
        obtain ⟨_, _, h3⟩ := hR.recA d hd
        rw [← h3]; exact Nat.le_trans (curVer_le hir _) hwv
      · rw [(c6 j hj).deps] at hd; exact Nat.le_trans (hir.depLe j d hd) hwv
    · by_cases hj : j = k
      · subst hj; rw [c8] at hd
        rw [(hne _ (hacc_ne d hd)).1]; exact (hR.recA d hd).2.1
      · rw [(c6 j hj).deps] at hd
        by_cases hs : d.sig = .der k
        · rcases c14 with h | h
          · have e1 : st4.cur d.sig = r.st.cur d.sig := by
              rw [hs]; simp only [DS.cur]; rw [h.2.2, c7]
            have e2 : st4.curVer d.sig = r.st.curVer d.sig := by rw [hs]; simp only [DS.curVer]; rw [h.1]
            rw [e1]; rw [e2] at hv; exact hir.verVal j d hd hv
          · exfalso
            have := hir.depLe j d hd
            rw [hs] at hv; simp only [DS.curVer] at hv; omega
        · rw [(hne _ hs).1]; rw [(hne _ hs).2] at hv; exact hir.verVal j d hd hv
    · by_cases hj : j = k
      · subst hj; rw [c8] at hd; exact hR.belowA d hd m hm'
      · rw [(c6 j hj).deps] at hd; exact hir.below j d hd m hm'
    · by_cases hj : j = k
      · subst hj
        rw [c7] at hr'; cases hr'
        rw [c8, c9]
        refine ⟨hR.eval, hR.reads, fun d hd => ?_⟩
        obtain ⟨t, ht, htr⟩ := hR.accExt
        rw [ht] at hd; exact htr d (by simpa using hd)
      · have hS := c6 j hj
        rw [hS.dval] at hr'; rw [hS.asg] at ha'
        rw [hS.deps, hS.ureads]
        exact hir.replay j r' hr' ha'
  have hfresh : fresh st4 (.der k) := by
    rw [fresh_der]
    refine ⟨by rw [c7]; rfl, c11, fun d hd => ?_⟩
    rw [c8] at hd
    obtain ⟨hf, _, hv⟩ := hR.recA d hd
    refine ⟨by rw [(hne _ (hacc_ne d hd)).2, hv], fun m hm' => ⟨hR.belowA d hd m hm', ?_⟩⟩
    rw [hm'] at hf
    refine fresh_frame_lt k (fun m' hm'' => ?_) c2 m (hR.belowA d hd m hm') hf
    have := c6 m' (by omega)
    exact ⟨this.dval, this.dver, this.deps, this.force⟩
  refine ⟨⟨⟨hinv, ⟨fun m hfm => ?_, by rw [c1, hR.mono.frame.sval, a1, hm.frame.sval],
      by rw [c2, hR.mono.frame.sver, a2, hm.frame.sver]⟩, ?_, fun m hm' => ?_, ?_, ?_, ?_, ?_, ?_⟩, hfresh⟩, ?_, c10⟩
  · have hmk : m ≠ k := fun h => hnf (h ▸ hfm)
    have e0 := hm.frame.der m hfm
    have hf1 := fresh_frame hm.frame _ hfm
    have hf2 := fresh_frame hF12 _ hf1
    have e3 := hR.mono.frame.der m hf2
    have e4 := c6 m hmk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e4.dval, e3.1, a4, e0.1]
    · rw [e4.dver, e3.2.1, a5, e0.2.1]
    · rw [e4.deps, e3.2.2.1, a6, e0.2.2.1]
    · rw [e4.force, e3.2.2.2, a9, e0.2.2.2]
  · exact Nat.le_trans hm.wv (by rw [← a3]; exact Nat.le_trans hR.mono.wv hwv)
  · have hmk : m ≠ k := by omega
    have s01 := hm.above m (by omega)
    have s12 : Same m st1 st2 := ⟨by rw [a4], by rw [a5], by rw [a6], by rw [a7], by rw [a8], by rw [a9],
      a12 m hmk, by rw [a11]⟩
    exact ((s01.trans s12).trans (hR.mono.above m (by omega))).trans (c6 m hmk)
  · rw [c3, hR.mono.conn, a10, hm.conn]
  · obtain ⟨t0, e0, r0⟩ := hm.aborts
    obtain ⟨t1, e1, r1⟩ := a13
    obtain ⟨t2, e2, r2⟩ := hR.mono.aborts
    refine ⟨t0 ++ t1 ++ t2, by rw [c4, e2, e1, e0]; simp, fun a ha => ?_⟩
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact r0 a ha
    · exact r1 a ha
    · exact r2 a ha
  · obtain ⟨t0, e0⟩ := hm.lw
    obtain ⟨t1, e1⟩ := a14
    obtain ⟨t2, e2⟩ := hR.mono.lw
    exact ⟨t0 ++ t1 ++ t2, by rw [c5, e2, e1, e0]; simp⟩
  · intro m hasg
    by_cases hmk : m = k
    · subst hmk; rw [c10] at hasg; cases hasg
    · rw [(c6 m hmk).asg] at hasg
      exact hm.asgF m (by rw [← a8]; exact hR.mono.asgF m hasg)
  · have hc12 : st2.cur = st1.cur := by funext s; cases s <;> simp [DS.cur, a1, a4]
    have hv12 : st2.curVer = st1.curVer := by funext s; cases s <;> simp [DS.curVer, a2, a5]
    have v12 : VerStep st1 st2 :=
      ⟨curVer_le hm.inv, by rw [a3]; exact Nat.le_refl _, fun s _ => by rw [hc12], fun s h => by rw [hv12] at h; exact absurd rfl h⟩
    have v34 : VerStep r.st st4 := by
      refine ⟨curVer_le hir, hwv, fun s hs => ?_, fun s hs => ?_⟩
      · by_cases hsk : s = .der k
        · subst hsk
          rcases c14 with h | h
          · simp only [DS.cur]; rw [c7, h.2.2]
          · exfalso; simp only [DS.curVer] at hs; rw [h.1] at hs
            have := hir.dverLe k; omega
        · exact (hne s hsk).1
      · by_cases hsk : s = .der k
        · subst hsk
          rcases c14 with h | h
          · exfalso; simp only [DS.curVer] at hs; rw [h.1] at hs; exact hs rfl
          · simp only [DS.curVer]; rw [h.1]; omega
        · exact absurd (hne s hsk).2 hs
    exact ((hm.vs.trans v12).trans hR.mono.vs).trans v34
  · rw [c13, hS3.runs, a11, hS0.runs]

theorem updStepX_ok {k : Nat} {rec : XRec V X R k} (hrec : RecOKFor g k rec) (hk : (g.fn k).Below k)
    (st : DS V X R) (hi : Inv g st) : UpdOK g k st (updStepX g k rec st) := by
  dsimp only [updStepX]
  obtain ⟨h1, h2, h3⟩ := isDirtyX_ok g hrec st hi
  split
  · rename_i hd
    exact (executeX_ok g hrec hk h1 (fun hf => by rw [h3 hf] at hd; cases hd)).1
  · rename_i hd
    exact ⟨h1.weaken (by omega), h2 (by simpa using hd)⟩

/-- **UpdateDerived** (sec-updatederived). In an acyclic graph, from a state of the invariant,
  UpdateDerived of `k` keeps the invariant, leaves `k` up to date, changes no up-to-date derived and
  no source, and changes no derived with a larger number. -/
theorem upd_ok (hg : g.Acyclic) (k : Nat) (st : DS V X R) (hi : Inv g st) : UpdOK g k st (upd g k st) := by
  rw [upd_eq]
  exact updStepX_ok g (fun j hj st' hi' => upd_ok hg j st' hi') (hg k) st hi
termination_by k

theorem checkDepsX_id {k : Nat} {rec : XRec V X R k} {st : DS V X R} :
    ∀ (l : List (Dep (Except X V))), (∀ d ∈ l, st.curVer d.sig = d.ver ∧
      ∀ m, d.sig = .der m → ∃ h : m < k, rec m h st = st) → checkDepsX k rec l st = (false, st)
  | [], _ => rfl
  | d :: rest, h => by
    obtain ⟨hv, hm⟩ := h d (List.mem_cons_self ..)
    have ih := checkDepsX_id rest (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))
    cases hs : d.sig with
    | src i => rw [hs] at hv; simp only [DS.curVer] at hv; simp [checkDepsX, hs, hv, ih]
    | der j =>
      obtain ⟨hj, hr⟩ := hm j hs
      rw [hs] at hv; simp only [DS.curVer] at hv
      simp [checkDepsX, hs, hj, hr, hv, ih]

/-- **Memoization** (req reactivity.derived.memo, req derived.memo). UpdateDerived of an up-to-date
  derived changes nothing: no function runs. -/
theorem upd_fresh (k : Nat) (st : DS V X R) (hf : fresh st (.der k)) : upd g k st = st := by
  rw [upd_eq]
  unfold updStepX isDirtyX
  have hf' := hf
  rw [fresh_der] at hf'
  obtain ⟨h1, h2, h3⟩ := hf'
  have hc : ((st.dval k).isNone || st.force k) = false := by
    simp [h2, h1]
  have e : checkDepsX k (fun j _ st' => upd g j st') (st.deps k) st = (false, st) := by
    apply checkDepsX_id
    intro d hd
    obtain ⟨hv, hm⟩ := h3 d hd
    refine ⟨hv, fun m hs => ?_⟩
    obtain ⟨hmk, hfm⟩ := hm m hs
    exact ⟨hmk, upd_fresh m st hfm⟩
  simp [hc, e]
termination_by k

/-- **Get** of a derived (sec-get) from outside any reaction returns the value or the error of the
  derived after UpdateDerived, which leaves it up to date. -/
theorem get_ok (hg : g.Acyclic) (j : Nat) (st : DS V X R) (hi : Inv g st) :
    UpdOK g j st (get g (.der j) st).1 ∧ (get g (.der j) st).2 = (get g (.der j) st).1.cur (.der j) :=
  ⟨upd_ok g hg j st hi, rfl⟩

/-- **Memoization of Get** (req reactivity.derived.memo): Get of an up-to-date derived returns its
  value or error and changes nothing; in particular no function runs and no run counter changes. -/
theorem get_memo (j : Nat) (st : DS V X R) (hf : fresh st (.der j)) :
    get g (.der j) st = (st, st.cur (.der j)) := by
  simp only [get, upd_fresh g j st hf]


/-! ### Writes -/

/-- Whether signal `s` depends on source `i` through the recorded dependencies, directly or through
  deriveds (with smaller numbers): only such a signal can be invalidated by a write of `i`
  (req reactivity.get.tracks). -/
def dependsOn (st : DS V X R) (i : Nat) : Sig → Prop
  | .src i' => i' = i
  | .der j => ∃ d ∈ st.deps j, d.sig = .src i ∨ ∃ m, d.sig = .der m ∧ ∃ _ : m < j, dependsOn st i (.der m)
termination_by s => sigRank s
decreasing_by simp [sigRank]; omega

theorem dependsOn_der (st : DS V X R) (i j : Nat) : dependsOn st i (.der j) ↔
    ∃ d ∈ st.deps j, d.sig = .src i ∨ ∃ m, d.sig = .der m ∧ ∃ _ : m < j, dependsOn st i (.der m) := by
  rw [dependsOn]

theorem setS_cases (i : Nat) (v : V) (st : DS V X R) :
    setS g i v st = st ∨ (g.srcEquals i v (st.sval i) = false ∧
      setS g i v st = { st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 }) := by
  unfold setS
  split
  · exact .inl rfl
  · rename_i h; exact .inr ⟨by simpa using h, rfl⟩

theorem setS_inv {st : DS V X R} (hi : Inv g st) (i : Nat) (v : V) : Inv g (setS g i v st) := by
  rcases setS_cases g i v st with h | ⟨_, h⟩
  · rw [h]; exact hi
  · rw [h]
    refine ⟨fun i' => ?_, fun j => Nat.le_trans (hi.dverLe j) (Nat.le_succ _),
      fun j d hd => Nat.le_trans (hi.depLe j d hd) (Nat.le_succ _), fun j d hd hv => ?_, hi.below, hi.replay⟩
    · simp only [fset]; split
      · exact Nat.le_refl _
      · exact Nat.le_trans (hi.sverLe i') (Nat.le_succ _)
    · by_cases hs : d.sig = .src i
      · exfalso
        rw [hs] at hv; simp only [DS.curVer, fset_same] at hv
        have := hi.depLe j d hd; omega
      · have e : ∀ s, s ≠ .src i →
            ({ st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 } : DS V X R).cur s = st.cur s ∧
            ({ st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 } : DS V X R).curVer s = st.curVer s := by
          intro s hs'
          cases s with
          | src i' =>
            have : i' ≠ i := fun h => hs' (by rw [h])
            simp [DS.cur, DS.curVer, fset, this]
          | der _ => exact ⟨rfl, rfl⟩
        rw [(e _ hs).1]; rw [(e _ hs).2] at hv; exact hi.verVal j d hd hv

theorem setS_fresh (i : Nat) (v : V) (st : DS V X R) : ∀ (s : Sig), fresh st s → ¬ dependsOn st i s →
    fresh (setS g i v st) s ∧ (setS g i v st).cur s = st.cur s ∧ (setS g i v st).curVer s = st.curVer s
  | .src i', _, hd => by
    have hne : i' ≠ i := fun h => hd (by rw [dependsOn]; exact h)
    rcases setS_cases g i v st with h | ⟨_, h⟩
    · rw [h]; exact ⟨by rw [fresh]; trivial, rfl, rfl⟩
    · rw [h]; simp [fresh, DS.cur, DS.curVer, fset, hne]
  | .der j, hf, hd => by
    rcases setS_cases g i v st with h | ⟨_, h⟩
    · rw [h]; exact ⟨hf, rfl, rfl⟩
    · have hf' := hf
      rw [fresh_der] at hf'
      obtain ⟨h1, h2, h3⟩ := hf'
      rw [dependsOn_der] at hd
      refine ⟨?_, by rw [h]; rfl, by rw [h]; rfl⟩
      rw [fresh_der]
      refine ⟨by rw [h]; exact h1, by rw [h]; exact h2, fun d hdm => ?_⟩
      have hdm' : d ∈ st.deps j := by rw [h] at hdm; exact hdm
      obtain ⟨hv, hm⟩ := h3 d hdm'
      refine ⟨?_, fun m hs => ?_⟩
      · cases hs : d.sig with
        | src i' =>
          have hne : i' ≠ i := fun he => hd ⟨d, hdm', .inl (by rw [hs, he])⟩
          rw [hs] at hv; rw [h]; simp [DS.curVer, fset, hne] at hv ⊢; exact hv
        | der m =>
          rw [hs] at hv; rw [h]; simpa [DS.curVer] using hv
      · obtain ⟨hmj, hfm⟩ := hm m hs
        have hnd : ¬ dependsOn st i (.der m) := fun hdm2 => hd ⟨d, hdm', .inr ⟨m, hs, hmj, hdm2⟩⟩
        exact ⟨hmj, (setS_fresh i v st (.der m) hfm hnd).1⟩
termination_by s => sigRank s
decreasing_by all_goals simp [sigRank]; omega

/-- **A write reaches only what depends on it** (req reactivity.get.tracks, req derived.deps.untrack,
  req derived.error). A Set of a source on which an up-to-date derived does not depend, through
  its recorded dependencies, leaves the derived up to date: the next Get returns the same value or
  the same error and runs no function. -/
theorem write_keeps (i : Nat) (v : V) (j : Nat) (st : DS V X R) (hf : fresh st (.der j))
    (hd : ¬ dependsOn st i (.der j)) :
    get g (.der j) (setS g i v st) = (setS g i v st, st.cur (.der j)) := by
  obtain ⟨h1, h2, _⟩ := setS_fresh g i v st (.der j) hf hd
  rw [get_memo g j _ h1, h2]

/-- **Untracked reads are not dependencies** (req derived.deps.untrack, req untrack.reads). A signal
  that the program of a derived, replayed on its last run, does not read outside `untrack` is not
  among its dependencies. -/
theorem untracked_not_dep {st : DS V X R} (hi : Inv g st) {j : Nat} {r : Except X V}
    (hr : st.dval j = some r) (ha : st.asg j = false) {s : Sig}
    (hs : s ∉ (g.fn j).treads (oracleR (st.deps j)) (oracleR (st.ureads j))) :
    ∀ d ∈ st.deps j, d.sig ≠ s := by
  intro d hd he
  exact hs (he ▸ (hi.replay j r hr ha).2.2 d hd)

/-- A changed source among the recorded dependencies of a derived makes it not up to date. -/
theorem setS_not_fresh {st : DS V X R} (hi : Inv g st) {i : Nat} {v : V} {j : Nat} {d : Dep (Except X V)}
    (hd : d ∈ st.deps j) (hs : d.sig = .src i) (hch : g.srcEquals i v (st.sval i) = false) :
    ∀ st' : DS V X R, (setS g i v st).sver = st'.sver → st'.deps j = st.deps j → ¬ fresh st' (.der j) := by
  intro st' hv hdeps hf
  rw [fresh_der] at hf
  obtain ⟨_, _, h3⟩ := hf
  have := (h3 d (by rw [hdeps]; exact hd)).1
  rw [hs] at this
  simp only [DS.curVer] at this
  rw [← hv] at this
  unfold setS at this
  simp only [hch, Bool.false_eq_true, ↓reduceIte, fset_same] at this
  have := hi.depLe j d hd
  omega

/-- **A write to a dependency re-evaluates the derived, once** (req derived.error,
  req reactivity.derived.error-value, req derived.override.reset). If a source that an up-to-date
  derived recorded changes, the next UpdateDerived of the derived runs its function exactly once,
  clears the assigned-value mark, and stores the result of its function on the current values. -/
theorem dep_change_reruns (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) {i : Nat} {v : V} {j : Nat}
    {d : Dep (Except X V)} (hd : d ∈ st.deps j) (hs : d.sig = .src i)
    (hch : g.srcEquals i v (st.sval i) = false) :
    let st' := upd g j (setS g i v st)
    st'.runs j = st.runs j + 1 ∧ st'.asg j = false ∧
      st'.dval j = some ((g.fn j).eval st'.cur (oracleR (st'.ureads j))) := by
  have hi1 := setS_inv g hi i v
  have e1 : setS g i v st = { st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 } := by
    unfold setS; simp [hch]
  have hrec : RecOKFor g j (fun j' _ st' => upd g j' st') := fun j' _ st' hi' => upd_ok g hg j' st' hi'
  show (upd g j (setS g i v st)).runs j = _ ∧ _
  rw [upd_eq]
  dsimp only [updStepX]
  obtain ⟨h1, h2, _⟩ := isDirtyX_ok g hrec (setS g i v st) hi1
  have hnf1 : ¬ fresh (setS g i v st) (.der j) :=
    setS_not_fresh g hi hd hs hch _ rfl (by rw [e1])
  have hdirty : (isDirtyX j (fun j' _ st' => upd g j' st') (setS g i v st)).1 = true := by
    cases hb : (isDirtyX j (fun j' _ st' => upd g j' st') (setS g i v st)).1
    · exfalso
      have hf := h2 hb
      have hS := h1.above j (Nat.le_refl _)
      exact setS_not_fresh g hi hd hs hch _ h1.frame.sver.symm (by rw [hS.deps, e1]) hf
    · rfl
  simp only [hdirty, ↓reduceIte]
  obtain ⟨hU, hruns, hasg⟩ := executeX_ok g hrec (hg j) h1 hnf1
  refine ⟨by rw [hruns, e1], hasg, (consistency g hU.mono.inv hU.fresh hasg).1⟩

/-! ### AssignDerived -/

theorem override_ok {st : DS V X R} (hi : Inv g st) {d : Nat} (hf : fresh st (.der d)) (w : V) :
    Inv g (ovr st d w) ∧ fresh (ovr st d w) (.der d) := by
  have hne : ∀ s, s ≠ .der d → (ovr st d w).cur s = st.cur s ∧ (ovr st d w).curVer s = st.curVer s := by
    intro s hs
    cases s with
    | src _ => exact ⟨rfl, rfl⟩
    | der m =>
      have hm : m ≠ d := fun h => hs (by rw [h])
      simp [ovr, DS.cur, DS.curVer, fset, hm]
  have hinv : Inv g (ovr st d w) := by
    refine ⟨fun i => Nat.le_trans (hi.sverLe i) (Nat.le_succ _), fun j => ?_,
      fun j e he => Nat.le_trans (hi.depLe j e he) (Nat.le_succ _), fun j e he hv => ?_, hi.below,
      fun j r hr ha => ?_⟩
    · simp only [ovr, fset]; split
      · exact Nat.le_refl _
      · exact Nat.le_trans (hi.dverLe j) (Nat.le_succ _)
    · by_cases hs : e.sig = .der d
      · exfalso
        rw [hs] at hv; simp [ovr, DS.curVer] at hv
        have := hi.depLe j e he; omega
      · rw [(hne _ hs).1]; rw [(hne _ hs).2] at hv; exact hi.verVal j e he hv
    · by_cases hj : j = d
      · subst hj; simp [ovr] at ha
      · have e1 : (ovr st d w).dval j = st.dval j := by simp [ovr, fset, hj]
        have e2 : (ovr st d w).asg j = st.asg j := by simp [ovr, fset, hj]
        rw [e1] at hr; rw [e2] at ha
        exact hi.replay j r hr ha
  refine ⟨hinv, ?_⟩
  have hf' := hf
  rw [fresh_der] at hf' ⊢
  obtain ⟨_, h2, h3⟩ := hf'
  refine ⟨by simp [ovr], h2, fun e he => ?_⟩
  obtain ⟨hv, hm⟩ := h3 e he
  have hsd : e.sig ≠ .der d := fun h => by have := hi.below d e he d h; omega
  refine ⟨by rw [(hne _ hsd).2, hv], fun m hs => ?_⟩
  obtain ⟨hmd, hfm⟩ := hm m hs
  refine ⟨hmd, fresh_frame_lt (st := st) (st' := ovr st d w) d (fun m' hm' => ?_) rfl m hmd hfm⟩
  have hne' : m' ≠ d := by omega
  simp [ovr, fset, hne']

theorem assign_cases (d : Nat) (w : V) (st : DS V X R) :
    (assign g d w st = upd g d st ∧ ∃ w', (upd g d st).dval d = some (.ok w') ∧ g.strictEq w w' = true) ∨
    (assign g d w st = ovr (upd g d st) d w ∧
      ∀ w', (upd g d st).dval d = some (.ok w') → g.strictEq w w' = false) := by
  unfold assign assignStep
  generalize upd g d st = st1
  split
  · rename_i w' hw
    split
    · rename_i heq; exact .inl ⟨rfl, w', hw, heq⟩
    · rename_i hne
      exact .inr ⟨rfl, fun w'' h => by rw [hw] at h; cases h; simpa using hne⟩
  · rename_i hnot
    exact .inr ⟨rfl, fun w' h => absurd h (hnot w')⟩

/-- **AssignDerived** (sec-assignderived) keeps the invariant and leaves the derived up to date. -/
theorem assign_ok (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) (d : Nat) (w : V) :
    Inv g (assign g d w st) ∧ fresh (assign g d w st) (.der d) := by
  have hu := upd_ok g hg d st hi
  rcases assign_cases g d w st with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact ⟨hu.mono.inv, hu.fresh⟩
  · rw [h]; exact override_ok g hu.mono.inv hu.fresh w

/-- **Writable deriveds** (req derived.override, req derived.override.stale,
  req derived.override.binding, req derived.class-field.override). If IsStrictlyEqual relates only
  identical values, then after `d = w` the derived holds `w`, and the next Get returns `w` without
  running its function, also when a dependency of the derived had changed since its last
  evaluation and `w` is strictly equal to the stale value (AssignDerived evaluates the derived
  first, step 2; the reference implementation compares with the stale value, see the NOTE of
  sec-assignderived). -/
theorem assign_get (hg : g.Acyclic) (hse : ∀ a b, g.strictEq a b = true → a = b) {st : DS V X R}
    (hi : Inv g st) (d : Nat) (w : V) :
    get g (.der d) (assign g d w st) = (assign g d w st, .ok w) := by
  have hA := assign_ok g hg hi d w
  rw [get_memo g d _ hA.2]
  congr 1
  rcases assign_cases g d w st with ⟨h, w', hw, heq⟩ | ⟨h, _⟩
  · rw [h]; simp only [DS.cur, hw, Option.getD_some, hse w w' heq]
  · rw [h]; simp [ovr, DS.cur]

/-- **Writable deriveds with any IsStrictlyEqual** (req derived.override, req derived.override.stale,
  sec-assignderived). After `d = w`, the next Get returns, without running the function of the
  derived, either `w` or the up-to-date value `w'` of the derived when `w` is strictly equal to it
  (step 3 of AssignDerived keeps the value; with IsStrictlyEqual of ECMAScript this is the case of
  `+0` and `-0`). `assign_get` is the case where strict equality is identity. -/
theorem assign_get_strict (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) (d : Nat) (w : V) :
    ∃ w', get g (.der d) (assign g d w st) = (assign g d w st, .ok w') ∧ (w' = w ∨ g.strictEq w w' = true) := by
  have hA := assign_ok g hg hi d w
  rw [get_memo g d _ hA.2]
  rcases assign_cases g d w st with ⟨h, w', hw, heq⟩ | ⟨h, _⟩
  · refine ⟨w', ?_, .inr heq⟩
    rw [h]; simp only [DS.cur, hw, Option.getD_some]
  · refine ⟨w, ?_, .inl rfl⟩
    rw [h]; simp [ovr, DS.cur]

/-- **Assignment notifies the reactions** (req derived.override): when the assigned value is not
  strictly equal to the up-to-date value of the derived, the derived gets a new version, different
  from every version that a reaction recorded for it, so every reaction that depends on it is
  invalidated; an assignment of a strictly equal value changes nothing but the evaluation of
  step 2. -/
theorem assign_notifies (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) (d : Nat) (w : V) :
    (assign g d w st = upd g d st ∧ ∃ w', (upd g d st).dval d = some (.ok w') ∧ g.strictEq w w' = true) ∨
    (∀ j, ∀ e ∈ (assign g d w st).deps j, e.sig = .der d → e.ver ≠ (assign g d w st).dver d) := by
  have hu := upd_ok g hg d st hi
  rcases assign_cases g d w st with h | ⟨h, _⟩
  · exact .inl h
  · refine .inr fun j e he _ => ?_
    rw [h] at he ⊢
    simp only [ovr] at he ⊢
    have := hu.mono.inv.depLe j e he
    simp; omega

/-! ### Disconnection -/

theorem disconnectD_cases (k : Nat) (st : DS V X R) :
    (st.req k = false ∧ disconnectD g k st = { st with conn := fset st.conn k false }) ∨
    (st.req k = true ∧ disconnectD g k st =
      { st with conn := fset st.conn k false, force := fset st.force k true,
                req := fset st.req k false,
                aborts := st.aborts ++ [⟨.der k, st.runs k - 1, .disconnect, g.stale⟩],
                lw := st.lw ++ g.listenD k (st.runs k - 1) }) := by
  unfold disconnectD abortD
  cases h : st.req k <;> simp [h]

theorem disconnectD_inv {st : DS V X R} (hi : Inv g st) (k : Nat) : Inv g (disconnectD g k st) := by
  rcases disconnectD_cases g k st with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;>
    exact inv_congr g hi rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Abort on disconnection** (req reactivity.abort.disconnect, req reactivity.abort.reason). When a
  derived whose last run requested an abort signal is disconnected, that signal is aborted with
  the stale reaction error, and the derived is evaluated again when it is next read: the next
  UpdateDerived runs its function once. -/
theorem disconnect_aborts (hg : g.Acyclic) {st : DS V X R} (hi : Inv g st) (k : Nat) (hr : st.req k = true) :
    (⟨.der k, st.runs k - 1, .disconnect, g.stale⟩ : Abort R) ∈ (disconnectD g k st).aborts ∧
    (upd g k (disconnectD g k st)).runs k = st.runs k + 1 := by
  rcases disconnectD_cases g k st with ⟨h0, _⟩ | ⟨_, h⟩
  · rw [hr] at h0; cases h0
  refine ⟨by rw [h]; simp, ?_⟩
  have hi1 := disconnectD_inv g hi k
  have hrec : RecOKFor g k (fun j' _ st' => upd g j' st') := fun j' _ st' hi' => upd_ok g hg j' st' hi'
  have hnf : ¬ fresh (disconnectD g k st) (.der k) := by
    rw [fresh_der, h]; simp [fset]
  rw [upd_eq]
  dsimp only [updStepX, isDirtyX]
  have hc : (((disconnectD g k st).dval k).isNone || (disconnectD g k st).force k) = true := by
    rw [h]; simp [fset]
  simp only [hc, ↓reduceIte]
  have := (executeX_ok g hrec (hg k) (Mono.refl k hi1) hnf).2.1
  rw [this, h]

/-! ### Reachable states -/

/-- The states of the sources and deriveds reachable from an initial state by Get from outside any
  reaction, Set, AssignDerived, disconnection, and the performance of the queued writes of abort
  listeners (`MachineEffects.lean` performs them as Sets). -/
inductive DReach (g : XGraph V X R) : DS V X R → Prop
  | init (vals : Nat → V) : DReach g (DS.init vals)
  | get {st} (s : Sig) : DReach g st → DReach g (get g s st).1
  | set {st} (i : Nat) (v : V) : DReach g st → DReach g (setS g i v st)
  | assign {st} (d : Nat) (w : V) : DReach g st → DReach g (assign g d w st)
  | disconnect {st} (k : Nat) : DReach g st → DReach g (disconnectD g k st)
  | drain {st} : DReach g st → DReach g { st with lw := [] }

/-- Every reachable state satisfies the invariant, and every abort so far carried the stale
  reaction error (req reactivity.abort.reason). -/
theorem dreach_inv (hg : g.Acyclic) {st : DS V X R} (h : DReach g st) :
    Inv g st ∧ ∀ a ∈ st.aborts, a.reason = g.stale := by
  induction h with
  | init vals => exact ⟨init_inv g vals, by simp [DS.init]⟩
  | get s _ ih =>
    cases s with
    | src i => exact ih
    | der j =>
      have hu := upd_ok g hg j _ ih.1
      obtain ⟨t, ht, hr⟩ := hu.mono.aborts
      refine ⟨hu.mono.inv, fun a ha => ?_⟩
      simp only [get] at ha
      rw [ht] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih.2 a ha
      · exact hr a ha
  | set i v _ ih =>
    refine ⟨setS_inv g ih.1 i v, ?_⟩
    rcases setS_cases g i v _ with h | ⟨_, h⟩ <;> rw [h] <;> exact ih.2
  | assign d w _ ih =>
    rename_i st _
    have hu := upd_ok g hg d st ih.1
    refine ⟨(assign_ok g hg ih.1 d w).1, fun a ha => ?_⟩
    obtain ⟨t, ht, hr⟩ := hu.mono.aborts
    have hab : (assign g d w st).aborts = (upd g d st).aborts := by
      rcases assign_cases g d w st with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; rfl
    rw [hab, ht] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih.2 a ha
    · exact hr a ha
  | disconnect k _ ih =>
    rename_i st _
    refine ⟨disconnectD_inv g ih.1 k, fun a ha => ?_⟩
    rcases disconnectD_cases g k st with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at ha
    · exact ih.2 a ha
    · simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact ih.2 a ha
      · rw [ha]
  | drain _ ih =>
    exact ⟨inv_congr g ih.1 rfl rfl rfl rfl rfl rfl rfl rfl, ih.2⟩

end steps

end

end SvelteReactivity.XM
