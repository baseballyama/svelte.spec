/-
  Annex D.1, package 06-props-04: a memoized value is the value that its function has now.

  The machine of the package 05-derived-effects-02 relates states by versions. Here versions are tied to
  values: a signal that keeps its version keeps its value (`Stable`), a recorded dependency whose version is
  current has the recorded value (`RV`), and the last evaluation of a derived whose function only reads
  signals gives the same completion in every state in which its dependencies have the recorded values
  (`Rep`, by `replay`). So an up-to-date derived of that kind has the value that its function returns when
  it is called in the current state (`der_now`).

  The sources considered are the first `n0`: those that exist when the history starts. The model gives no new
  version to a source that a derived writes because it created it, so a later source has no such law.

  Clause references: sec-get, sec-updatederived, sec-setderivedvalue, sec-internalset, sec-assignderived,
  sec-commitdependencies.
-/
import SvelteReactivity.Pkg06Props04

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg06Props04

open SvelteReactivity SvelteReactivity.Values SvelteReactivity.Pkg05DerivedEffects02

variable {P : Type} [DecidableEq P]

/-! ### Versions and values -/

/-- A derived, or a source that existed at the start of the history. -/
def Small (n0 : Nat) : Sig → Prop
  | .src i => i < n0
  | .der _ => True

/-- A signal that has the same version in the later state `b` has the same value. -/
structure Stable (n0 : Nat) (a b : St P) : Prop where
  ver : ∀ s, a.d.curVer s ≤ b.d.curVer s
  val : ∀ s, Small n0 s → b.d.curVer s = a.d.curVer s → b.d.cur s = a.d.cur s

theorem Stable.refl (n0 : Nat) (a : St P) : Stable n0 a a := ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Stable.trans {n0 : Nat} {a b c : St P} (h1 : Stable n0 a b) (h2 : Stable n0 b c) : Stable n0 a c :=
  ⟨fun s => Nat.le_trans (h1.ver s) (h2.ver s), fun s hs h => by
    have := h1.ver s; have := h2.ver s
    exact (h2.val s hs (by omega)).trans (h1.val s hs (by omega))⟩

/-- The recorded dependencies `l`: their versions are not newer than the current ones, and one that has the
  current version has the current value. -/
def RV (n0 : Nat) (st : St P) (l : List (Dep (Cmp P))) : Prop :=
  ∀ e ∈ l, Small n0 e.sig → e.ver ≤ st.d.curVer e.sig ∧ (st.d.curVer e.sig = e.ver → st.d.cur e.sig = e.val)

theorem RV.mono {n0 : Nat} {a b : St P} {l : List (Dep (Cmp P))} (h : RV n0 a l) (hs : Stable n0 a b) : RV n0 b l := by
  intro e he hsm
  obtain ⟨h1, h2⟩ := h e he hsm
  have h3 := hs.ver e.sig
  exact ⟨Nat.le_trans h1 h3, fun h4 => (hs.val e.sig hsm (by omega)).trans (h2 (by omega))⟩

/-- A program that only reads signals, tracked: sources that existed at the start, and deriveds of `D` with a
  number below `k`. It may branch on the values and throw. The getters of the attributes, and PropValue, are
  such programs. -/
inductive Pure (n0 : Nat) (D : Nat → Bool) (k : Nat) : Code P → Prop
  | ret (v : JV P) : Pure n0 D k (.ret v)
  | throw (x : JV P) : Pure n0 D k (.throw x)
  | src (i : Nat) (f : Cmp P → Code P) : i < n0 → (∀ x, Pure n0 D k (f x)) → Pure n0 D k (.act (.get true (.src i)) f)
  | der (j : Nat) (f : Cmp P → Code P) : D j = true → j < k → (∀ x, Pure n0 D k (f x)) →
      Pure n0 D k (.act (.get true (.der j)) f)

theorem Pure.done {n0 : Nat} {D : Nat → Bool} {k : Nat} (x : Cmp P) : Pure n0 D k (Code.done x) := by
  cases x
  · exact .throw _
  · exact .ret _

theorem Pure.andThen {n0 : Nat} {D : Nat → Bool} {k : Nat} {c : Code P} (h : Pure n0 D k c) {f : JV P → Code P}
    (hf : ∀ v, Pure n0 D k (f v)) : Pure n0 D k (c.andThen f) := by
  induction h with
  | ret v => exact hf v
  | throw x => exact .throw x
  | src i g hi _ ih => exact .src i _ hi ih
  | der j g h1 h2 _ ih => exact .der j _ h1 h2 ih

theorem Pure.weaken {n0 : Nat} {D : Nat → Bool} {k k' : Nat} {c : Code P} (h : Pure n0 D k c) (hk : k ≤ k') : Pure n0 D k' c := by
  induction h with
  | ret v => exact .ret v
  | throw x => exact .throw x
  | src i g hi _ ih => exact .src i _ hi ih
  | der j g h1 h2 _ ih => exact .der j _ h1 (Nat.lt_of_lt_of_le h2 hk) ih

/-- The completion `res` of a run of `c` that recorded `L`: `c` completes in the same way in every state in which the
  signals of `L` are up to date and have the recorded values, and changes nothing there. -/
def Rep (g : Graph P) (n0 : Nat) (D : Nat → Bool) (c : Code P) (L : List (Dep (Cmp P))) (res : Cmp P) : Prop :=
  (∀ e ∈ L, Small n0 e.sig) ∧
  ∀ b : St P, (∀ j, D j = true → b.made j = true) → (∀ e ∈ L, XM.fresh b.d e.sig ∧ b.d.cur e.sig = e.val) →
    ∀ r, (exec g.N (upd g) .none c b r).res = res ∧ (exec g.N (upd g) .none c b r).st.d = b.d

/-- The invariant of the values: the start sources and the deriveds of `D` exist, versions identify the values of the
  dependencies, and the last evaluation of a derived that only reads signals can be replayed. -/
structure SV (g : Graph P) (n0 : Nat) (D : Nat → Bool) (st : St P) : Prop where
  n : n0 ≤ st.nsrc
  made : ∀ j, D j = true → st.made j = true
  dps : ∀ j, RV n0 st (st.d.deps j)
  rep : ∀ j c res, g.decl j = .expr c → Pure n0 D j c → st.last j = some res → Rep g n0 D c (st.d.deps j) res

variable {g : Graph P} {n0 : Nat} {D : Nat → Bool}

theorem SV.of {a b : St P} (h : SV g n0 D a) (hs : Stable n0 a b) (h1 : b.d.deps = a.d.deps) (h2 : b.last = a.last)
    (h3 : ∀ j, a.made j = true → b.made j = true) (h4 : a.nsrc ≤ b.nsrc) : SV g n0 D b :=
  ⟨Nat.le_trans h.n h4, fun j hj => h3 j (h.made j hj), fun j => by rw [h1]; exact (h.dps j).mono hs,
   fun j c res hd hp hl => by rw [h1]; exact h.rep j c res hd hp (by rw [← h2]; exact hl)⟩

/-- A step of the store: its values are stable and keep the invariant. -/
def Step (g : Graph P) (n0 : Nat) (D : Nat → Bool) (a b : St P) : Prop := Stable n0 a b ∧ (SV g n0 D a → SV g n0 D b)

theorem Step.refl (a : St P) : Step g n0 D a a := ⟨Stable.refl n0 a, id⟩

theorem Step.trans {a b c : St P} (h1 : Step g n0 D a b) (h2 : Step g n0 D b c) : Step g n0 D a c :=
  ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

theorem Step.of_quiet {n : Nat} {a b : St P} (h : Quiet n a b) (hn : n0 ≤ n) : Step g n0 D a b := by
  have hs : Stable n0 a b := by
    refine ⟨fun s => ?_, fun s hs _ => ?_⟩
    · cases s <;> simp only [XM.DS.curVer, h.sver, h.dver] <;> exact Nat.le_refl _
    · cases s with
      | src i => simp only [XM.DS.cur]; rw [h.sval i (Nat.lt_of_lt_of_le hs hn)]
      | der j => simp only [XM.DS.cur]; rw [h.dval]
  exact ⟨hs, fun hv => hv.of hs h.deps h.last (fun j hj => by rw [h.made]; exact hj) h.nsrc⟩

theorem Step.rd (a : St P) (rd : Nat → Nat) : Step g n0 D a { a with rd := rd } :=
  ⟨⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩, fun hv => hv.of ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩ rfl rfl (fun _ h => h) (Nat.le_refl _)⟩

theorem Step.asn (a : St P) (asn : Nat → Nat) : Step g n0 D a { a with asn := asn } :=
  ⟨⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩, fun hv => hv.of ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩ rfl rfl (fun _ h => h) (Nat.le_refl _)⟩

theorem Step.throwErr (kind : String) (a : St P) (r : Run P) : Step g n0 D a (throwErr kind a r).st :=
  Step.of_quiet (heap_quiet n0 a _ (by simp)) (Nat.le_refl _)

/-- Set of a source outside deriveds. -/
theorem Step.setS (N : Ora P) (i : Nat) (v : JV P) (a : St P) (hi : Inv N a) :
    Step g n0 D a { a with d := XM.setS (store N) i v a.d } := by
  have hs : Stable n0 a { a with d := XM.setS (store N) i v a.d } := by
    refine ⟨(setS_grows N i v a hi).1.ver, fun s _ h => ?_⟩
    rcases XM.setS_cases (store N) i v a.d with h' | ⟨_, h'⟩
    · dsimp only; rw [h']
    · dsimp only at h ⊢; rw [h'] at h ⊢
      cases s with
      | der j => rfl
      | src j =>
        by_cases hj : j = i
        · subst hj
          have := hi.sverLe j
          simp only [XM.DS.curVer, fset_same] at h; omega
        · simp [XM.DS.cur, fset, hj]
  exact ⟨hs, fun hv => hv.of hs (by
    dsimp only; rcases XM.setS_cases (store N) i v a.d with h' | ⟨_, h'⟩ <;> rw [h']) rfl (fun _ h => h) (Nat.le_refl _)⟩

theorem Step.writeSrc (N : Ora P) (m : Mode) (i : Nat) (v : JV P) (a : St P) (hi : Inv N a) (ho : m.isDer = true → n0 ≤ i) :
    Step g n0 D a (writeSrc N m i v a) := by
  unfold Pkg05DerivedEffects02.writeSrc
  split
  · rename_i hd
    have := ho hd
    refine Step.of_quiet (n := n0) { Quiet.refl n0 a with sval := fun j hj => ?_ } (Nat.le_refl _)
    simp only [fset]; split
    · omega
    · rfl
  · exact Step.setS N i v a hi

/-- Steps 3 and 4 of AssignDerived. -/
theorem Step.assign (N : Ora P) (k : Nat) (v : JV P) (a : St P) (hi : Inv N a) :
    Step g n0 D a { a with d := XM.assignStep (store N) a.d k v } := by
  rcases assignStep_cases N a.d k v with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact Step.refl a
  · rw [h]
    have hs : Stable n0 a { a with d := XM.ovr a.d k v } := by
      refine ⟨fun s => ?_, fun s _ h' => ?_⟩
      · cases s with
        | src i => exact Nat.le_refl _
        | der j =>
          have := hi.dverLe j
          simp only [XM.ovr, XM.DS.curVer, fset]; split <;> omega
      · cases s with
        | src i => rfl
        | der j =>
          by_cases hj : j = k
          · subst hj
            have := hi.dverLe j
            simp only [XM.ovr, XM.DS.curVer, fset_same] at h'; omega
          · simp [XM.ovr, XM.DS.cur, fset, hj]
    exact ⟨hs, fun hv => hv.of hs rfl rfl (fun _ h => h) (Nat.le_refl _)⟩

/-! ### Programs -/

/-- What UpdateDerived of `j` guarantees for the values. -/
def VOK (g : Graph P) (n0 : Nat) (D : Nat → Bool) (up : Nat → St P → St P) (j : Nat) : Prop :=
  ∀ st, Inv g.N st → (0 < st.rd j ∨ 0 < st.asn j) → SV g n0 D st → Step g n0 D st (up j st)

/-- What an operation or a program guarantees for the values. -/
def VPost (g : Graph P) (n0 : Nat) (D : Nat → Bool) (st : St P) (r : Run P) (o : Out P) : Prop :=
  Step g n0 D st o.st ∧ (RV n0 st r.acc → RV n0 o.st o.run.acc)

theorem VPost.trans {st : St P} {r : Run P} {o o' : Out P} (h1 : VPost g n0 D st r o) (h2 : VPost g n0 D o.st o.run o') :
    VPost g n0 D st r o' := ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

theorem VPost.same {st : St P} {r : Run P} {o : Out P} (h : Step g n0 D st o.st) (ha : o.run.acc = r.acc) :
    VPost g n0 D st r o := ⟨h, fun hr => by rw [ha]; exact hr.mono h.1⟩

theorem note_v (m : Mode) (t : Bool) (s : Sig) (st : St P) (r : Run P) (h : RV n0 st r.acc) :
    RV n0 st (note m t s st r).acc := by
  unfold note
  split
  · intro e he hs
    rcases XM.mem_recordX he with h' | h'
    · exact h e h' hs
    · subst h'; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · exact h

section programs
variable {up : Nat → St P → St P} {m : Mode} {n : Nat}

theorem readSig_v (hv : ∀ j, m.below j = true → VOK g n0 D up j) {st : St P} {r : Run P} (hp : Pre g.N m n st r)
    (hs : SV g n0 D st) (t : Bool) (s : Sig) : VPost g n0 D st r (readSig up m t s st r) := by
  unfold Pkg05DerivedEffects02.readSig
  cases s with
  | src i => exact ⟨Step.refl st, note_v m t _ st r⟩
  | der j =>
    dsimp only
    split
    · exact .same (Step.throwErr _ st r) rfl
    split
    · exact .same (Step.throwErr _ st r) rfl
    rename_i hb
    have hq : Quiet n st { st with rd := fset st.rd j (st.rd j + 1) } :=
      { Quiet.refl n st with rd := fun i => by simp only [fset]; split <;> simp_all }
    have h1 := (Step.rd (g := g) (n0 := n0) (D := D) st (fset st.rd j (st.rd j + 1)))
    have h2 := h1.trans (hv j (by simpa using hb) _ (hq.inv hp.inv) (.inl (by simp)) (h1.2 hs))
    exact ⟨h2, fun hr => note_v m t _ _ r (hr.mono h2.1)⟩

theorem assignD_v (hup : ∀ j, m.below j = true → UpOK g.N up j) (hv : ∀ j, m.below j = true → VOK g n0 D up j) {st : St P}
    {r : Run P} (hp : Pre g.N m n st r) (hs : SV g n0 D st) (d : Nat) (v : JV P) : VPost g n0 D st r (assignD g.N up m d v st r) := by
  unfold assignD
  split
  · exact .same (Step.throwErr _ st r) rfl
  rename_i hm
  split
  · exact .same (Step.throwErr _ st r) rfl
  have hb : m.below d = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  have hi := (asn_grows g.N st d hp.inv).2
  have h1 := Step.asn (g := g) (n0 := n0) (D := D) st (fset st.asn d (st.asn d + 1))
  have h2 := hv d hb _ hi (.inr (by simp)) (h1.2 hs)
  have h3 := (hup d hb _ hi (.inr (by simp))).2.1
  exact .same ((h1.trans h2).trans (Step.assign g.N d v _ h3)) rfl

theorem step_v (hn : n0 ≤ n) (hup : ∀ j, m.below j = true → UpOK g.N up j) (hv : ∀ j, m.below j = true → VOK g n0 D up j)
    {st : St P} {r : Run P} (hp : Pre g.N m n st r) (hs : SV g n0 D st) (a : Act P) :
    VPost g n0 D st r (step g.N up m a st r) := by
  have hid : ∀ x, VPost g n0 D st r ⟨st, x, r⟩ := fun x => .same (Step.refl st) rfl
  have hpx : ∀ v, Step g n0 D st (proxify v st r).1 ∧ (proxify v st r).2.2.acc = r.acc ∧ Inv g.N (proxify v st r).1 := fun v => by
    obtain ⟨h1, h2, _⟩ := proxify_quiet v st r hp.src
    exact ⟨Step.of_quiet h1 hn, h2, h1.inv hp.inv⟩
  have hw : ∀ i v x, (m.isDer = true → n0 ≤ i) →
      VPost g n0 D st r ⟨writeSrc g.N m i (proxify v st r).2.1 (proxify v st r).1, x, (proxify v st r).2.2⟩ := fun i v x ho => by
    obtain ⟨h1, h2, h3⟩ := hpx v
    exact .same (h1.trans (Step.writeSrc g.N m i _ _ h3 ho)) h2
  unfold Pkg05DerivedEffects02.step
  cases a with
  | get t s => exact readSig_v hv hp hs t s
  | prop o key =>
    dsimp only
    split
    · split
      · exact hid _
      · split
        · exact readSig_v hv hp hs true _
        · exact hid _
      · exact hid _
    · exact .same (Step.throwErr _ st r) rfl
    · exact hid _
  | setProp o key v =>
    dsimp only
    split
    · split
      · refine .same ⟨⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩, fun hv => ?_⟩ rfl
        exact hv.of ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩ rfl rfl (fun _ h => h) (Nat.le_refl _)
      · split
        · exact .same (Step.throwErr _ st r) rfl
        · rename_i hr
          split
          · rename_i i hi
            refine hw i v _ (fun hd => ?_)
            have := (not_rejects_own hp hr hd).2
            have := propSrc_gt hi; omega
          · exact hid _
      · exact hid _
    · exact .same (Step.throwErr _ st r) rfl
    · exact hid _
  | set i v =>
    dsimp only
    split
    · exact .same (Step.throwErr _ st r) rfl
    · rename_i hr
      exact hw i v _ (fun hd => Nat.le_trans hn (not_rejects_own hp hr hd).2)
  | assign d v => exact assignD_v hup hv hp hs d v
  | update d pre inc =>
    dsimp only
    have h1 := readSig_ok hup hp true (.der d)
    have h2 := readSig_v hv hp hs true (.der d)
    generalize Pkg05DerivedEffects02.readSig up m true (.der d) st r = o at h1 h2
    split
    · exact h2
    · split
      · exact h2.trans (.same (Step.throwErr _ _ _) rfl)
      · rename_i new _
        exact h2.trans (assignD_v hup hv (h1.pre hp) (h2.1.2 hs) d new)
  | obj ps => exact .same (Step.of_quiet (heap_quiet n0 st _ (by simp)) (Nat.le_refl _)) rfl
  | state v => exact .same (hpx v).1 (hpx v).2.1
  | signal => exact .same (Step.refl st) rfl

theorem exec_v (hn : n0 ≤ n) (hup : ∀ j, m.below j = true → UpOK g.N up j) (hv : ∀ j, m.below j = true → VOK g n0 D up j) :
    ∀ (c : Code P) (st : St P) (r : Run P), Pre g.N m n st r → SV g n0 D st → VPost g n0 D st r (exec g.N up m c st r)
  | .ret _, st, _, _, _ => .same (Step.refl st) rfl
  | .throw _, st, _, _, _ => .same (Step.refl st) rfl
  | .act a k, st, r, hp, hs => by
    have h1 := step_v hn hup hv hp hs a
    exact h1.trans (exec_v hn hup hv (k _) _ _ ((step_ok hup hp a).pre hp) (h1.1.2 hs))
  | .var v k, st, r, hp, hs => by
    obtain ⟨q, ha, ho⟩ := newVar_quiet v st r hp.src
    have h1 : Post g.N m n st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := by
      refine Post.quiet hp q ha (fun hd i hi => ?_)
      rcases ho i hi with h | h
      · exact hp.own hd i h
      · exact h
    have h2 : VPost g n0 D st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := .same (Step.of_quiet q hn) ha
    exact h2.trans (exec_v hn hup hv (k _) _ _ (h1.pre hp) (h2.1.2 hs))

end programs

/-! ### The replay of an evaluation -/

theorem recordX_mono {acc : List (Dep (Cmp P))} {s : Sig} {ver : Nat} {x : Cmp P} : ∀ e ∈ acc, e ∈ XM.recordX acc s ver x := by
  intro e he; unfold XM.recordX; split
  · exact he
  · exact List.mem_append_left _ he

/-- A tracked read records the signal with the value that it returns, also if the signal was read before. -/
theorem recordX_val {st : St P} {acc : List (Dep (Cmp P))} {s : Sig} {k : Nat} (hs : Small n0 s) (hv : RV n0 st acc)
    (hf : RecFresh k st acc) : ∃ e ∈ XM.recordX acc s (st.d.curVer s) (st.d.cur s), e.sig = s ∧ e.val = st.d.cur s := by
  unfold XM.recordX
  split
  · rename_i h
    obtain ⟨v, hl⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨e, he, h1, _⟩ := lookup_mem hl
    refine ⟨e, he, h1, ?_⟩
    have := (hv e he (h1 ▸ hs)).2 (hf e he).2.1
    rw [← this, h1]
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩

theorem recordX_small {acc : List (Dep (Cmp P))} {s : Sig} {ver : Nat} {x : Cmp P} (hs : Small n0 s)
    (h : ∀ e ∈ acc, Small n0 e.sig) : ∀ e ∈ XM.recordX acc s ver x, Small n0 e.sig := by
  intro e he
  rcases XM.mem_recordX he with h' | h'
  · exact h e h'
  · subst h'; exact hs

/-- **The replay of an evaluation** (sec-executederived). A run of a program that only reads signals, by the derived
  `k`, records every signal that it reads with the value that it saw; and in any state in which the recorded signals are
  up to date and have these values, the program completes in the same way. -/
theorem replay {up : Nat → St P → St P} {k n : Nat} (hn : n0 ≤ n) (hup : ∀ j, j < k → UpOK g.N up j)
    (hv : ∀ j, j < k → VOK g n0 D up j) {c : Code P} (hc : Pure n0 D k c) :
    ∀ (st : St P) (r : Run P), Pre g.N (.derived k) n st r → SV g n0 D st → RV n0 st r.acc → RecFresh k st r.acc →
      (∀ e ∈ r.acc, Small n0 e.sig) →
      let o := exec g.N up (.derived k) c st r
      (∀ e ∈ r.acc, e ∈ o.run.acc) ∧ Rep g n0 D c o.run.acc o.res := by
  have hup' : ∀ j, (Mode.derived k).below j = true → UpOK g.N up j := fun j h => hup j (below_lt h)
  have hv' : ∀ j, (Mode.derived k).below j = true → VOK g n0 D up j := fun j h => hv j (below_lt h)
  induction hc with
  | ret v => intro st r _ _ _ _ hsm; exact ⟨fun _ h => h, hsm, fun b _ _ r => ⟨rfl, rfl⟩⟩
  | throw v => intro st r _ _ _ _ hsm; exact ⟨fun _ h => h, hsm, fun b _ _ r => ⟨rfl, rfl⟩⟩
  | src i f hi _ ih =>
    intro st r hp hs hrv hrf hsm
    have ho : i ∉ r.own := fun h => by have := hp.own rfl i h; omega
    have hsi : Small n0 (.src i) := hi
    have h1 := (step_ok hup' hp (.get true (.src i))).pre hp
    have h2 := step_v hn hup' hv' hp hs (.get true (.src i))
    have h3 := ((step_ok hup' hp (.get true (.src i))).der k rfl).2 hrf
    have e : step g.N up (.derived k) (.get true (.src i)) st r =
        ⟨st, .ok (st.d.sval i), { r with acc := XM.recordX r.acc (.src i) (st.d.curVer (.src i)) (st.d.cur (.src i)) }⟩ := by
      simp [Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig, note, Run.owns, ho]
    rw [e] at h1 h2 h3
    obtain ⟨a1, a2, a3⟩ := ih (.ok (st.d.sval i)) st _ h1 hs (h2.2 hrv) h3 (recordX_small hsi hsm)
    simp only [Pkg05DerivedEffects02.exec, e]
    refine ⟨fun e he => a1 e (recordX_mono e he), a2, fun b hb hL r' => ?_⟩
    obtain ⟨e', he', h4, h5⟩ := recordX_val (s := .src i) hsi hrv hrf
    have h6 := (hL e' (a1 e' he')).2
    rw [h4, h5] at h6
    simp only [XM.DS.cur, Except.ok.injEq] at h6
    simp only [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig, h6]
    exact a3 b hb hL _
  | der j f hD hj _ ih =>
    intro st r hp hs hrv hrf hsm
    have hsi : Small n0 (.der j) := trivial
    have h1 := (step_ok hup' hp (.get true (.der j))).pre hp
    have h2 := step_v hn hup' hv' hp hs (.get true (.der j))
    have h3 := ((step_ok hup' hp (.get true (.der j))).der k rfl).2 hrf
    have h3' := ((step_ok hup' hp (.get true (.der j))).der k rfl).1
    have hb : (Mode.derived k).below j = true := by simpa [Mode.below] using hj
    have hm := hs.made j hD
    generalize hst1 : up j { st with rd := fset st.rd j (st.rd j + 1) } = st1 at *
    have e : step g.N up (.derived k) (.get true (.der j)) st r =
        ⟨st1, st1.d.cur (.der j), { r with acc := XM.recordX r.acc (.der j) (st1.d.curVer (.der j)) (st1.d.cur (.der j)) }⟩ := by
      simp [Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig, note, Run.owns, hm, hb, hst1]
    rw [e] at h1 h2 h3 h3'
    have hrv1 : RV n0 st1 r.acc := hrv.mono h2.1.1
    have hrf1 : RecFresh k st1 r.acc := hrf.mono h3'
    obtain ⟨a1, a2, a3⟩ := ih (st1.d.cur (.der j)) st1 _ h1 (h2.1.2 hs) (h2.2 hrv) h3 (recordX_small hsi hsm)
    simp only [Pkg05DerivedEffects02.exec, e]
    refine ⟨fun e he => a1 e (recordX_mono e he), a2, fun b hbm hL r' => ?_⟩
    obtain ⟨e', he', h4, h5⟩ := recordX_val (s := .der j) hsi hrv1 hrf1
    obtain ⟨h6, h7⟩ := hL e' (a1 e' he')
    rw [h4] at h6 h7; rw [h5] at h7
    have h8 := upd_fresh g j { b with rd := fset b.rd j (b.rd j + 1) } h6
    simp only [Pkg05DerivedEffects02.exec, Pkg05DerivedEffects02.step, Pkg05DerivedEffects02.readSig, hbm j hD, Mode.below, h8, h7,
      Bool.not_true, Bool.false_eq_true, ite_false]
    exact a3 { b with rd := fset b.rd j (b.rd j + 1) } hbm hL _

/-! ### UpdateDerived -/

theorem checkDeps_v {up : Nat → St P → St P} : ∀ (l : List (Dep (Cmp P))) (st : St P), Inv g.N st → SV g n0 D st →
    (∀ e ∈ l, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK g.N up m ∧ VOK g n0 D up m) → Step g n0 D st (checkDeps up l st).2
  | [], st, _, _, _ => Step.refl st
  | e :: rest, st, hi, hs, hl => by
    have h1 : Grows st (bring up e.sig st) ∧ Inv g.N (bring up e.sig st) ∧ Step g n0 D st (bring up e.sig st) := by
      cases h : e.sig with
      | src i => exact ⟨Grows.refl st, hi, Step.refl st⟩
      | der j =>
        obtain ⟨hr, h1, h2⟩ := hl e (List.mem_cons_self ..) j h
        exact ⟨(h1 st hi (.inl hr)).1.toGrows, (h1 st hi (.inl hr)).2.1, h2 st hi (.inl hr) hs⟩
    unfold Pkg05DerivedEffects02.checkDeps
    generalize bring up e.sig st = st1 at h1
    obtain ⟨a, b, c⟩ := h1
    dsimp only
    split
    · exact c.trans (checkDeps_v rest st1 b (c.2 hs) (fun e' he' m hm => by
        obtain ⟨x, y⟩ := hl e' (List.mem_cons_of_mem _ he') m hm
        exact ⟨Nat.lt_of_lt_of_le x (a.rd m), y⟩))
    · exact c

theorem commit_v (k : Nat) (o : Out P) (hi : Inv g.N o.st) (ha : RV n0 o.st o.run.acc)
    (hr : ∀ c, g.decl k = .expr c → Pure n0 D k c → Rep g n0 D c o.run.acc o.res) : Step g n0 D o.st (commit g.N k o) := by
  have hs : Stable n0 o.st (commit g.N k o) := by
    have := hi.dverLe k
    unfold Pkg05DerivedEffects02.commit
    refine ⟨fun s => ?_, fun s _ h => ?_⟩
    · cases s with
      | src i => dsimp only; split <;> exact Nat.le_refl _
      | der j =>
        dsimp only; split
        · exact Nat.le_refl _
        · simp only [XM.DS.curVer, fset]; split
          · rename_i hj; subst hj; omega
          · exact Nat.le_refl _
    · cases s with
      | src i => dsimp only; split <;> rfl
      | der j =>
        dsimp only at h ⊢; split
        · rfl
        · rename_i hsm
          simp only [hsm, Bool.false_eq_true, ite_false] at h
          by_cases hj : j = k
          · subst hj; simp only [XM.DS.curVer, fset_same] at h; omega
          · simp [XM.DS.cur, fset, hj]
  have h1 : (commit g.N k o).d.deps = fset o.st.d.deps k o.run.acc := by
    unfold Pkg05DerivedEffects02.commit; dsimp only; split <;> rfl
  have h2 : (commit g.N k o).last = fset o.st.last k (some o.res) := rfl
  refine ⟨hs, fun hv => ⟨hv.n, hv.made, fun j => ?_, fun j c res hd hp hl => ?_⟩⟩
  · rw [h1]; simp only [fset]; split
    · exact ha.mono hs
    · exact (hv.dps j).mono hs
  · rw [h1]; rw [h2] at hl
    by_cases hj : j = k
    · subst hj
      simp only [fset_same] at hl ⊢
      cases hl; exact hr c hd hp
    · simp only [fset, hj, ite_false] at hl ⊢
      exact hv.rep j c res hd hp hl

/-- UpdateDerived keeps the invariant of the values (sec-updatederived). -/
theorem upd_v (g : Graph P) (n0 : Nat) (D : Nat → Bool) (k : Nat) : VOK g n0 D (upd g) k := by
  intro st hi hr hs
  rw [upd_eq]
  have hup : ∀ j, j < k → UpOK g.N (upBelow g k) j := fun j hj => upBelow_ok g hj
  have hvu : ∀ j, j < k → VOK g n0 D (upBelow g k) j := by
    intro j hj st' hi' hr' hs'
    simp only [upBelow, hj, ite_true]; exact upd_v g n0 D j st' hi' hr' hs'
  have hdep : ∀ e ∈ st.d.deps k, ∀ m, e.sig = .der m → 0 < st.rd m ∧ UpOK g.N (upBelow g k) m ∧ VOK g n0 D (upBelow g k) m :=
    fun e he m hm => ⟨hi.seen k e he m hm, hup m (hi.below k e he m hm), hvu m (hi.below k e he m hm)⟩
  show Step g n0 D st (updStep g (upBelow g k) k st)
  have hq : let q := (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st)
      Inv g.N q.2 ∧ Step g n0 D st q.2 := by
    dsimp only
    split
    · exact ⟨hi, Step.refl st⟩
    · refine ⟨?_, checkDeps_v _ _ hi hs hdep⟩
      exact (checkDeps_ok (N := g.N) k st.nsrc (st.d.deps k) st hi (Nat.le_refl _)
        (fun e he m hm => ⟨hi.below k e he m hm, (hdep e he m hm).1, (hdep e he m hm).2.1⟩)).2.1
  unfold updStep
  generalize (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps (upBelow g k) (st.d.deps k) st) = q at hq
  obtain ⟨h1, h2⟩ := hq
  dsimp only
  split
  · have hs' := h2.2 hs
    have hp := Pre.start (N := g.N) (.derived k) h1 (Nat.le_refl _)
    have hx : ∀ c : Code P, VPost g n0 D q.2 {} (exec g.N (upBelow g k) (.derived k) c q.2 {}) := fun c =>
      exec_v hs'.n (fun j h => hup j (below_lt h)) (fun j h => hvu j (below_lt h)) c q.2 {} hp hs'
    have hnil : RV n0 q.2 ({} : Run P).acc := fun _ h => absurd h List.not_mem_nil
    have hcall : VPost g n0 D q.2 {} (call g.N (upBelow g k) k (g.decl k) q.2) := by
      unfold Pkg05DerivedEffects02.call
      cases h : g.decl k with
      | expr c => exact hx c
      | byFn c => exact hx c
      | byVal v => exact .same (Step.throwErr _ _ _) rfl
    refine (h2.trans hcall.1).trans (commit_v k _ (call_ok hup (g.decl k) h1 (Nat.le_refl _)).2.1 (hcall.2 hnil) (fun c hd hpc => ?_))
    rw [hd]
    exact (replay hs'.n hup hvu hpc q.2 {} hp hs' hnil (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)).2
  · exact h2
termination_by k

/-! ### The current value of a derived -/

/-- **An up-to-date derived has the value of its function** (sec-derived). When derived `j`, whose function only reads
  signals, is up to date and does not hold an assigned value, its completion is the one that its function
  gives when it is called in this state, or a value strictly equal to it (the derived keeps `0` when its
  function returns `-0`, derived.equality); and the call changes no signal. -/
theorem der_now (g : Graph P) {st : St P} (hi : Inv g.N st) (hs : SV g n0 D st) {j : Nat} {c : Code P} (hd : g.decl j = .expr c)
    (hc : Pure n0 D j c) (hf : XM.fresh st.d (.der j)) (ha : st.d.asg j = false) :
    let now := exec g.N (upd g) .none c st {}
    now.st.d = st.d ∧ (st.d.cur (.der j) = now.res ∨ same g.N (some (st.d.cur (.der j))) now.res = true) := by
  intro now
  have hf' := hf
  rw [XM.fresh_der] at hf'
  obtain ⟨h1, _, h3⟩ := hf'
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨r', hl, hrr⟩ := hi.last j r hr ha
  obtain ⟨a1, a2⟩ := hs.rep j c r' hd hc hl
  obtain ⟨b1, b2⟩ := a2 st hs.made (fun e he => ⟨by
    obtain ⟨_, h4⟩ := h3 e he
    cases h : e.sig with
    | src i => exact fresh_src _ _
    | der m => exact (h4 m h).2, (hs.dps j e he (a1 e he)).2 (h3 e he).1⟩) {}
  refine ⟨b2, ?_⟩
  have h5 : st.d.cur (.der j) = r := by simp [XM.DS.cur, hr]
  rw [h5, show now.res = r' from b1]
  exact hrr

/-! ### Histories -/

/-- The invariant of a history: that of the machine, that of the values, and the same for the dependencies of the
  effects. -/
structure HInv (g : Graph P) (n0 : Nat) (D : Nat → Bool) (w : W P) : Prop where
  inv : WInv g.N w
  sv : SV g n0 D w.st
  eff : ∀ e, RV n0 w.st (w.edeps e)

theorem HInv.ofSt {w : W P} (h : HInv g n0 D w) {s : St P} (hg : Grows w.st s) (hi : Inv g.N s) (hs : Step g n0 D w.st s) :
    HInv g n0 D { w with st := s } :=
  ⟨(Later.ofSt h.inv hg hi).1, hs.2 h.sv, fun e => (h.eff e).mono hs.1⟩

theorem prog_v (g : Graph P) {m : Mode} (c : Code P) (st : St P) (hi : Inv g.N st) (hs : SV g n0 D st) :
    VPost g n0 D st {} (exec g.N (upd g) m c st {}) :=
  exec_v hs.n (fun j _ => upd_ok g j) (fun j _ => upd_v g n0 D j) c st {} (Pre.start m hi (Nat.le_refl _)) hs

theorem runE_v {w : W P} (h : HInv g n0 D w) (e : Nat) : HInv g n0 D (runE g e w) := by
  obtain ⟨a, b, c⟩ := prog_ok g (m := .effect) (g.eff e) w.st h.inv.st
  have h1 := prog_v g (m := .effect) (g.eff e) w.st h.inv.st h.sv
  refine ⟨⟨b, fun i => ?_⟩, h1.1.2 h.sv, fun i => ?_⟩
  · simp only [Pkg05DerivedEffects02.runE, fset]; split
    · exact c
    · exact (h.inv.recs i).mono a
  · simp only [Pkg05DerivedEffects02.runE, fset]; split
    · exact h1.2 (fun _ h => absurd h List.not_mem_nil)
    · exact (h.eff i).mono h1.1.1

theorem visit_v {w : W P} (h : HInv g n0 D w) (e : Nat) : HInv g n0 D (visit g w e) := by
  unfold Pkg05DerivedEffects02.visit
  have hq : let q := (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st))
      Grows w.st q.2 ∧ Inv g.N q.2 ∧ Step g n0 D w.st q.2 := by
    dsimp only
    split
    · obtain ⟨a, b, _⟩ := checkAll_ok g w.st h.inv.st (w.edeps e) (h.inv.recs e)
      exact ⟨a, b, checkDeps_v _ _ h.inv.st h.sv (fun dp hd m hm => ⟨(h.inv.recs e dp hd).2 m hm, upd_ok g m, upd_v g n0 D m⟩)⟩
    · exact ⟨Grows.refl _, h.inv.st, Step.refl _⟩
  generalize (if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st)) = q at hq
  dsimp only at hq ⊢
  have h1 := h.ofSt hq.1 hq.2.1 hq.2.2
  split
  · exact runE_v h1 e
  · exact h1

theorem visits_v : ∀ (l : List Nat) {w : W P}, HInv g n0 D w → HInv g n0 D (l.foldl (visit g) w)
  | [], _, h => h
  | e :: l, _, h => visits_v l (visit_v h e)

theorem flush_v : ∀ (n : Nat) {w : W P}, HInv g n0 D w → HInv g n0 D (flush g n w)
  | 0, _, h => h
  | n + 1, w, h => by
    unfold Pkg05DerivedEffects02.flush Pkg05DerivedEffects02.round
    dsimp only
    split
    · exact visits_v _ h
    · exact flush_v n (visits_v _ h)

theorem declare_step (d : Nat) (st : St P) : Step g n0 D st (declare d st).1 := by
  have hs : Stable n0 st (declare d st).1 := ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩
  exact ⟨hs, fun hv => hv.of hs rfl rfl (fun j h => by simp only [Pkg05DerivedEffects02.declare, fset]; split <;> simp_all) (Nat.le_refl _)⟩

theorem makeD_ok (d : Nat) {st : St P} (hi : Inv g.N st) : Grows st (makeD d st) ∧ Inv g.N (makeD d st) ∧ Step g n0 D st (makeD d st) :=
  ⟨(declare_quiet d st).1, ⟨hi.sverLe, hi.dverLe, hi.depLe, hi.below, hi.seen, hi.none_iff, hi.why, hi.last, hi.prox⟩, declare_step d st⟩

theorem op_v {w : W P} (h : HInv g n0 D w) (o : Op P) : HInv g n0 D (o.run g w).1 := by
  cases o with
  | declare d =>
    obtain ⟨a, b, c⟩ := makeD_ok (g := g) (n0 := n0) (D := D) d h.inv.st
    exact h.ofSt a b c
  | handler c =>
    obtain ⟨a, b, _⟩ := prog_ok g (m := .none) c w.st h.inv.st
    exact h.ofSt a b (prog_v g c w.st h.inv.st h.sv).1
  | flush n => exact flush_v n h
  | disconnect d =>
    obtain ⟨a, b⟩ := disconnect_ok (N := g.N) d w.st h.inv.st
    refine h.ofSt a b ?_
    have hs : Stable n0 w.st (disconnect d w.st) := by
      unfold Pkg05DerivedEffects02.disconnect; split
      · exact ⟨fun _ => Nat.le_refl _, fun _ _ _ => rfl⟩
      · exact Stable.refl _ _
    refine ⟨hs, fun hv => hv.of hs ?_ ?_ (fun j hj => ?_) ?_⟩ <;> unfold Pkg05DerivedEffects02.disconnect <;> split <;>
      first | rfl | exact Nat.le_refl _ | exact hj

/-- What the initialization of a prop guarantees: it is a step of the machine that keeps the invariants. -/
structure InitOK (g : Graph P) (n0 : Nat) (D : Nat → Bool) (m : Mode) (n : Nat) (a : St P) (ra : Run P) (b : St P) (rb : Run P) : Prop where
  grows : Grows a b
  step : Step g n0 D a b
  pre : Pre g.N m n b rb

theorem exec_i {m : Mode} {n : Nat} (hn : n0 ≤ n) {st : St P} {r : Run P} (hp : Pre g.N m n st r) (hs : SV g n0 D st) (c : Code P) :
    InitOK g n0 D m n st r (exec g.N (upd g) m c st r).st (exec g.N (upd g) m c st r).run := by
  have h1 := exec_ok (fun j _ => upd_ok g j) c st r hp
  exact ⟨h1.grows, (exec_v hn (fun j _ => upd_ok g j) (fun j _ => upd_v g n0 D j) c st r hp hs).1, h1.pre hp⟩

theorem InitOK.trans {m : Mode} {n : Nat} {a b c : St P} {ra rb rc : Run P} (h1 : InitOK g n0 D m n a ra b rb)
    (h2 : InitOK g n0 D m n b rb c rc) : InitOK g n0 D m n a ra c rc :=
  ⟨h1.grows.trans h2.grows, h1.step.trans h2.step, h2.pre⟩

theorem InitOK.refl {m : Mode} {n : Nat} {a : St P} {ra : Run P} (h : Pre g.N m n a ra) : InitOK g n0 D m n a ra a ra :=
  ⟨Grows.refl a, Step.refl a, h⟩

theorem boundL_i {m : Mode} {n : Nat} (hn : n0 ≤ n) (u : P) (key : String) : ∀ (ls : List (Layer P)) (st : St P) (r : Run P),
    Pre g.N m n st r → SV g n0 D st →
    InitOK g n0 D m n st r (boundL g.N (upd g) m u key ls st r).2.1 (boundL g.N (upd g) m u key ls st r).2.2
  | [], _, _, hp, _ => .refl hp
  | .static ds :: ls, st, r, hp, hs => by
    unfold boundL; split
    · exact .refl hp
    · exact .refl hp
    · exact boundL_i hn u key ls st r hp hs
  | .spread look :: ls, st, r, hp, hs => by
    unfold boundL
    have h1 := exec_i hn hp hs (look key)
    dsimp only
    split
    · exact h1
    · split
      · exact h1.trans (boundL_i hn u key ls _ _ h1.pre (h1.step.2 hs))
      · exact h1

theorem isBound_i {m : Mode} {n : Nat} (hn : n0 ≤ n) (u : P) (O : PropsObj P) (key : String) {st : St P} {r : Run P}
    (hp : Pre g.N m n st r) (hs : SV g n0 D st) :
    InitOK g n0 D m n st r (isBound g.N (upd g) m u O key st r).2.1 (isBound g.N (upd g) m u O key st r).2.2 := by
  cases O with
  | layers ls => exact boundL_i hn u key _ st r hp hs
  | proxy cell => exact exec_i hn hp hs _

theorem makeD_i {m : Mode} {n : Nat} (d : Nat) {st : St P} {r : Run P} (hp : Pre g.N m n st r) :
    InitOK g n0 D m n st r (makeD d st) r := by
  obtain ⟨a, b, c⟩ := makeD_ok (g := g) (n0 := n0) (D := D) d hp.inv
  exact ⟨a, c, b, hp.recs.mono a, Nat.le_trans hp.src a.nsrc, hp.own⟩

theorem makeLocal_i {m : Mode} {n : Nat} (R : Ref P) (b : Bool) {st : St P} {r : Run P} (hp : Pre g.N m n st r) :
    InitOK g n0 D m n st r (makeLocal R b st) r := by
  unfold makeLocal; split
  · split
    · exact makeD_i _ hp
    · exact .refl hp
  · exact .refl hp

theorem throwErr_i {m : Mode} {n : Nat} (kind : String) {st : St P} {r : Run P} (hp : Pre g.N m n st r) :
    InitOK g n0 D m n st r (throwErr kind st r).st r := by
  have h := throwErr_ok hp kind
  exact ⟨h.grows, Step.throwErr kind st r, h.pre hp⟩

theorem initRest_i {m : Mode} {n : Nat} (hn : n0 ≤ n) (u : P) (R : Ref P) (written setter : Bool) {st : St P} {r : Run P}
    (hp : Pre g.N m n st r) (hs : SV g n0 D st) :
    let o := (initRest g.N (upd g) m u R written setter st r).out
    InitOK g n0 D m n st r o.st o.run := by
  have h1 := exec_i hn hp hs (R.get u)
  unfold initRest
  dsimp only
  split
  · exact h1
  · split
    · have h2 := h1.trans (exec_i hn h1.pre (h1.step.2 hs) (fallbackRead R))
      split
      · exact h2
      · split
        · exact h2.trans (throwErr_i _ h2.pre)
        · exact h2.trans (makeLocal_i R _ h2.pre)
    · exact h1.trans (makeLocal_i R _ h1.pre)

theorem initProp_i {m : Mode} {n : Nat} (hn : n0 ≤ n) (u : P) (R : Ref P) (written : Bool) {st : St P} {r : Run P}
    (hp : Pre g.N m n st r) (hs : SV g n0 D st) :
    let o := (initProp g.N (upd g) m u R written st r).out
    InitOK g n0 D m n st r o.st o.run := by
  have h1 := makeD_i (g := g) (n0 := n0) (D := D) R.fd hp
  have h2 : InitOK g n0 D m n st r (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.1 (boundOf g.N (upd g) m u R (makeD R.fd st) r).2.2 := by
    unfold boundOf; split
    · exact h1.trans (isBound_i hn u R.props R.key h1.pre (h1.step.2 hs))
    · exact h1
  unfold initProp
  dsimp only
  split
  · exact h2
  · exact h2.trans (initRest_i hn u R written _ h2.pre (h2.step.2 hs))

theorem init_v {w : W P} (h : HInv g n0 D w) (u : P) (R : Ref P) (written : Bool) (m : Mode) :
    let s := (initProp g.N (upd g) m u R written w.st {}).out.st
    HInv g n0 D { w with st := s } ∧ Later w { w with st := s } := by
  have h1 := initProp_i h.sv.n u R written (Pre.start m h.inv.st (Nat.le_refl _)) h.sv
  exact ⟨h.ofSt h1.grows h1.pre.inv h1.step, (Later.ofSt h.inv h1.grows h1.pre.inv).2⟩

theorem hop_v {w : W P} (h : HInv g n0 D w) (u : P) (o : HOp P) : HInv g n0 D (o.run g u w) ∧ Later w (o.run g u w) := by
  cases o with
  | op o => exact ⟨op_v h o, (op_ok g o h.inv).2⟩
  | init R written => exact init_v h u R written .effect

/-- **Every operation of a history keeps the invariants**, and the state after a history is a later state. -/
theorem runH_v (u : P) : ∀ (hs : List (HOp P)) {w : W P}, HInv g n0 D w → HInv g n0 D (runH g u w hs) ∧ Later w (runH g u w hs)
  | [], w, h => ⟨h, Later.refl w⟩
  | o :: hs, w, h => by
    obtain ⟨a, b⟩ := hop_v h u o
    obtain ⟨c, d⟩ := runH_v u hs a
    exact ⟨c, b.trans d⟩

theorem start_hinv (g : Graph P) (vals : List (JV P)) (D : Nat → Bool) : HInv g vals.length D (start vals D) := by
  have h := init_winv g.N vals
  have hi := h.st
  refine ⟨⟨⟨hi.sverLe, hi.dverLe, hi.depLe, hi.below, hi.seen, hi.none_iff, hi.why, hi.last, hi.prox⟩, fun _ _ h => absurd h List.not_mem_nil⟩,
    ⟨Nat.le_refl _, fun _ h => h, fun _ _ h => absurd h List.not_mem_nil, fun _ _ _ _ _ h => by cases h⟩, fun _ _ h => absurd h List.not_mem_nil⟩

/-- The states of the histories: those reached from a start with `n0` sources and the deriveds of `D`. -/
def Reach (g : Graph P) (u : P) (n0 : Nat) (D : Nat → Bool) (w : W P) : Prop :=
  ∃ vals hs, vals.length = n0 ∧ w = runH g u (start vals D) hs

theorem Reach.hinv {u : P} {w : W P} (h : Reach g u n0 D w) : HInv g n0 D w := by
  obtain ⟨vals, hs, rfl, rfl⟩ := h
  exact (runH_v u hs (start_hinv g vals D)).1

theorem Reach.run {u : P} {w : W P} (h : Reach g u n0 D w) (hs : List (HOp P)) : Reach g u n0 D (runH g u w hs) := by
  obtain ⟨vals, hs', h1, rfl⟩ := h
  exact ⟨vals, hs' ++ hs, h1, by simp [runH]⟩

end SvelteReactivity.Pkg06Props04
