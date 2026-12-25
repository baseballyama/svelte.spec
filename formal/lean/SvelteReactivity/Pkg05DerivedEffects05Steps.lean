/-
  Annex D.1, package 05-derived-effects-05: what the operations and evaluations of the machine of
  `Pkg05DerivedEffects05Machine.lean` guarantee.

  * `Grows a b`: every step from a state `a` to a later state `b`. Versions only grow and identify values, the
    function of a derived never changes after its creation, and a derived is evaluated only if it had no value
    or one of its recorded dependencies has a newer version in `b`;
  * `Eval k a b`: the evaluations of deriveds below `k`: they write no state variable, change no up-to-date
    derived, and evaluate each derived at most once;
  * `Poss o R c r`: `r` is a completion that the program `c` can have when `o` answers its tracked reads, all of
    which are in `R`; nothing is assumed about the host state and the untracked reads;
  * `Inv`: the invariant, with the consistency of values: a derived that holds no assigned value holds a
    possible completion of its function on the values of its recorded dependencies.

  Clause references: sec-isdirty, sec-updatederived, sec-executederived, sec-commitdependencies,
  sec-setderivedvalue, sec-assignderived.
-/
import SvelteReactivity.Pkg05DerivedEffects05Machine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-! ### The possible completions of a program -/

/-- `r` is a possible completion of `c` when `o` answers its tracked reads (of signals in `R`), whatever the host
  state, the untracked reads and the other operations answer. -/
def Poss (o : Sig → Cmp) (R : Sig → Prop) : Code → Cmp → Prop
  | .ret v, r => r = .ok v
  | .throw x, r => r = .error x
  | .peek k, r => ∃ h, Poss o R (k h) r
  | .poke _ c, r => Poss o R c r
  | .get true s k, r => R s ∧ Poss o R (k (o s)) r
  | .get false _ k, r => ∃ a, Poss o R (k a) r
  | .set _ _ k, r => ∃ a, Poss o R (k a) r
  | .assign _ _ k, r => ∃ a, Poss o R (k a) r
  | .mkSrc _ _ k, r => ∃ a, Poss o R (k a) r
  | .mkDer _ _ _ k, r => ∃ a, Poss o R (k a) r

/-- The program has a tracked read of `s` on some path. -/
def Mentions : Code → Sig → Prop
  | .ret _, _ => False
  | .throw _, _ => False
  | .peek k, s => ∃ h, Mentions (k h) s
  | .poke _ c, s => Mentions c s
  | .get t s' k, s => (t = true ∧ s = s') ∨ ∃ a, Mentions (k a) s
  | .set _ _ k, s => ∃ a, Mentions (k a) s
  | .assign _ _ k, s => ∃ a, Mentions (k a) s
  | .mkSrc _ _ k, s => ∃ a, Mentions (k a) s
  | .mkDer _ _ _ k, s => ∃ a, Mentions (k a) s

theorem Poss.mono {o o' : Sig → Cmp} {R R' : Sig → Prop} (h : ∀ s, R s → R' s ∧ o' s = o s) :
    ∀ (c : Code) (r : Cmp), Poss o R c r → Poss o' R' c r
  | .ret _, _, hc => hc
  | .throw _, _, hc => hc
  | .peek k, r, ⟨x, hc⟩ => ⟨x, Poss.mono h (k x) r hc⟩
  | .poke _ c, r, hc => Poss.mono h c r hc
  | .get true s k, r, ⟨hs, hc⟩ => ⟨(h s hs).1, by rw [(h s hs).2]; exact Poss.mono h _ r hc⟩
  | .get false _ k, r, ⟨x, hc⟩ => ⟨x, Poss.mono h (k x) r hc⟩
  | .set _ _ k, r, ⟨x, hc⟩ => ⟨x, Poss.mono h (k x) r hc⟩
  | .assign _ _ k, r, ⟨x, hc⟩ => ⟨x, Poss.mono h (k x) r hc⟩
  | .mkSrc _ _ k, r, ⟨x, hc⟩ => ⟨x, Poss.mono h (k x) r hc⟩
  | .mkDer _ _ _ k, r, ⟨x, hc⟩ => ⟨x, Poss.mono h (k x) r hc⟩

/-- The completions of a sequence. -/
theorem Poss.bind {o : Sig → Cmp} {R : Sig → Prop} {f : Cmp → Code} {r : Cmp} : ∀ (c : Code),
    Poss o R (c.bind f) r → ∃ x, Poss o R c x ∧ Poss o R (f x) r
  | .ret v, h => ⟨.ok v, rfl, h⟩
  | .throw x, h => ⟨.error x, rfl, h⟩
  | .peek k, ⟨x, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k x) h; exact ⟨y, ⟨x, h1⟩, h2⟩
  | .poke _ c, h => Poss.bind c h
  | .get true s k, ⟨hs, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k (o s)) h; exact ⟨y, ⟨hs, h1⟩, h2⟩
  | .get false _ k, ⟨x, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k x) h; exact ⟨y, ⟨x, h1⟩, h2⟩
  | .set _ _ k, ⟨x, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k x) h; exact ⟨y, ⟨x, h1⟩, h2⟩
  | .assign _ _ k, ⟨x, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k x) h; exact ⟨y, ⟨x, h1⟩, h2⟩
  | .mkSrc _ _ k, ⟨x, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k x) h; exact ⟨y, ⟨x, h1⟩, h2⟩
  | .mkDer _ _ _ k, ⟨x, h⟩ => by obtain ⟨y, h1, h2⟩ := Poss.bind (k x) h; exact ⟨y, ⟨x, h1⟩, h2⟩

/-! ### Relations between states -/

/-- Derived `m` was not evaluated between `a` and `b`, and if it was not assigned it is the same. -/
structure Kept (m : Nat) (a b : St) : Prop where
  runs : b.d.runs m = a.d.runs m
  deps : b.d.deps m = a.d.deps m
  some : b.d.dval m = none → a.d.dval m = none
  val : b.asn m = a.asn m → b.d.dval m = a.d.dval m ∧ b.d.asg m = a.d.asg m ∧ b.d.dver m = a.d.dver m

/-- Derived `m` was evaluated between `a` and `b`, for a reason (sec-isdirty). -/
structure Reran (m : Nat) (a b : St) : Prop where
  runs : a.d.runs m < b.d.runs m
  why : a.d.dval m = none ∨ ∃ e ∈ a.d.deps m, e.ver < b.d.curVer e.sig
  asg : b.asn m = a.asn m → b.d.asg m = false

/-- Every step of the machine, from any state to any later one. -/
structure Grows (a b : St) : Prop where
  ver : ∀ s, a.d.curVer s ≤ b.d.curVer s
  val : ∀ s, b.d.curVer s = a.d.curVer s → b.d.cur s = a.d.cur s
  rd : ∀ j, a.rd j ≤ b.rd j
  asn : ∀ j, a.asn j ≤ b.asn j
  fn : ∀ j, a.made j = true ∨ 0 < a.d.runs j → b.made j = a.made j ∧ b.fn j = a.fn j ∧ b.lets j = a.lets j
  force : b.d.force = a.d.force
  bad : a.bad = true → b.bad = true
  der : ∀ m, Kept m a b ∨ Reran m a b

theorem Kept.refl (m : Nat) (a : St) : Kept m a a := ⟨rfl, rfl, id, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem Grows.refl (a : St) : Grows a a :=
  ⟨fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, id,
   fun m => .inl (Kept.refl m a)⟩

theorem Grows.runs_le {a b : St} (h : Grows a b) (m : Nat) : a.d.runs m ≤ b.d.runs m := by
  rcases h.der m with h | h
  · rw [h.runs]; exact Nat.le_refl _
  · exact Nat.le_of_lt h.runs

theorem Grows.trans {a b c : St} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  refine ⟨fun s => Nat.le_trans (h1.ver s) (h2.ver s), fun s h => ?_, fun j => Nat.le_trans (h1.rd j) (h2.rd j),
    fun j => Nat.le_trans (h1.asn j) (h2.asn j), fun j h => ?_, h2.force.trans h1.force, fun h => h2.bad (h1.bad h), fun m => ?_⟩
  · have x := h1.ver s; have y := h2.ver s
    exact (h2.val s (by omega)).trans (h1.val s (by omega))
  · obtain ⟨x, y, z⟩ := h1.fn j h
    have h' : b.made j = true ∨ 0 < b.d.runs j := by
      rcases h with h | h
      · exact .inl (x.trans h)
      · exact .inr (Nat.lt_of_lt_of_le h (h1.runs_le j))
    obtain ⟨x', y', z'⟩ := h2.fn j h'
    exact ⟨x'.trans x, y'.trans y, z'.trans z⟩
  · have a1 := h1.asn m; have a2 := h2.asn m
    rcases h1.der m with k1 | r1
    · rcases h2.der m with k2 | r2
      · refine .inl ⟨k2.runs.trans k1.runs, k2.deps.trans k1.deps, fun h => k1.some (k2.some h), fun h => ?_⟩
        have e1 := k1.val (by omega); have e2 := k2.val (by omega)
        exact ⟨e2.1.trans e1.1, e2.2.1.trans e1.2.1, e2.2.2.trans e1.2.2⟩
      · refine .inr ⟨by rw [← k1.runs]; exact r2.runs, ?_, fun h => r2.asg (by omega)⟩
        rcases r2.why with h | ⟨e, he, hv⟩
        · exact .inl (k1.some h)
        · exact .inr ⟨e, k1.deps ▸ he, hv⟩
    · refine .inr ⟨Nat.lt_of_lt_of_le r1.runs (h2.runs_le m), ?_, fun h => ?_⟩
      · rcases r1.why with h | ⟨e, he, hv⟩
        · exact .inl h
        · exact .inr ⟨e, he, Nat.lt_of_lt_of_le hv (h2.ver _)⟩
      · rcases h2.der m with k2 | r2
        · rw [(k2.val (by omega)).2.1]; exact r1.asg (by omega)
        · exact r2.asg (by omega)

/-- A derived is the same in two states. -/
structure Eq1 (m : Nat) (a b : St) : Prop where
  runs : b.d.runs m = a.d.runs m
  deps : b.d.deps m = a.d.deps m
  dval : b.d.dval m = a.d.dval m
  dver : b.d.dver m = a.d.dver m
  asg : b.d.asg m = a.d.asg m

theorem Eq1.refl (m : Nat) (a : St) : Eq1 m a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Eq1.trans {m : Nat} {a b c : St} (h1 : Eq1 m a b) (h2 : Eq1 m b c) : Eq1 m a c :=
  ⟨h2.runs.trans h1.runs, h2.deps.trans h1.deps, h2.dval.trans h1.dval, h2.dver.trans h1.dver, h2.asg.trans h1.asg⟩

theorem Eq1.kept {m : Nat} {a b : St} (h : Eq1 m a b) : Kept m a b :=
  ⟨h.runs, h.deps, fun x => h.dval ▸ x, fun _ => ⟨h.dval, h.asg, h.dver⟩⟩

/-- The evaluations of deriveds below `k`: no state variable is written, nothing is created or assigned, the
  deriveds from `k` on are the same, and every derived is the same, or was evaluated exactly once and is up to
  date. -/
structure Eval (k : Nat) (a b : St) : Prop extends Grows a b where
  sver : b.d.sver = a.d.sver
  sval : b.d.sval = a.d.sval
  asnE : b.asn = a.asn
  fnE : b.fn = a.fn
  madeE : b.made = a.made
  letsE : b.lets = a.lets
  above : ∀ m, k ≤ m → Eq1 m a b
  once : ∀ m, Eq1 m a b ∨ (b.d.runs m = a.d.runs m + 1 ∧ XM.fresh b.d (.der m))

theorem Eval.refl (k : Nat) (a : St) : Eval k a a :=
  ⟨Grows.refl a, rfl, rfl, rfl, rfl, rfl, rfl, fun m _ => Eq1.refl m a, fun m => .inl (Eq1.refl m a)⟩

theorem Eval.weaken {k k' : Nat} {a b : St} (h : Eval k a b) (hk : k ≤ k') : Eval k' a b :=
  { h with above := fun m hm => h.above m (Nat.le_trans hk hm) }

theorem fresh_src (d : XM.DS Val Val Unit) (i : Nat) : XM.fresh d (.src i) := by rw [XM.fresh]; trivial

/-- **The frame of an evaluation.** An up-to-date derived is the same after the evaluation of other deriveds, and
  is up to date. -/
theorem fresh_frame {k : Nat} {a b : St} (h : Eval k a b) : ∀ (m : Nat), XM.fresh a.d (.der m) →
    Eq1 m a b ∧ XM.fresh b.d (.der m)
  | m, hf => by
    have hf' := hf
    rw [XM.fresh_der] at hf'
    obtain ⟨h1, h2, h3⟩ := hf'
    have hver : ∀ e ∈ a.d.deps m, b.d.curVer e.sig = e.ver := by
      intro e he
      obtain ⟨hv, hm⟩ := h3 e he
      cases hs : e.sig with
      | src i => rw [hs] at hv; simp only [XM.DS.curVer] at hv ⊢; rw [h.sver]; exact hv
      | der j =>
        obtain ⟨hlt, hj⟩ := hm j hs
        have := (fresh_frame h j hj).1.dver
        rw [hs] at hv; simp only [XM.DS.curVer] at hv ⊢; rw [this]; exact hv
    have hE : Eq1 m a b := by
      rcases h.der m with hk | hr
      · have := hk.val (by rw [h.asnE])
        exact ⟨hk.runs, hk.deps, this.1, this.2.2, this.2.1⟩
      · exfalso
        rcases hr.why with hw | ⟨e, he, hw⟩
        · rw [hw] at h1; cases h1
        · have := hver e he; omega
    refine ⟨hE, ?_⟩
    rw [XM.fresh_der]
    refine ⟨by rw [hE.dval]; exact h1, by rw [h.force]; exact h2, fun e he => ?_⟩
    rw [hE.deps] at he
    refine ⟨hver e he, fun j hs => ?_⟩
    obtain ⟨hlt, hj⟩ := (h3 e he).2 j hs
    exact ⟨hlt, (fresh_frame h j hj).2⟩
termination_by m => m

theorem Eval.trans {k : Nat} {a b c : St} (h1 : Eval k a b) (h2 : Eval k b c) : Eval k a c := by
  refine ⟨h1.toGrows.trans h2.toGrows, h2.sver.trans h1.sver, h2.sval.trans h1.sval, h2.asnE.trans h1.asnE,
    h2.fnE.trans h1.fnE, h2.madeE.trans h1.madeE, h2.letsE.trans h1.letsE,
    fun m hm => (h1.above m hm).trans (h2.above m hm), fun m => ?_⟩
  rcases h1.once m with e1 | ⟨r1, f1⟩
  · rcases h2.once m with e2 | ⟨r2, f2⟩
    · exact .inl (e1.trans e2)
    · exact .inr ⟨by rw [r2, e1.runs], f2⟩
  · obtain ⟨e2, f2⟩ := fresh_frame h2 m f1
    exact .inr ⟨by rw [e2.runs, r1], f2⟩

theorem fresh_sig {k : Nat} {a b : St} (h : Eval k a b) {s : Sig} (hf : XM.fresh a.d s) :
    XM.fresh b.d s ∧ b.d.curVer s = a.d.curVer s ∧ b.d.cur s = a.d.cur s := by
  have hv : XM.fresh b.d s ∧ b.d.curVer s = a.d.curVer s := by
    cases s with
    | src i => exact ⟨fresh_src _ _, by simp only [XM.DS.curVer]; rw [h.sver]⟩
    | der m => have := fresh_frame h m hf; exact ⟨this.2, this.1.dver⟩
  exact ⟨hv.1, hv.2, h.val s hv.2⟩

/-- A step that changes only the host state and the counters of reads. -/
theorem quiet_eval {a b : St} (k : Nat) (h1 : b.d = a.d) (h2 : b.fn = a.fn) (h3 : b.made = a.made) (h4 : b.lets = a.lets)
    (h5 : b.asn = a.asn) (h6 : ∀ j, a.rd j ≤ b.rd j) (h7 : a.bad = true → b.bad = true) : Eval k a b := by
  have e : ∀ m, Eq1 m a b := fun m => ⟨by rw [h1], by rw [h1], by rw [h1], by rw [h1], by rw [h1]⟩
  exact ⟨⟨fun s => by rw [h1]; exact Nat.le_refl _, fun s _ => by rw [h1], h6, fun j => by rw [h5]; exact Nat.le_refl _,
    fun j _ => ⟨by rw [h3], by rw [h2], by rw [h4]⟩, by rw [h1], h7, fun m => .inl (e m).kept⟩, by rw [h1], by rw [h1], h5, h2, h3, h4,
    fun m _ => e m, fun m => .inl (e m)⟩

/-! ### The invariant -/

/-- A record of a read is not newer than the signal, and it has the value of the signal if it has its version. -/
def DepOK (d : XM.DS Val Val Unit) (e : Dep Cmp) : Prop :=
  e.ver ≤ d.curVer e.sig ∧ (d.curVer e.sig = e.ver → d.cur e.sig = e.val)

theorem DepOK.mono {a b : St} (h : Grows a b) {e : Dep Cmp} (he : DepOK a.d e) : DepOK b.d e := by
  have h1 := h.ver e.sig
  have h2 := he.1
  exact ⟨Nat.le_trans he.1 h1, fun hv => (h.val _ (by omega)).trans (he.2 (by omega))⟩

/-- The signal is one of the records. -/
def In (l : List (Dep Cmp)) (s : Sig) : Prop := ∃ e ∈ l, e.sig = s

/-- The invariant of the machine:
  * versions are at most WriteVersion, and records are `DepOK`; a derived depends on deriveds with a smaller
    number that were read;
  * a derived has no value exactly if it was never evaluated, and it was read or assigned before;
  * only a derived that can be assigned holds an assigned value;
  * `val`, the consistency of values: if the numbering is topological (`bad`), the value of a derived that holds
    no assigned value is a possible completion of its function on the recorded values of its dependencies. -/
structure Inv (st : St) : Prop where
  sverLe : ∀ i, st.d.sver i ≤ st.d.wv
  dverLe : ∀ j, st.d.dver j ≤ st.d.wv
  dep : ∀ j, ∀ e ∈ st.d.deps j, DepOK st.d e
  below : ∀ j, ∀ e ∈ st.d.deps j, ∀ m, e.sig = .der m → m < j
  seen : ∀ j, ∀ e ∈ st.d.deps j, ∀ m, e.sig = .der m → 0 < st.rd m
  noneIff : ∀ j, st.d.dval j = none ↔ st.d.runs j = 0
  why : ∀ j, 0 < st.d.runs j → 0 < st.rd j ∨ 0 < st.asn j
  force : ∀ j, st.d.force j = false
  asg : ∀ j, st.d.asg j = true → st.lets j = true ∧ 0 < st.d.runs j
  ment : ∀ j, ∀ e ∈ st.d.deps j, Mentions (st.fn j) e.sig
  zero : ∀ j, st.d.runs j = 0 → st.d.deps j = []
  val : ∀ j r, st.d.dval j = some r → st.d.asg j = false → st.bad = false →
    Poss (XM.oracleR (st.d.deps j)) (In (st.d.deps j)) (st.fn j) r

theorem init_inv : Inv St.init := by
  refine ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, ?_, ?_, ?_, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, ?_, fun _ => rfl, ?_, ?_,
    fun _ _ => rfl, ?_⟩ <;> intro j <;> simp [St.init, XM.DS.init]

/-- A step that leaves the graph as it is keeps the invariant. -/
theorem Inv.quiet {a b : St} (hi : Inv a) (h1 : b.d = a.d) (h2 : b.fn = a.fn) (h4 : b.lets = a.lets)
    (h5 : ∀ j, a.asn j ≤ b.asn j) (h6 : ∀ j, a.rd j ≤ b.rd j) (h7 : a.bad = true → b.bad = true) : Inv b := by
  refine ⟨h1 ▸ hi.sverLe, h1 ▸ hi.dverLe, h1 ▸ hi.dep, h1 ▸ hi.below, fun j e he m hm => ?_, h1 ▸ hi.noneIff, fun j hj => ?_,
    h1 ▸ hi.force, h1 ▸ h4 ▸ hi.asg, h1 ▸ h2 ▸ hi.ment, h1 ▸ hi.zero, fun j r hr ha hb => ?_⟩
  · rw [h1] at he; exact Nat.lt_of_lt_of_le (hi.seen j e he m hm) (h6 m)
  · rw [h1] at hj
    rcases hi.why j hj with h | h
    · exact .inl (Nat.lt_of_lt_of_le h (h6 j))
    · exact .inr (Nat.lt_of_lt_of_le h (h5 j))
  · rw [h1] at hr ha ⊢; rw [h2]
    exact hi.val j r hr ha (by cases h : a.bad with | false => rfl | true => rw [h7 h] at hb; cases hb)

theorem oracleR_mem {l : List (Dep Cmp)} {d : XM.DS Val Val Unit} (h : ∀ e ∈ l, d.cur e.sig = e.val) {s : Sig} (hs : In l s) :
    d.cur s = XM.oracleR l s := by
  obtain ⟨e, he, rfl⟩ := hs
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem he)
  obtain ⟨e', he', hs', hv'⟩ := lookup_mem hv
  rw [XM.oracleR, hv, Option.getD_some, ← hv', ← h e' he', hs']

/-- **Consistency of an up-to-date derived** (sec-evaluatederived): if it holds no assigned value, its value is a
  possible completion of its function on the current values of the signals, and every signal that this
  completion reads is up to date. -/
theorem consistent {st : St} (hi : Inv st) {j : Nat} (hf : XM.fresh st.d (.der j)) (ha : st.d.asg j = false)
    (hr : st.bad = false) :
    ∃ r, st.d.dval j = some r ∧ Poss st.d.cur (fun s => In (st.d.deps j) s ∧ XM.fresh st.d s) (st.fn j) r := by
  rw [XM.fresh_der] at hf
  obtain ⟨h1, _, h3⟩ := hf
  obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.mp h1
  have key : ∀ s, In (st.d.deps j) s → XM.fresh st.d s := by
    rintro s ⟨e, he, rfl⟩
    cases hsig : e.sig with
    | src i => exact fresh_src _ _
    | der m => exact ((h3 e he).2 m hsig).2
  exact ⟨r, hr', (hi.val j r hr' ha hr).mono (fun s hs =>
    ⟨⟨hs, key s hs⟩, oracleR_mem (fun e he => (hi.dep j e he).2 (h3 e he).1) hs⟩)⟩

end SvelteReactivity.Pkg05DerivedEffects05
