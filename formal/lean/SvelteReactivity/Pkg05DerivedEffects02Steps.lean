/-
  Annex D.1, package 05-derived-effects-02: what an operation, an evaluation, a flush and a history of
  the machine of `Pkg05DerivedEffects02Machine.lean` change.

  * `Grows a b`: every step from a state `a` to a later state `b`. Versions only grow; a derived either
    keeps its evaluation count and its dependencies, or it was evaluated, and then it had no value, was
    disconnected with an abort signal, or **one of its recorded dependencies has a newer version in
    `b`**. The relation is transitive, so it holds for whole histories.
  * `Eval k n a b`: the evaluations of deriveds with a number below `k`. They change no version of a
    source, no value of a source below `n` (those that existed), and no up-to-date derived.
  * `Inv`: recorded versions are not newer than the current ones.

  Clause references: sec-isdirty, sec-updatederived, sec-executederived, sec-commitdependencies,
  sec-setderivedvalue, sec-assignderived, sec-internalset, sec-checkmutation, sec-flushbatch.
-/
import SvelteReactivity.Pkg05DerivedEffects02Machine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-! ### Relations -/

/-- Derived `m` was not evaluated between `a` and `b`: its dependencies are the same, it is `dirty` only if
  it was or its signal was aborted by a disconnection, its value and its assigned-value mark change only
  with its version, and its version only by an assignment. -/
structure Kept (m : Nat) (a b : St P) : Prop where
  runs : b.d.runs m = a.d.runs m
  deps : b.d.deps m = a.d.deps m
  last : b.last m = a.last m
  some : b.d.dval m = none → a.d.dval m = none
  force : b.d.force m = true → a.d.force m = true ∨ a.cuts m < b.cuts m
  val : b.d.dver m = a.d.dver m → b.d.dval m = a.d.dval m ∧ b.d.asg m = a.d.asg m
  ver : b.asn m = a.asn m → b.d.dver m = a.d.dver m

/-- Derived `m` was evaluated between `a` and `b`, for a reason: it had no value, it was `dirty`, its signal was
  aborted by a disconnection, or a recorded dependency has a newer version in `b`. Without an assignment in
  between, it does not hold an assigned value in `b`. -/
structure Reran (m : Nat) (a b : St P) : Prop where
  runs : a.d.runs m < b.d.runs m
  why : a.d.dval m = none ∨ a.d.force m = true ∨ a.cuts m < b.cuts m ∨
    ∃ e ∈ a.d.deps m, e.ver < b.d.curVer e.sig
  asg : b.asn m = a.asn m → b.d.asg m = false

/-- An object that existed keeps its kind; a state proxy keeps its sources. -/
def SameKind : Obj P → Obj P → Prop
  | .plain _, .plain _ => True
  | .plain _, _ => False
  | x, y => y = x

theorem SameKind.refl (x : Obj P) : SameKind x x := by cases x <;> simp [SameKind]

theorem SameKind.trans {x y z : Obj P} (h1 : SameKind x y) (h2 : SameKind y z) : SameKind x z := by
  cases x <;> cases y <;> cases z <;> simp_all [SameKind]

/-- The heap only grows, and objects keep their kinds. -/
def HeapLe (a b : List (Obj P)) : Prop :=
  ∀ (i : Nat) (x : Obj P), a[i]? = some x → ∃ y : Obj P, b[i]? = some y ∧ SameKind x y

theorem HeapLe.refl (a : List (Obj P)) : HeapLe a a := fun _ x h => ⟨x, h, SameKind.refl x⟩

theorem HeapLe.trans {a b c : List (Obj P)} (h1 : HeapLe a b) (h2 : HeapLe b c) : HeapLe a c := by
  intro i x hx
  obtain ⟨y, hy, k1⟩ := h1 i x hx
  obtain ⟨z, hz, k2⟩ := h2 i y hy
  exact ⟨z, hz, k1.trans k2⟩

theorem HeapLe.append (a t : List (Obj P)) : HeapLe a (a ++ t) := by
  intro i x hx
  refine ⟨x, ?_, SameKind.refl x⟩
  have := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.getElem?_append_left this]; exact hx

theorem HeapLe.setPlain (a : List (Obj P)) (i : Nat) (ps qs : List (String × JV P))
    (h : a[i]? = some (.plain ps)) : HeapLe a (a.set i (.plain qs)) := by
  intro j x hx
  by_cases hj : i = j
  · subst hj
    rw [h] at hx; cases hx
    refine ⟨.plain qs, ?_, trivial⟩
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [List.getElem?_set, this]
  · exact ⟨x, by rw [List.getElem?_set_ne hj]; exact hx, SameKind.refl x⟩

/-- Every step of the machine, from any state to any later one. -/
structure Grows (a b : St P) : Prop where
  ver : ∀ s, a.d.curVer s ≤ b.d.curVer s
  rd : ∀ j, a.rd j ≤ b.rd j
  asn : ∀ j, a.asn j ≤ b.asn j
  cuts : ∀ j, a.cuts j ≤ b.cuts j
  made : ∀ j, a.made j = true → b.made j = true
  nsrc : a.nsrc ≤ b.nsrc
  heap : HeapLe a.heap b.heap
  der : ∀ m, Kept m a b ∨ Reran m a b

theorem Kept.refl (m : Nat) (a : St P) : Kept m a a :=
  ⟨rfl, rfl, rfl, id, .inl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem Grows.refl (a : St P) : Grows a a :=
  ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
   fun _ h => h, Nat.le_refl _, HeapLe.refl _, fun m => .inl (Kept.refl m a)⟩

theorem Grows.trans {a b c : St P} (h1 : Grows a b) (h2 : Grows b c) : Grows a c := by
  refine ⟨fun s => Nat.le_trans (h1.ver s) (h2.ver s), fun s => Nat.le_trans (h1.rd s) (h2.rd s),
    fun s => Nat.le_trans (h1.asn s) (h2.asn s), fun s => Nat.le_trans (h1.cuts s) (h2.cuts s),
    fun j h => h2.made j (h1.made j h), Nat.le_trans h1.nsrc h2.nsrc, h1.heap.trans h2.heap, fun m => ?_⟩
  have v1 := h1.ver (.der m); have v2 := h2.ver (.der m)
  have c1 := h1.cuts m; have c2 := h2.cuts m
  have s1 := h1.asn m; have s2 := h2.asn m
  simp only [XM.DS.curVer] at v1 v2
  rcases h1.der m with k1 | r1
  · rcases h2.der m with k2 | r2
    · refine .inl ⟨k2.runs.trans k1.runs, k2.deps.trans k1.deps, k2.last.trans k1.last, fun h => k1.some (k2.some h),
        fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases k2.force h with h | h
        · rcases k1.force h with h | h
          · exact .inl h
          · exact .inr (by omega)
        · exact .inr (by omega)
      · have e1 := k1.val (by omega)
        have e2 := k2.val (by omega)
        exact ⟨e2.1.trans e1.1, e2.2.trans e1.2⟩
      · exact (k2.ver (by omega)).trans (k1.ver (by omega))
    · refine .inr ⟨by rw [← k1.runs]; exact r2.runs, ?_, fun h => r2.asg (by omega)⟩
      rcases r2.why with h | h | h | ⟨e, he, hv⟩
      · exact .inl (k1.some h)
      · rcases k1.force h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl (by omega)))
      · exact .inr (.inr (.inl (by omega)))
      · exact .inr (.inr (.inr ⟨e, k1.deps ▸ he, hv⟩))
  · refine .inr ⟨?_, ?_, fun h => ?_⟩
    rotate_right
    · rcases h2.der m with k2 | r2
      · rw [(k2.val (k2.ver (by omega))).2]; exact r1.asg (by omega)
      · exact r2.asg (by omega)
    · rcases h2.der m with k2 | r2
      · rw [k2.runs]; exact r1.runs
      · exact Nat.lt_trans r1.runs r2.runs
    · rcases r1.why with h | h | h | ⟨e, he, hv⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (by omega)))
      · exact .inr (.inr (.inr ⟨e, he, Nat.lt_of_lt_of_le hv (h2.ver _)⟩))

/-- A derived is the same in two states. -/
structure Eq1 (m : Nat) (a b : St P) : Prop where
  runs : b.d.runs m = a.d.runs m
  deps : b.d.deps m = a.d.deps m
  last : b.last m = a.last m
  dval : b.d.dval m = a.d.dval m
  dver : b.d.dver m = a.d.dver m
  force : b.d.force m = a.d.force m
  asg : b.d.asg m = a.d.asg m

theorem Eq1.refl (m : Nat) (a : St P) : Eq1 m a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Eq1.trans {m : Nat} {a b c : St P} (h1 : Eq1 m a b) (h2 : Eq1 m b c) : Eq1 m a c :=
  ⟨h2.runs.trans h1.runs, h2.deps.trans h1.deps, h2.last.trans h1.last, h2.dval.trans h1.dval,
   h2.dver.trans h1.dver, h2.force.trans h1.force, h2.asg.trans h1.asg⟩

theorem Eq1.kept {m : Nat} {a b : St P} (h : Eq1 m a b) : Kept m a b :=
  ⟨h.runs, h.deps, h.last, fun x => h.dval ▸ x, fun x => .inl (h.force ▸ x), fun _ => ⟨h.dval, h.asg⟩, fun _ => h.dver⟩

/-- The evaluation of deriveds with a number below `k`, in a program that started when `n` sources existed:
  sources keep their versions, the first `n` sources their values, the deriveds from `k` on are the same,
  and so is every derived that was not evaluated (sec-executederived). -/
structure Eval (k n : Nat) (a b : St P) : Prop extends Grows a b where
  sver : b.d.sver = a.d.sver
  sval : ∀ i, i < n → b.d.sval i = a.d.sval i
  above : ∀ m, k ≤ m → Eq1 m a b
  same : ∀ m, b.d.runs m = a.d.runs m → Eq1 m a b
  cutsE : b.cuts = a.cuts
  asnE : b.asn = a.asn
  madeE : b.made = a.made

theorem Eval.refl (k n : Nat) (a : St P) : Eval k n a a :=
  ⟨Grows.refl a, rfl, fun _ _ => rfl, fun m _ => Eq1.refl m a, fun m _ => Eq1.refl m a, rfl, rfl, rfl⟩

theorem Grows.runs_le {a b : St P} (h : Grows a b) (m : Nat) : a.d.runs m ≤ b.d.runs m := by
  rcases h.der m with h | h
  · rw [h.runs]; exact Nat.le_refl _
  · exact Nat.le_of_lt h.runs

theorem Eval.trans {k n : Nat} {a b c : St P} (h1 : Eval k n a b) (h2 : Eval k n b c) : Eval k n a c := by
  refine ⟨h1.toGrows.trans h2.toGrows, h2.sver.trans h1.sver, fun i hi => (h2.sval i hi).trans (h1.sval i hi),
    fun m hm => (h1.above m hm).trans (h2.above m hm), fun m hm => ?_, h2.cutsE.trans h1.cutsE,
    h2.asnE.trans h1.asnE, h2.madeE.trans h1.madeE⟩
  have := h1.runs_le m; have := h2.runs_le m
  exact (h1.same m (by omega)).trans (h2.same m (by omega))

theorem Eval.weaken {k k' n n' : Nat} {a b : St P} (h : Eval k n a b) (hk : k ≤ k') (hn : n' ≤ n) :
    Eval k' n' a b :=
  ⟨h.toGrows, h.sver, fun i hi => h.sval i (Nat.lt_of_lt_of_le hi hn), fun m hm => h.above m (Nat.le_trans hk hm),
   h.same, h.cutsE, h.asnE, h.madeE⟩

/-! ### The invariant -/

/-- The sources of every state proxy exist: its [[Version]] and one source for each key (sec-state-proxy-records). -/
def ProxOK (st : St P) : Prop :=
  ∀ (a ver : Nat) (keys : List String), st.heap[a]? = some (.proxy ver keys) → ver + keys.length < st.nsrc

/-- The invariant of the machine: versions are at most WriteVersion, no recorded version is newer than the
  current one, a derived that is a dependency was read, a derived has a value exactly if it was
  evaluated, an evaluated derived was read or assigned, a value that was not assigned is the result of the
  last evaluation, or equal to it, and the sources of the state proxies exist. -/
structure Inv (N : Ora P) (st : St P) : Prop where
  sverLe : ∀ i, st.d.sver i ≤ st.d.wv
  dverLe : ∀ j, st.d.dver j ≤ st.d.wv
  depLe : ∀ j, ∀ e ∈ st.d.deps j, e.ver ≤ st.d.curVer e.sig
  below : ∀ j, ∀ e ∈ st.d.deps j, ∀ m, e.sig = .der m → m < j
  seen : ∀ j, ∀ e ∈ st.d.deps j, ∀ m, e.sig = .der m → 0 < st.rd m
  none_iff : ∀ j, st.d.dval j = none ↔ st.d.runs j = 0
  why : ∀ j, 0 < st.d.runs j → 0 < st.rd j ∨ 0 < st.asn j
  last : ∀ j r, st.d.dval j = some r → st.d.asg j = false →
    ∃ r', st.last j = some r' ∧ (r = r' ∨ same N (some r) r' = true)
  prox : ProxOK st

theorem init_inv (N : Ora P) (vals : List (JV P)) : Inv N (St.init vals) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [St.init, XM.DS.init, ProxOK]

/-- **The frame of an evaluation.** An up-to-date derived is the same after the evaluation of other
  deriveds, and still up to date (sec-isdirty). -/
theorem fresh_frame {k n : Nat} {a b : St P} (h : Eval k n a b) : ∀ (m : Nat), XM.fresh a.d (.der m) →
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
      · exact h.same m hk.runs
      · exfalso
        rcases hr.why with hw | hw | hw | ⟨e, he, hw⟩
        · rw [hw] at h1; cases h1
        · rw [h2] at hw; cases hw
        · rw [h.cutsE] at hw; omega
        · have := hver e he; omega
    refine ⟨hE, ?_⟩
    rw [XM.fresh_der]
    refine ⟨by rw [hE.dval]; exact h1, by rw [hE.force]; exact h2, fun e he => ?_⟩
    rw [hE.deps] at he
    refine ⟨hver e he, fun j hs => ?_⟩
    obtain ⟨hlt, hj⟩ := (h3 e he).2 j hs
    exact ⟨hlt, (fresh_frame h j hj).2⟩
termination_by m => m

theorem fresh_sig {k n : Nat} {a b : St P} (h : Eval k n a b) {s : Sig} (hf : XM.fresh a.d s) :
    XM.fresh b.d s ∧ b.d.curVer s = a.d.curVer s := by
  cases s with
  | src i => exact ⟨by rw [XM.fresh]; trivial, by simp only [XM.DS.curVer]; rw [h.sver]⟩
  | der m => have := fresh_frame h m hf; exact ⟨this.2, this.1.dver⟩

/-! ### Records of reads -/

/-- The records of any running program: no recorded version is newer than the current one, and a recorded
  derived was read. -/
def RecOK (st : St P) (l : List (Dep (Cmp P))) : Prop :=
  ∀ e ∈ l, e.ver ≤ st.d.curVer e.sig ∧ ∀ m, e.sig = .der m → 0 < st.rd m

theorem RecOK.mono {a b : St P} {l : List (Dep (Cmp P))} (h : RecOK a l) (hg : Grows a b) : RecOK b l :=
  fun e he => ⟨Nat.le_trans (h e he).1 (hg.ver _), fun m hm => Nat.lt_of_lt_of_le ((h e he).2 m hm) (hg.rd m)⟩

/-- The records of a running evaluation of derived `k`: every recorded signal is up to date and has the
  recorded version, and a recorded derived has a smaller number. -/
def RecFresh (k : Nat) (st : St P) (l : List (Dep (Cmp P))) : Prop :=
  ∀ e ∈ l, XM.fresh st.d e.sig ∧ st.d.curVer e.sig = e.ver ∧ ∀ m, e.sig = .der m → m < k

theorem RecFresh.mono {k k' n : Nat} {a b : St P} {l : List (Dep (Cmp P))} (h : RecFresh k a l)
    (hE : Eval k' n a b) : RecFresh k b l := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h e he
  have := fresh_sig hE h1
  exact ⟨this.1, this.2.trans h2, h3⟩

/-! ### Small steps -/

/-- A step that changes no version, no derived and no counter. -/
theorem Grows.of_quiet {a b : St P} (h1 : b.d.sver = a.d.sver) (h2 : b.d.dver = a.d.dver) (h3 : b.d.dval = a.d.dval)
    (h4 : b.d.runs = a.d.runs) (h5 : b.d.deps = a.d.deps) (h6 : b.last = a.last) (h7 : b.d.force = a.d.force)
    (h8 : b.d.asg = a.d.asg) (h9 : ∀ j, a.rd j ≤ b.rd j) (h10 : b.asn = a.asn) (h11 : b.cuts = a.cuts)
    (h12 : ∀ j, a.made j = true → b.made j = true) (h13 : a.nsrc ≤ b.nsrc) (h14 : HeapLe a.heap b.heap) : Grows a b := by
  refine ⟨fun s => ?_, h9, fun j => by rw [h10]; exact Nat.le_refl _, fun j => by rw [h11]; exact Nat.le_refl _, h12, h13, h14,
    fun m => .inl (Eq1.kept ⟨by rw [h4], by rw [h5], by rw [h6], by rw [h3], by rw [h2], by rw [h7], by rw [h8]⟩)⟩
  cases s <;> simp only [XM.DS.curVer] <;> first | rw [h1]; exact Nat.le_refl _ | rw [h2]; exact Nat.le_refl _

/-- A step that is quiet for the graph: it changes only the heap, the values of sources from `n` on, the
  number of sources and the reads counted. -/
structure Quiet (n : Nat) (a b : St P) : Prop where
  sver : b.d.sver = a.d.sver
  sval : ∀ i, i < n → b.d.sval i = a.d.sval i
  dver : b.d.dver = a.d.dver
  dval : b.d.dval = a.d.dval
  runs : b.d.runs = a.d.runs
  deps : b.d.deps = a.d.deps
  last : b.last = a.last
  force : b.d.force = a.d.force
  asg : b.d.asg = a.d.asg
  wv : b.d.wv = a.d.wv
  rd : ∀ j, a.rd j ≤ b.rd j
  asn : b.asn = a.asn
  cuts : b.cuts = a.cuts
  made : b.made = a.made
  nsrc : a.nsrc ≤ b.nsrc
  heap : HeapLe a.heap b.heap
  prox : ProxOK a → ProxOK b

theorem Quiet.refl (n : Nat) (a : St P) : Quiet n a a :=
  ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _, rfl, rfl, rfl,
   Nat.le_refl _, HeapLe.refl _, id⟩

theorem Quiet.trans {n : Nat} {a b c : St P} (h1 : Quiet n a b) (h2 : Quiet n b c) : Quiet n a c :=
  ⟨h2.sver.trans h1.sver, fun i hi => (h2.sval i hi).trans (h1.sval i hi), h2.dver.trans h1.dver,
   h2.dval.trans h1.dval, h2.runs.trans h1.runs, h2.deps.trans h1.deps, h2.last.trans h1.last,
   h2.force.trans h1.force, h2.asg.trans h1.asg, h2.wv.trans h1.wv, fun j => Nat.le_trans (h1.rd j) (h2.rd j),
   h2.asn.trans h1.asn, h2.cuts.trans h1.cuts, h2.made.trans h1.made, Nat.le_trans h1.nsrc h2.nsrc,
   h1.heap.trans h2.heap, fun h => h2.prox (h1.prox h)⟩

theorem Quiet.eval {k n : Nat} {a b : St P} (h : Quiet n a b) : Eval k n a b := by
  have e : ∀ m, Eq1 m a b := fun m => ⟨by rw [h.runs], by rw [h.deps], by rw [h.last], by rw [h.dval],
    by rw [h.dver], by rw [h.force], by rw [h.asg]⟩
  exact ⟨Grows.of_quiet h.sver h.dver h.dval h.runs h.deps h.last h.force h.asg h.rd h.asn h.cuts
    (fun j hj => by rw [h.made]; exact hj) h.nsrc h.heap, h.sver, h.sval, fun m _ => e m, fun m _ => e m, h.cuts,
    h.asn, h.made⟩

theorem Quiet.inv {N : Ora P} {n : Nat} {a b : St P} (h : Quiet n a b) (hi : Inv N a) : Inv N b := by
  have hv : b.d.curVer = a.d.curVer := by funext s; cases s <;> simp [XM.DS.curVer, h.sver, h.dver]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.prox hi.prox⟩
  · rw [h.sver, h.wv]; exact hi.sverLe
  · rw [h.dver, h.wv]; exact hi.dverLe
  · rw [h.deps, hv]; exact hi.depLe
  · rw [h.deps]; exact hi.below
  · rw [h.deps]; exact fun j e he m hm => Nat.lt_of_lt_of_le (hi.seen j e he m hm) (h.rd m)
  · rw [h.dval, h.runs]; exact hi.none_iff
  · rw [h.runs, h.asn]
    intro j hj
    rcases hi.why j hj with h' | h'
    · exact .inl (Nat.lt_of_lt_of_le h' (h.rd j))
    · exact .inr h'
  · rw [h.dval, h.asg, h.last]; exact hi.last

/-- New objects keep `ProxOK` if the sources of the state proxies among them exist. -/
theorem ProxOK.append {st : St P} (h : ProxOK st) (x : Obj P) (n : Nat) (hn : st.nsrc ≤ n)
    (hx : ∀ ver keys, x = .proxy ver keys → ver + keys.length < n) {b : St P} (h1 : b.heap = st.heap ++ [x])
    (h2 : b.nsrc = n) : ProxOK b := by
  intro a ver keys ha
  rw [h1] at ha; rw [h2]
  by_cases hl : a < st.heap.length
  · rw [List.getElem?_append_left hl] at ha
    exact Nat.lt_of_lt_of_le (h a ver keys ha) hn
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hl)] at ha
    have hm := List.mem_of_getElem? ha
    exact hx ver keys (List.mem_singleton.mp hm).symm

theorem heap_quiet (n : Nat) (st : St P) (x : Obj P) (hx : ∀ ver keys, x ≠ .proxy ver keys) :
    Quiet n st { st with heap := st.heap ++ [x] } :=
  { Quiet.refl n st with
    heap := HeapLe.append _ _
    prox := fun h => h.append x st.nsrc (Nat.le_refl _) (fun ver keys e => absurd e (hx ver keys)) rfl rfl }

/-- CreateStateProxy changes no version and no source that existed, and the sources that it creates are
  numbered from the first unused number. -/
theorem proxify_quiet {n : Nat} (v : JV P) (st : St P) (r : Run P) (hn : n ≤ st.nsrc) :
    Quiet n st (proxify v st r).1 ∧ (proxify v st r).2.2.acc = r.acc ∧
      (∀ i ∈ (proxify v st r).2.2.own, i ∈ r.own ∨ n ≤ i) := by
  unfold proxify
  split
  · split
    · refine ⟨⟨rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _, rfl, rfl, rfl, ?_,
        HeapLe.append _ _, fun h => ?_⟩, rfl, fun i hi => ?_⟩
      · have : ¬ st.nsrc ≤ i := by omega
        simp [allocVals, this]
      · show st.nsrc ≤ st.nsrc + 1 + _; omega
      · refine h.append _ _ (by show st.nsrc ≤ st.nsrc + 1 + _; omega) (fun ver keys e => ?_) rfl rfl
        cases e; simp only [List.length_map]; omega
      · simp only [List.mem_append, List.mem_range'_1] at hi
        rcases hi with hi | hi
        · exact .inl hi
        · exact .inr (by omega)
    · exact ⟨Quiet.refl n st, rfl, fun i hi => .inl hi⟩
  · exact ⟨Quiet.refl n st, rfl, fun i hi => .inl hi⟩

theorem newVar_quiet {n : Nat} (v : JV P) (st : St P) (r : Run P) (hn : n ≤ st.nsrc) :
    Quiet n st (newVar v st r).1 ∧ (newVar v st r).2.2.acc = r.acc ∧
      (∀ i ∈ (newVar v st r).2.2.own, i ∈ r.own ∨ n ≤ i) := by
  obtain ⟨h1, h2, h3⟩ := proxify_quiet v st r hn
  unfold newVar
  refine ⟨h1.trans ⟨rfl, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _, rfl, rfl, rfl, ?_,
    HeapLe.refl _, fun h a ver keys ha => Nat.lt_succ_of_lt (h a ver keys ha)⟩, h2, fun i hi => ?_⟩
  · have := h1.nsrc
    exact fset_ne _ _ (by omega)
  · exact Nat.le_succ _
  · simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact h3 i hi
    · have := h1.nsrc; exact .inr (by omega)

/-- Set (sec-internalset) of a source outside deriveds, with `XM.setS`. -/
theorem setS_grows (N : Ora P) (i : Nat) (v : JV P) (st : St P) (hi : Inv N st) :
    let st' : St P := { st with d := XM.setS (store N) i v st.d }
    Grows st st' ∧ Inv N st' := by
  dsimp only
  rcases XM.setS_cases (store N) i v st.d with h | ⟨_, h⟩
  · rw [h]; exact ⟨Grows.refl st, hi⟩
  · rw [h]
    have hv : ∀ s, st.d.curVer s ≤ ({ st.d with sval := fset st.d.sval i v, sver := fset st.d.sver i (st.d.wv + 1), wv := st.d.wv + 1 } :
        XM.DS (JV P) (JV P) Unit).curVer s := by
      intro s
      cases s with
      | der m => exact Nat.le_refl _
      | src j =>
        simp only [XM.DS.curVer, fset]
        split
        · exact Nat.le_trans (hi.sverLe j) (Nat.le_succ _)
        · exact Nat.le_refl _
    refine ⟨⟨hv, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ h => h, Nat.le_refl _,
      HeapLe.refl _, fun m => .inl (Eq1.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩, ?_⟩
    refine ⟨fun j => ?_, fun j => Nat.le_trans (hi.dverLe j) (Nat.le_succ _),
      fun j e he => Nat.le_trans (hi.depLe j e he) (hv _), hi.below, hi.seen, hi.none_iff, hi.why, hi.last,
      hi.prox⟩
    simp only [fset]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (hi.sverLe j) (Nat.le_succ _)

end SvelteReactivity.Pkg05DerivedEffects02
