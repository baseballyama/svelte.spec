/-
  Annex D.1, package 05-derived-effects-05: programs and UpdateDerived of the machine of
  `Pkg05DerivedEffects05Machine.lean`.

  * `exec_ok`: a program run outside deriveds is a step (`Grows`), and one run by a derived is an evaluation
    (`Eval`);
  * `exec_poss`: the completion of a run of a derived is possible (`Poss`) on the recorded reads, and only the
    reads that its program mentions are recorded;
  * `upd_ok`, `upd_cases`: UpdateDerived keeps the invariant, leaves the derived up to date, and calls its
    function once exactly if it had no value or a dependency changed.

  Clause references: sec-get, sec-isdirty, sec-updatederived, sec-executederived, sec-commitdependencies,
  sec-setderivedvalue, sec-checkmutation, sec-assignderived.
-/
import SvelteReactivity.Pkg05DerivedEffects05Steps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-- What UpdateDerived of `j` guarantees, from any state of the invariant in which `j` was read or assigned. -/
def UpOK (up : Nat → St → St) (j : Nat) : Prop :=
  ∀ st, Inv st → (0 < st.rd j ∨ 0 < st.asn j) →
    Eval (j + 1) st (up j st) ∧ Inv (up j st) ∧ XM.fresh (up j st).d (.der j)

/-- The records of a running program. -/
def RecOK (st : St) (l : List (Dep Cmp)) : Prop :=
  ∀ e ∈ l, DepOK st.d e ∧ ∀ m, e.sig = .der m → 0 < st.rd m

theorem RecOK.mono {a b : St} {l : List (Dep Cmp)} (h : RecOK a l) (hg : Grows a b) : RecOK b l :=
  fun e he => ⟨(h e he).1.mono hg, fun m hm => Nat.lt_of_lt_of_le ((h e he).2 m hm) (hg.rd m)⟩

/-- The records of a running evaluation of derived `k`: every recorded signal is up to date and unchanged. -/
def RecFresh (k : Nat) (st : St) (l : List (Dep Cmp)) : Prop :=
  ∀ e ∈ l, XM.fresh st.d e.sig ∧ st.d.curVer e.sig = e.ver ∧ ∀ m, e.sig = .der m → m < k

theorem RecFresh.mono {k k' : Nat} {a b : St} {l : List (Dep Cmp)} (h : RecFresh k a l) (hE : Eval k' a b) :
    RecFresh k b l := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h e he
  obtain ⟨x, y, _⟩ := fresh_sig hE h1
  exact ⟨x, y.trans h2, h3⟩

/-! ### IsDirty -/

theorem checkDeps_ok {up : Nat → St → St} (k : Nat) : ∀ (l : List (Dep Cmp)) (st : St), Inv st →
    (∀ e ∈ l, ∀ m, e.sig = .der m → m < k ∧ 0 < st.rd m ∧ UpOK up m) →
    Eval k st (checkDeps up l st).2 ∧ Inv (checkDeps up l st).2 ∧
    ((checkDeps up l st).1 = false →
      ∀ e ∈ l, XM.fresh (checkDeps up l st).2.d e.sig ∧ (checkDeps up l st).2.d.curVer e.sig = e.ver) ∧
    ((checkDeps up l st).1 = true → ∃ e ∈ l, (checkDeps up l st).2.d.curVer e.sig ≠ e.ver)
  | [], st, hi, _ => ⟨Eval.refl k st, hi, fun _ _ h => absurd h List.not_mem_nil, fun h => by cases h⟩
  | e :: rest, st, hi, hl => by
    have h1 : Eval k st (bring up e.sig st) ∧ Inv (bring up e.sig st) ∧ XM.fresh (bring up e.sig st).d e.sig := by
      cases hs : e.sig with
      | src i => exact ⟨Eval.refl k st, hi, fresh_src _ _⟩
      | der j =>
        obtain ⟨hj, hr, hu⟩ := hl e (List.mem_cons_self ..) j hs
        obtain ⟨a, b, c⟩ := hu st hi (.inl hr)
        exact ⟨a.weaken (by omega), b, c⟩
    unfold checkDeps
    generalize bring up e.sig st = st1 at h1
    dsimp only at h1 ⊢
    obtain ⟨hE, hi1, hf1⟩ := h1
    split
    · rename_i hv
      obtain ⟨a, b, c, d⟩ := checkDeps_ok k rest st1 hi1 (fun e' he' m hm => by
        obtain ⟨x, y, z⟩ := hl e' (List.mem_cons_of_mem _ he') m hm
        exact ⟨x, Nat.lt_of_lt_of_le y (hE.rd m), z⟩)
      refine ⟨hE.trans a, b, fun h e' he' => ?_, fun h => ?_⟩
      · rcases List.mem_cons.mp he' with h' | h'
        · subst h'
          have := fresh_sig a hf1
          exact ⟨this.1, this.2.1.trans hv⟩
        · exact c h e' h'
      · obtain ⟨e', he', h'⟩ := d h
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
    · rename_i hv
      exact ⟨hE, hi1, fun h => (by cases h), fun _ => ⟨e, List.mem_cons_self .., hv⟩⟩

/-! ### Operations -/

/-- The precondition of a running program. -/
structure Pre (st : St) (acc : List (Dep Cmp)) : Prop where
  inv : Inv st
  recs : RecOK st acc

/-- What an operation or a program guarantees. -/
structure Post (m : Mode) (st : St) (acc : List (Dep Cmp)) (o : Out) : Prop where
  grows : Grows st o.st
  inv : Inv o.st
  recs : RecOK o.st o.acc
  der : ∀ k, m = .derived k → Eval k st o.st ∧ (RecFresh k st acc → RecFresh k o.st o.acc)

theorem Post.pre {m : Mode} {st : St} {acc : List (Dep Cmp)} {o : Out} (h : Post m st acc o) : Pre o.st o.acc := ⟨h.inv, h.recs⟩

theorem Post.trans {m : Mode} {st : St} {acc : List (Dep Cmp)} {o o' : Out} (h1 : Post m st acc o) (h2 : Post m o.st o.acc o') :
    Post m st acc o' :=
  ⟨h1.grows.trans h2.grows, h2.inv, h2.recs, fun k hk =>
    ⟨(h1.der k hk).1.trans (h2.der k hk).1, fun h => (h2.der k hk).2 ((h1.der k hk).2 h)⟩⟩

theorem Post.same {m : Mode} {st : St} {acc : List (Dep Cmp)} (hp : Pre st acc) (x : Cmp) : Post m st acc ⟨st, x, acc⟩ :=
  ⟨Grows.refl st, hp.inv, hp.recs, fun k _ => ⟨Eval.refl k st, id⟩⟩

theorem note_acc (m : Mode) (t : Bool) (s : Sig) (st : St) (acc : List (Dep Cmp)) :
    ∀ e ∈ note m t s st acc, e ∈ acc ∨ e = ⟨s, st.d.curVer s, st.d.cur s⟩ := by
  unfold note
  split
  · exact fun e he => XM.mem_recordX he
  · exact fun e he => .inl he

theorem below_lt {k j : Nat} (h : (Mode.derived k).below j = true) : j < k := by simpa [Mode.below] using h

/-- The state in which the read of derived `j` is counted. -/
theorem count_eval (k : Nat) (st : St) (j : Nat) : Eval k st { st with rd := fset st.rd j (st.rd j + 1) } :=
  quiet_eval k rfl rfl rfl rfl rfl (fun i => by simp only [fset]; split <;> simp_all) id

theorem count_inv {st : St} (hi : Inv st) (j : Nat) : Inv { st with rd := fset st.rd j (st.rd j + 1) } :=
  hi.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun i => by simp only [fset]; split <;> simp_all) id

theorem readSig_ok {up : Nat → St → St} {m : Mode} {st : St} {acc : List (Dep Cmp)}
    (hup : ∀ j, m.below j = true → UpOK up j) (hp : Pre st acc) (t : Bool) (s : Sig) :
    Post m st acc (readSig up m t s st acc) := by
  unfold readSig
  cases s with
  | src i =>
    have h2 := note_acc m t (.src i) st acc
    refine ⟨Grows.refl st, hp.inv, fun e he => ?_, fun k _ => ⟨Eval.refl k st, fun hf e he => ?_⟩⟩
    · rcases h2 e he with h | rfl
      · exact hp.recs e h
      · exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, fun m hm => by cases hm⟩
    · rcases h2 e he with h | rfl
      · exact hf e h
      · exact ⟨fresh_src _ _, rfl, fun m hm => by cases hm⟩
  | der j =>
    dsimp only
    split
    · rename_i hb
      obtain ⟨hE, hi, hf⟩ := hup j hb _ (count_inv hp.inv j) (.inl (by simp))
      generalize up j { st with rd := fset st.rd j (st.rd j + 1) } = st1 at hE hi hf
      have hrd : 0 < st1.rd j := Nat.lt_of_lt_of_le (by simp) (hE.rd j)
      have hg : Grows st st1 := (count_eval 0 st j).toGrows.trans hE.toGrows
      have h2 := note_acc m t (.der j) st1 acc
      refine ⟨hg, hi, fun e he => ?_, fun k hk => ?_⟩
      · rcases h2 e he with h | rfl
        · exact hp.recs.mono hg e h
        · exact ⟨⟨Nat.le_refl _, fun _ => rfl⟩, fun m hm => by cases hm; exact hrd⟩
      · subst hk
        have hj := below_lt hb
        have hEk : Eval k st st1 := (count_eval k st j).trans (hE.weaken (by omega))
        refine ⟨hEk, fun hf' e he => ?_⟩
        rcases h2 e he with h | rfl
        · exact hf'.mono hEk e h
        · exact ⟨hf, rfl, fun m hm => by cases hm; exact hj⟩
    · have hE : ∀ k, Eval k st { st with bad := true } := fun k =>
        quiet_eval k rfl rfl rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => rfl)
      exact ⟨(hE 0).toGrows, hp.inv.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) (fun _ => rfl),
        hp.recs.mono (hE 0).toGrows, fun k _ => ⟨hE k, fun hf => hf.mono (hE k)⟩⟩

theorem assignStep_cases (d : XM.DS Val Val Unit) (k : Nat) (v : Val) :
    (XM.assignStep store d k v = d ∧ d.dval k = some (.ok v)) ∨
    (XM.assignStep store d k v = XM.ovr d k v ∧ ∀ w, d.dval k = some (.ok w) → strictEq v w = false) := by
  unfold XM.assignStep
  split
  · rename_i w hw
    split
    · rename_i h; exact .inl ⟨rfl, by rw [hw, strictEq_eq (show strictEq v w = true from h)]⟩
    · rename_i h; exact .inr ⟨rfl, fun w' h' => by rw [hw] at h'; cases h'; simpa [store] using h⟩
  · rename_i h; exact .inr ⟨rfl, fun w hw => absurd hw (h w)⟩

/-- Step 4 of AssignDerived (sec-assignderived) after a step `a` to `b` that counted the assignment. -/
theorem ovr_ok {a b : St} (h : Grows a b) (hi : Inv b) (k : Nat) (v : Val) (hc : a.asn k < b.asn k) (hs : b.d.dval k ≠ none)
    (hl : b.lets k = true) :
    Grows a { b with d := XM.ovr b.d k v } ∧ Inv { b with d := XM.ovr b.d k v } := by
  have hv : ∀ s, b.d.curVer s ≤ (XM.ovr b.d k v).curVer s := by
    intro s
    cases s with
    | src _ => exact Nat.le_refl _
    | der m =>
      simp only [XM.DS.curVer, XM.ovr, fset]; split
      · exact Nat.le_trans (hi.dverLe m) (Nat.le_succ _)
      · exact Nat.le_refl _
  have hval : ∀ s, (XM.ovr b.d k v).curVer s = b.d.curVer s → (XM.ovr b.d k v).cur s = b.d.cur s := by
    intro s hs'
    cases s with
    | src _ => rfl
    | der m =>
      by_cases hm : m = k
      · subst hm
        have := hi.dverLe m
        simp only [XM.DS.curVer, XM.ovr, fset_same] at hs'; omega
      · simp [XM.DS.cur, XM.ovr, fset, hm]
  have hbc : Grows b { b with d := XM.ovr b.d k v, asn := fset b.asn k (b.asn k + 1) } :=
    ⟨hv, hval, fun _ => Nat.le_refl _, fun j => by simp only [fset]; split <;> simp_all, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, id, fun m => by
      refine .inl ⟨rfl, rfl, fun h' => ?_, fun h' => ?_⟩
      · by_cases hm : m = k
        · subst hm; simp [XM.ovr] at h'
        · simpa [XM.ovr, fset, hm] using h'
      · by_cases hm : m = k
        · subst hm; simp at h'
        · simp [XM.ovr, fset, hm]⟩
  have hk := hi.noneIff k
  refine ⟨?_, fun i => Nat.le_trans (hi.sverLe i) (Nat.le_succ _), fun j => ?_, fun j e he => (hi.dep j e he).mono hbc,
      hi.below, hi.seen, fun j => ?_, hi.why, hi.force, fun j hj => ?_, hi.ment, hi.zero, fun j r hr ha => ?_⟩
  · refine ⟨fun s => Nat.le_trans (h.ver s) (hv s), fun s hs' => ?_, h.rd, h.asn, h.fn, h.force, h.bad, fun m => ?_⟩
    · have x := h.ver s; have y := hv s
      exact (hval s (by dsimp only at hs'; omega)).trans (h.val s (by dsimp only at hs'; omega))
    · rcases h.der m with q | r
      · refine .inl ⟨q.runs, q.deps, fun h' => q.some ?_, fun h' => ?_⟩
        · by_cases hm : m = k
          · subst hm; simp [XM.ovr] at h'
          · simpa [XM.ovr, fset, hm] using h'
        · have h' : b.asn m = a.asn m := h'
          have hm : m ≠ k := by rintro rfl; omega
          simpa [XM.ovr, fset, hm] using q.val h'
      · refine .inr ⟨r.runs, ?_, fun h' => ?_⟩
        · rcases r.why with h' | ⟨e, he, h'⟩
          · exact .inl h'
          · exact .inr ⟨e, he, Nat.lt_of_lt_of_le h' (hv _)⟩
        · have h' : b.asn m = a.asn m := h'
          have hm : m ≠ k := by rintro rfl; omega
          simpa [XM.ovr, fset, hm] using r.asg h'
  · simp only [XM.ovr, fset]; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (hi.dverLe j) (Nat.le_succ _)
  · by_cases hj : j = k
    · subst hj; simp [XM.ovr, mt hk.2 hs]
    · simpa [XM.ovr, fset, hj] using hi.noneIff j
  · by_cases hjk : j = k
    · subst hjk; exact ⟨hl, Nat.pos_of_ne_zero (mt hk.2 hs)⟩
    · exact hi.asg j (by simpa [XM.ovr, fset, hjk] using hj)
  · by_cases hj : j = k
    · subst hj; simp [XM.ovr] at ha
    · exact hi.val j r (by simpa [XM.ovr, fset, hj] using hr) (by simpa [XM.ovr, fset, hj] using ha)

theorem asn_grows (st : St) (k : Nat) (hi : Inv st) :
    Grows st { st with asn := fset st.asn k (st.asn k + 1) } ∧ Inv { st with asn := fset st.asn k (st.asn k + 1) } := by
  have hle : ∀ j, st.asn j ≤ fset st.asn k (st.asn k + 1) j := by
    intro j; simp only [fset]; split <;> simp_all
  exact ⟨⟨fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ => Nat.le_refl _, hle, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, id,
    fun m => .inl ⟨rfl, rfl, id, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩, hi.quiet rfl rfl rfl hle (fun _ => Nat.le_refl _) id⟩

theorem assignD_ok {up : Nat → St → St} {m : Mode} {st : St} {acc : List (Dep Cmp)}
    (hup : ∀ j, m.below j = true → UpOK up j) (hp : Pre st acc) (d : Nat) (v : Val) :
    Post m st acc (assignD up m d v st acc) := by
  unfold assignD
  split
  · exact Post.same hp _
  rename_i hm
  split
  · exact Post.same hp _
  rename_i hl
  have hb : m.below d = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  obtain ⟨g1, i1⟩ := asn_grows st d hp.inv
  obtain ⟨hE, hi, hf⟩ := hup d hb _ i1 (.inr (by simp))
  dsimp only at g1 ⊢
  generalize up d { st with asn := fset st.asn d (st.asn d + 1) } = st1 at hE hi hf
  have hg := g1.trans hE.toGrows
  have hc : st.asn d < st1.asn d := Nat.lt_of_lt_of_le (by simp) (hE.asn d)
  have hs : st1.d.dval d ≠ none := by
    rw [XM.fresh_der] at hf; exact Option.isSome_iff_ne_none.mp hf.1
  have hfin : Grows st { st1 with d := XM.assignStep store st1.d d v } ∧
      Inv { st1 with d := XM.assignStep store st1.d d v } := by
    rcases assignStep_cases st1.d d v with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact ⟨hg, hi⟩
    · rw [h]; exact ovr_ok hg hi d v hc hs (by rw [hE.letsE]; simpa using hl)
  exact ⟨hfin.1, hfin.2, hp.recs.mono hfin.1, fun k hk => by subst hk; exact absurd rfl hm⟩

/-- A state variable gets a value with a new version (sec-internalset, sec-createsource). -/
theorem write_grows (i : Nat) (v : Val) (st : St) (hi : Inv st) : Grows st (newSrc i v st) ∧ Inv (newSrc i v st) := by
  have hv : ∀ s, st.d.curVer s ≤ (newSrc i v st).d.curVer s := by
    intro s
    cases s with
    | der m => exact Nat.le_refl _
    | src j =>
      simp only [XM.DS.curVer, newSrc, fset]
      split
      · exact Nat.le_trans (hi.sverLe j) (Nat.le_succ _)
      · exact Nat.le_refl _
  have hg : Grows st (newSrc i v st) := by
    refine ⟨hv, fun s hs => ?_, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, id, fun m => .inl ⟨rfl, rfl, id, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
    cases s with
    | der m => rfl
    | src j =>
      by_cases hj : j = i
      · subst hj
        have := hi.sverLe j
        simp only [XM.DS.curVer, newSrc, fset_same] at hs; omega
      · simp [XM.DS.cur, newSrc, fset, hj]
  refine ⟨hg, fun j => ?_, fun j => Nat.le_trans (hi.dverLe j) (Nat.le_succ _), fun j e he => (hi.dep j e he).mono hg, hi.below, hi.seen,
    hi.noneIff, hi.why, hi.force, hi.asg, hi.ment, hi.zero, hi.val⟩
  simp only [newSrc, fset]; split
  · exact Nat.le_refl _
  · exact Nat.le_trans (hi.sverLe j) (Nat.le_succ _)

theorem setS_cases (i : Nat) (v : Val) (st : St) :
    (XM.setS store i v st.d = st.d ∧ st.d.sval i = v) ∨
    ({ st with d := XM.setS store i v st.d } = newSrc i v st ∧ strictEq v (st.d.sval i) = false) := by
  unfold XM.setS
  split
  · rename_i h; exact .inl ⟨rfl, (strictEq_eq (by simpa [XM.XGraph.srcEquals, store] using h)).symm⟩
  · rename_i h; exact .inr ⟨rfl, by simpa [XM.XGraph.srcEquals, store] using h⟩

theorem set_grows (i : Nat) (v : Val) (st : St) (hi : Inv st) :
    Grows st { st with d := XM.setS store i v st.d } ∧ Inv { st with d := XM.setS store i v st.d } := by
  rcases setS_cases i v st with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact ⟨Grows.refl st, hi⟩
  · rw [h]; exact write_grows i v st hi

/-- CreateDerived (sec-initializederiveddeclarator) of a number that no derived has. -/
theorem newDer_grows (d : Nat) (l : Bool) (c : Code) (st : St) (hi : Inv st) (hm : st.made d = false) (hr : st.d.runs d = 0) :
    Grows st (newDer d l c st) ∧ Inv (newDer d l c st) := by
  refine ⟨⟨fun _ => Nat.le_refl _, fun _ _ => rfl, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun j hj => ?_, rfl, id,
    fun m => .inl ⟨rfl, rfl, id, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩,
    ⟨hi.sverLe, hi.dverLe, hi.dep, hi.below, hi.seen, hi.noneIff, hi.why, hi.force, fun j hj => ?_, fun j e he => ?_, hi.zero, fun j r hj => ?_⟩⟩
  · have : j ≠ d := by rintro rfl; rcases hj with h | h <;> simp_all
    simp [newDer, fset, this]
  · have h1 := hi.asg j hj
    have : j ≠ d := by rintro rfl; have := h1.2; omega
    exact ⟨by simpa [newDer, fset, this] using h1.1, h1.2⟩
  · have he' : e ∈ st.d.deps j := he
    have : j ≠ d := by rintro rfl; rw [hi.zero j hr] at he'; exact absurd he' List.not_mem_nil
    simpa [newDer, fset, this] using hi.ment j e he'
  · have hj' : st.d.dval j = some r := hj
    have : j ≠ d := by rintro rfl; rw [(hi.noneIff j).2 hr] at hj'; cases hj'
    simpa [newDer, fset, this] using hi.val j r hj'

/-! ### Programs -/

theorem exec_ok {up : Nat → St → St} {m : Mode} (hup : ∀ j, m.below j = true → UpOK up j) : ∀ (c : Code) (st : St)
    (acc : List (Dep Cmp)), Pre st acc → Post m st acc (exec up m c st acc)
  | .ret v, st, acc, hp => Post.same hp _
  | .throw v, st, acc, hp => Post.same hp _
  | .peek k, st, acc, hp => exec_ok hup (k st.host) st acc hp
  | .poke h c, st, acc, hp => by
    have hE : ∀ k, Eval k st { st with host := h } := fun k => quiet_eval k rfl rfl rfl rfl rfl (fun _ => Nat.le_refl _) id
    have h1 : Post m st acc ⟨{ st with host := h }, .ok .undef, acc⟩ :=
      ⟨(hE 0).toGrows, hp.inv.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) id, hp.recs.mono (hE 0).toGrows,
        fun k _ => ⟨hE k, fun hf => hf.mono (hE k)⟩⟩
    exact h1.trans (exec_ok hup c _ acc h1.pre)
  | .get t s k, st, acc, hp => by
    have h1 := readSig_ok hup hp t s
    exact h1.trans (exec_ok hup _ _ _ h1.pre)
  | .set i v k, st, acc, hp => by
    unfold exec; split
    · exact exec_ok hup _ st acc hp
    · rename_i hm
      obtain ⟨a, b⟩ := set_grows i v st hp.inv
      have h1 : Post m st acc ⟨{ st with d := XM.setS store i v st.d }, .ok v, acc⟩ :=
        ⟨a, b, hp.recs.mono a, fun k hk => by subst hk; exact absurd rfl hm⟩
      exact h1.trans (exec_ok hup _ _ acc h1.pre)
  | .assign d v k, st, acc, hp => by
    have h1 := assignD_ok hup hp d v
    exact h1.trans (exec_ok hup _ _ _ h1.pre)
  | .mkSrc i v k, st, acc, hp => by
    unfold exec; split
    · exact exec_ok hup _ st acc hp
    · rename_i hm
      obtain ⟨a, b⟩ := write_grows i v st hp.inv
      have h1 : Post m st acc ⟨newSrc i v st, .ok .undef, acc⟩ :=
        ⟨a, b, hp.recs.mono a, fun k hk => by subst hk; exact absurd rfl hm⟩
      exact h1.trans (exec_ok hup _ _ acc h1.pre)
  | .mkDer d l c k, st, acc, hp => by
    unfold exec; split
    · exact exec_ok hup _ st acc hp
    · rename_i hm
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hm
      obtain ⟨a, b⟩ := newDer_grows d l c st hp.inv hm.1.2 (by omega)
      have h1 : Post m st acc ⟨newDer d l c st, .ok .undef, acc⟩ :=
        ⟨a, b, hp.recs.mono a, fun k hk => by subst hk; exact absurd hm.1.1 (by simp [Mode.isDer])⟩
      exact h1.trans (exec_ok hup _ _ acc h1.pre)

/-- The lookup of a recorded read whose signal is unchanged gives its current value. -/
theorem lookup_fresh {k : Nat} {st : St} {l : List (Dep Cmp)} (h1 : RecOK st l) (h2 : RecFresh k st l) {s : Sig} {v : Cmp}
    (h : lookup l s = some v) : v = st.d.cur s := by
  obtain ⟨e, he, rfl, rfl⟩ := lookup_mem h
  exact ((h1 e he).1.2 (h2 e he).2.1).symm

theorem oracleR_append {l : List (Dep Cmp)} (t : List (Dep Cmp)) {s : Sig} (h : (lookup l s).isSome) :
    XM.oracleR (l ++ t) s = XM.oracleR l s := by
  unfold XM.oracleR; rw [lookup_append_of_isSome t h]

/-- **The completion of a run is possible on its recorded reads** (sec-updatereaction, sec-adddependency). -/
theorem exec_poss {up : Nat → St → St} {k : Nat} (hup : ∀ j, j < k → UpOK up j) : ∀ (c : Code) (st : St)
    (acc : List (Dep Cmp)), Pre st acc → RecFresh k st acc →
    (∃ t, (exec up (.derived k) c st acc).acc = acc ++ t) ∧
    (∀ e ∈ (exec up (.derived k) c st acc).acc, e ∈ acc ∨ Mentions c e.sig) ∧
    ((exec up (.derived k) c st acc).st.bad = false → Poss (XM.oracleR (exec up (.derived k) c st acc).acc) (In (exec up (.derived k) c st acc).acc) c
      (exec up (.derived k) c st acc).res)
  | .ret v, st, acc, _, _ => ⟨⟨[], by simp [exec]⟩, fun e he => .inl he, fun _ => rfl⟩
  | .throw v, st, acc, _, _ => ⟨⟨[], by simp [exec]⟩, fun e he => .inl he, fun _ => rfl⟩
  | .peek c, st, acc, hp, hf => by
    obtain ⟨h1, h2, h3⟩ := exec_poss hup (c st.host) st acc hp hf
    exact ⟨h1, fun e he => (h2 e he).imp id (fun h => ⟨_, h⟩), fun hr => ⟨st.host, h3 hr⟩⟩
  | .poke h c, st, acc, hp, hf => by
    have hE : Eval k st { st with host := h } := quiet_eval k rfl rfl rfl rfl rfl (fun _ => Nat.le_refl _) id
    exact exec_poss hup c _ acc ⟨hp.inv.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) id, hp.recs.mono hE.toGrows⟩ (hf.mono hE)
  | .get t s c, st, acc, hp, hf => by
    have hup' : ∀ j, (Mode.derived k).below j = true → UpOK up j := fun j h => hup j (below_lt h)
    have p1 := readSig_ok hup' hp t s
    have f1 := (p1.der k rfl).2 hf
    obtain ⟨⟨t2, h1⟩, h2, h3⟩ := exec_poss hup (c (readSig up (.derived k) t s st acc).res) _ _ p1.pre f1
    -- the records after the read
    have hacc : (readSig up (.derived k) t s st acc).acc = acc ∨
        (t = true ∧ (readSig up (.derived k) t s st acc).acc = XM.recordX acc s
          ((readSig up (.derived k) t s st acc).st.d.curVer s) ((readSig up (.derived k) t s st acc).st.d.cur s)) := by
      cases t
      · left; cases s <;> simp only [readSig, note] <;> split <;> simp_all
      · cases s with
        | src i => right; simp [readSig, note]
        | der j =>
          by_cases hj : (Mode.derived k).below j = true
          · right; simp [readSig, note, hj]
          · left; simp [readSig, hj]
    have hpre : ∃ t1, (readSig up (.derived k) t s st acc).acc = acc ++ t1 := by
      rcases hacc with h | ⟨_, h⟩
      · exact ⟨[], by simp [h]⟩
      · rw [h]; exact XM.recordX_prefix _ _ _ _
    show (∃ t', (exec up (.derived k) (c (readSig up (.derived k) t s st acc).res) _ _).acc = acc ++ t') ∧ _
    refine ⟨?_, fun e he => ?_, fun hr => ?_⟩
    · obtain ⟨t1, ht1⟩ := hpre
      exact ⟨t1 ++ t2, by rw [h1, ht1, List.append_assoc]⟩
    · rcases h2 e he with h | h
      · rcases hacc with h' | ⟨ht, h'⟩
        · rw [h'] at h; exact .inl h
        · rw [h'] at h
          rcases XM.mem_recordX h with h | h
          · exact .inl h
          · exact .inr (.inl ⟨ht, by rw [h]⟩)
      · exact .inr (.inr ⟨_, h⟩)
    · have h3' := h3 hr
      cases t with
      | false => exact ⟨_, h3'⟩
      | true =>
        have hb : (readSig up (.derived k) true s st acc).st.bad = false := by
          have := (exec_ok hup' (c (readSig up (.derived k) true s st acc).res) _ _ p1.pre).grows.bad
          cases h : (readSig up (.derived k) true s st acc).st.bad with
          | false => rfl
          | true => exact absurd ((this h).symm.trans hr) (by simp)
        have hj : ∀ j, s = .der j → j < k := by
          rintro j rfl
          rcases Nat.lt_or_ge j k with h | h
          · exact h
          · simp [readSig, Mode.below, Nat.not_lt.mpr h] at hb
        have hres : (readSig up (.derived k) true s st acc).res = (readSig up (.derived k) true s st acc).st.d.cur s ∧
            (readSig up (.derived k) true s st acc).acc = XM.recordX acc s
              ((readSig up (.derived k) true s st acc).st.d.curVer s) ((readSig up (.derived k) true s st acc).st.d.cur s) := by
          cases s with
          | src i => simp [readSig, note]
          | der j => have := hj j rfl; simp [readSig, note, Mode.below, this]
        have hsome : (lookup (readSig up (.derived k) true s st acc).acc s).isSome := by
          rw [hres.2]; exact XM.lookup_isSome_recordX _ _ _ _
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
        have hv' := lookup_fresh p1.recs f1 hv
        have ho : XM.oracleR (exec up (.derived k) (c (readSig up (.derived k) true s st acc).res)
            (readSig up (.derived k) true s st acc).st (readSig up (.derived k) true s st acc).acc).acc s =
            (readSig up (.derived k) true s st acc).res := by
          rw [h1, oracleR_append t2 hsome, XM.oracleR, hv, Option.getD_some, hv', hres.1]
        refine ⟨?_, by
          show Poss _ _ (c (XM.oracleR (exec up (.derived k) (c (readSig up (.derived k) true s st acc).res)
            (readSig up (.derived k) true s st acc).st (readSig up (.derived k) true s st acc).acc).acc s)) _
          rw [ho]; exact h3'⟩
        obtain ⟨e, he, hs, _⟩ := lookup_mem hv
        refine ⟨e, ?_, hs⟩
        show e ∈ (exec up (.derived k) (c (readSig up (.derived k) true s st acc).res) _ _).acc
        rw [h1]; exact List.mem_append_left _ he
  | .set i v c, st, acc, hp, hf => by
    obtain ⟨h1, h2, h3⟩ := exec_poss hup (c (.error (.err "state_unsafe_mutation"))) st acc hp hf
    exact ⟨h1, fun e he => (h2 e he).imp id (fun h => ⟨_, h⟩), fun hr => ⟨_, h3 hr⟩⟩
  | .assign d v c, st, acc, hp, hf => by
    obtain ⟨h1, h2, h3⟩ := exec_poss hup (c (.error (.err "state_unsafe_mutation"))) st acc hp hf
    exact ⟨h1, fun e he => (h2 e he).imp id (fun h => ⟨_, h⟩), fun hr => ⟨_, h3 hr⟩⟩
  | .mkSrc i v c, st, acc, hp, hf => by
    obtain ⟨h1, h2, h3⟩ := exec_poss hup (c (.error (.err "unsupported"))) st acc hp hf
    exact ⟨h1, fun e he => (h2 e he).imp id (fun h => ⟨_, h⟩), fun hr => ⟨_, h3 hr⟩⟩
  | .mkDer d l f c, st, acc, hp, hf => by
    obtain ⟨h1, h2, h3⟩ := exec_poss hup (c (.error (.err "unsupported"))) st acc hp hf
    exact ⟨h1, fun e he => (h2 e he).imp id (fun h => ⟨_, h⟩), fun hr => ⟨_, h3 hr⟩⟩

theorem Pre.start {st : St} (hi : Inv st) : Pre st [] := ⟨hi, fun _ h => absurd h List.not_mem_nil⟩

end SvelteReactivity.Pkg05DerivedEffects05
