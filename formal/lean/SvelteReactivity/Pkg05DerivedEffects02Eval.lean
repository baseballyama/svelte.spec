/-
  Annex D.1, package 05-derived-effects-02: UpdateDerived, the operations of programs, and the programs of
  the machine of `Pkg05DerivedEffects02Machine.lean` are steps of `Pkg05DerivedEffects02Steps.lean`.

  * `upd_ok`: UpdateDerived of `k` is an evaluation (`Eval`), keeps the invariant and leaves `k` up to date;
  * `exec_ok`: a program run by an event handler or an effect is a step (`Grows`), and a program run by a
    derived is an evaluation: whatever it calls, it changes no source that existed and no up-to-date
    derived;
  * `commit_ok`: what SetDerivedValue stores.

  Clause references: sec-get, sec-adddependency, sec-isdirty, sec-updatederived, sec-executederived,
  sec-commitdependencies, sec-setderivedvalue, sec-checkmutation, sec-assignderived.
-/
import SvelteReactivity.Pkg05DerivedEffects02Steps

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-- What UpdateDerived of `j` guarantees, from any state of the invariant in which `j` was read or assigned. -/
def UpOK (N : Ora P) (up : Nat → St P → St P) (j : Nat) : Prop :=
  ∀ st, Inv N st → (0 < st.rd j ∨ 0 < st.asn j) →
    Eval (j + 1) st.nsrc st (up j st) ∧ Inv N (up j st) ∧ XM.fresh (up j st).d (.der j)

theorem fresh_src (d : XM.DS (JV P) (JV P) Unit) (i : Nat) : XM.fresh d (.src i) := by rw [XM.fresh]; trivial

/-! ### IsDirty -/

theorem checkDeps_ok {N : Ora P} {up : Nat → St P → St P} (k n : Nat) :
    ∀ (l : List (Dep (Cmp P))) (st : St P), Inv N st → n ≤ st.nsrc →
    (∀ e ∈ l, ∀ m, e.sig = .der m → m < k ∧ 0 < st.rd m ∧ UpOK N up m) →
    Eval k n st (checkDeps up l st).2 ∧ Inv N (checkDeps up l st).2 ∧
    ((checkDeps up l st).1 = false →
      ∀ e ∈ l, XM.fresh (checkDeps up l st).2.d e.sig ∧ (checkDeps up l st).2.d.curVer e.sig = e.ver) ∧
    ((checkDeps up l st).1 = true → ∃ e ∈ l, (checkDeps up l st).2.d.curVer e.sig ≠ e.ver)
  | [], st, hi, _, _ => ⟨Eval.refl k n st, hi, fun _ _ h => absurd h List.not_mem_nil, fun h => by cases h⟩
  | e :: rest, st, hi, hn, hl => by
    -- the first dependency, brought up to date
    have h1 : Eval k n st (bring up e.sig st) ∧ Inv N (bring up e.sig st) ∧ XM.fresh (bring up e.sig st).d e.sig := by
      cases hs : e.sig with
      | src i => exact ⟨Eval.refl k n st, hi, fresh_src _ _⟩
      | der j =>
        obtain ⟨hj, hr, hu⟩ := hl e (List.mem_cons_self ..) j hs
        obtain ⟨a, b, c⟩ := hu st hi (.inl hr)
        exact ⟨a.weaken (by omega) hn, b, c⟩
    unfold checkDeps
    generalize bring up e.sig st = st1 at h1
    dsimp only at h1 ⊢
    obtain ⟨hE, hi1, hf1⟩ := h1
    split
    · rename_i hv
      obtain ⟨a, b, c, d⟩ := checkDeps_ok k n rest st1 hi1 (Nat.le_trans hn hE.nsrc) (fun e' he' m hm => by
        obtain ⟨x, y, z⟩ := hl e' (List.mem_cons_of_mem _ he') m hm
        exact ⟨x, Nat.lt_of_lt_of_le y (hE.rd m), z⟩)
      refine ⟨hE.trans a, b, fun h e' he' => ?_, fun h => ?_⟩
      · rcases List.mem_cons.mp he' with h' | h'
        · subst h'
          have := fresh_sig a hf1
          exact ⟨this.1, this.2.trans hv⟩
        · exact c h e' h'
      · obtain ⟨e', he', h'⟩ := d h
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
    · rename_i hv
      exact ⟨hE, hi1, fun h => (by cases h), fun _ => ⟨e, List.mem_cons_self .., hv⟩⟩

/-! ### Operations -/

/-- The precondition of a program running with ActiveReaction `m` that started when `n` sources existed. -/
structure Pre (N : Ora P) (m : Mode) (n : Nat) (st : St P) (r : Run P) : Prop where
  inv : Inv N st
  recs : RecOK st r.acc
  src : n ≤ st.nsrc
  own : m.isDer = true → ∀ i ∈ r.own, n ≤ i

/-- What an operation or a program guarantees. -/
structure Post (N : Ora P) (m : Mode) (n : Nat) (st : St P) (r : Run P) (o : Out P) : Prop where
  grows : Grows st o.st
  inv : Inv N o.st
  recs : RecOK o.st o.run.acc
  own : m.isDer = true → ∀ i ∈ o.run.own, n ≤ i
  der : ∀ k, m = .derived k → Eval k n st o.st ∧ (RecFresh k st r.acc → RecFresh k o.st o.run.acc)

theorem Post.pre {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} {o : Out P} (h : Post N m n st r o)
    (hp : Pre N m n st r) : Pre N m n o.st o.run :=
  ⟨h.inv, h.recs, Nat.le_trans hp.src h.grows.nsrc, h.own⟩

theorem Post.trans {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} {o o' : Out P}
    (h1 : Post N m n st r o) (h2 : Post N m n o.st o.run o') : Post N m n st r o' :=
  ⟨h1.grows.trans h2.grows, h2.inv, h2.recs, h2.own, fun k hk =>
    ⟨(h1.der k hk).1.trans (h2.der k hk).1, fun h => (h2.der k hk).2 ((h1.der k hk).2 h)⟩⟩

/-- A step that is quiet for the graph, after which the records are the same. -/
theorem Post.quiet {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} {o : Out P} (hp : Pre N m n st r)
    (h : Quiet n st o.st) (ha : o.run.acc = r.acc) (ho : m.isDer = true → ∀ i ∈ o.run.own, n ≤ i) :
    Post N m n st r o :=
  have hE : ∀ k, Eval k n st o.st := fun _ => h.eval
  ⟨(hE 0).toGrows, h.inv hp.inv, ha ▸ hp.recs.mono (hE 0).toGrows, ho, fun k _ =>
    ⟨hE k, fun hf => ha ▸ hf.mono (hE k)⟩⟩

theorem throwErr_ok {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} (hp : Pre N m n st r) (kind : String) :
    Post N m n st r (throwErr kind st r) :=
  Post.quiet hp (heap_quiet n st _ (by simp)) rfl hp.own

theorem note_acc (m : Mode) (t : Bool) (s : Sig) (st : St P) (r : Run P) :
    (note m t s st r).own = r.own ∧ ∀ e ∈ (note m t s st r).acc, e ∈ r.acc ∨ (e.sig = s ∧ e.ver = st.d.curVer s) := by
  unfold note
  split
  · refine ⟨rfl, fun e he => ?_⟩
    rcases XM.mem_recordX he with h | h
    · exact .inl h
    · exact .inr (by rw [h]; exact ⟨rfl, rfl⟩)
  · exact ⟨rfl, fun e he => .inl he⟩

theorem below_lt {k j : Nat} (h : (Mode.derived k).below j = true) : j < k := by simpa [Mode.below] using h

theorem readSig_ok {N : Ora P} {up : Nat → St P → St P} {m : Mode} {n : Nat} {st : St P} {r : Run P}
    (hup : ∀ j, m.below j = true → UpOK N up j) (hp : Pre N m n st r) (t : Bool) (s : Sig) :
    Post N m n st r (readSig up m t s st r) := by
  unfold readSig
  cases s with
  | src i =>
    obtain ⟨h1, h2⟩ := note_acc m t (.src i) st r
    refine ⟨Grows.refl st, hp.inv, fun e he => ?_, fun hd i hi => hp.own hd i (h1 ▸ hi), fun k _ => ⟨Eval.refl k n st, fun hf e he => ?_⟩⟩
    · rcases h2 e he with h | ⟨h, h'⟩
      · exact hp.recs e h
      · exact ⟨by rw [h, h']; exact Nat.le_refl _, fun m hm => by rw [h] at hm; cases hm⟩
    · rcases h2 e he with h | ⟨h, h'⟩
      · exact hf e h
      · exact ⟨by rw [h]; exact fresh_src _ _, by rw [h, h'], fun m hm => by rw [h] at hm; cases hm⟩
  | der j =>
    dsimp only
    split
    · exact throwErr_ok hp _
    split
    · exact throwErr_ok hp _
    rename_i hb
    have hb : m.below j = true := by simpa using hb
    have hq : Quiet n st { st with rd := fset st.rd j (st.rd j + 1) } :=
      { Quiet.refl n st with rd := fun i => by simp only [fset]; split <;> simp_all }
    obtain ⟨hE, hi, hf⟩ := hup j hb _ (hq.inv hp.inv) (.inl (by simp))
    generalize hst1 : up j { st with rd := fset st.rd j (st.rd j + 1) } = st1 at hE hi hf
    have hrd : 0 < st1.rd j := Nat.lt_of_lt_of_le (by simp) (hE.rd j)
    have hg : Grows st st1 := (hq.eval (k := 0)).toGrows.trans hE.toGrows
    obtain ⟨h1, h2⟩ := note_acc m t (.der j) st1 r
    refine ⟨hg, hi, fun e he => ?_, fun hd i hi => hp.own hd i (h1 ▸ hi), fun k hk => ?_⟩
    · rcases h2 e he with h | ⟨h, h'⟩
      · exact hp.recs.mono hg e h
      · refine ⟨by rw [h, h']; exact Nat.le_refl _, fun m hm => ?_⟩
        rw [h] at hm; cases hm; exact hrd
    · subst hk
      have hj := below_lt hb
      have hEk : Eval k n st st1 := hq.eval.trans (hE.weaken (by omega) (by simpa using hp.src))
      refine ⟨hEk, fun hf' e he => ?_⟩
      rcases h2 e he with h | ⟨h, h'⟩
      · exact hf'.mono hEk e h
      · refine ⟨by rw [h]; exact hf, by rw [h, h'], fun m hm => ?_⟩
        rw [h] at hm; cases hm; exact hj

theorem assignStep_cases (N : Ora P) (d : XM.DS (JV P) (JV P) Unit) (k : Nat) (v : JV P) :
    (XM.assignStep (store N) d k v = d ∧ ∃ w, d.dval k = some (.ok w) ∧ jsEq N.toPrimOracle v w = true) ∨
    (XM.assignStep (store N) d k v = XM.ovr d k v ∧ ∀ w, d.dval k = some (.ok w) → jsEq N.toPrimOracle v w = false) := by
  unfold XM.assignStep
  split
  · rename_i w hw
    split
    · rename_i h; exact .inl ⟨rfl, w, hw, h⟩
    · rename_i h; exact .inr ⟨rfl, fun w' h' => by rw [hw] at h'; cases h'; simpa [store] using h⟩
  · rename_i h; exact .inr ⟨rfl, fun w hw => absurd hw (h w)⟩

/-- Step 4 of AssignDerived (sec-assignderived) after a step `a` to `b` that counted the assignment. -/
theorem ovr_ok {N : Ora P} {a b : St P} (h : Grows a b) (hi : Inv N b) (k : Nat) (v : JV P)
    (hc : a.asn k < b.asn k) (hs : b.d.dval k ≠ none) :
    let c : St P := { b with d := XM.ovr b.d k v }
    Grows a c ∧ Inv N c := by
  dsimp only
  have hv : ∀ s, b.d.curVer s ≤ (XM.ovr b.d k v).curVer s := by
    intro s
    cases s with
    | src _ => exact Nat.le_refl _
    | der m =>
      simp only [XM.DS.curVer, XM.ovr, fset]; split
      · exact Nat.le_trans (hi.dverLe m) (Nat.le_succ _)
      · exact Nat.le_refl _
  refine ⟨⟨fun s => Nat.le_trans (h.ver s) (hv s), h.rd, h.asn, h.cuts, h.made, h.nsrc, h.heap, fun m => ?_⟩, ?_⟩
  · rcases h.der m with hk | hr
    · by_cases hm : m = k
      · subst hm
        refine .inl ⟨hk.runs, hk.deps, hk.last, fun h' => ?_, hk.force, fun h' => ?_, fun h' => ?_⟩
        · simp [XM.ovr] at h'
        · have h1 := hi.dverLe m
          have h2 := h.ver (.der m)
          simp only [XM.DS.curVer] at h2
          simp only [XM.ovr, fset_same] at h'; omega
        · have h' : b.asn m = a.asn m := h'
          omega
      · exact .inl ⟨hk.runs, hk.deps, hk.last, by simpa [XM.ovr, fset, hm] using hk.some, hk.force,
          by simpa [XM.ovr, fset, hm] using hk.val, by simpa [XM.ovr, fset, hm] using hk.ver⟩
    · refine .inr ⟨hr.runs, ?_, fun h' => ?_⟩
      rotate_left
      · have h' : b.asn m = a.asn m := h'
        by_cases hm : m = k
        · subst hm; omega
        · simpa [XM.ovr, fset, hm] using hr.asg h'
      rcases hr.why with h' | h' | h' | ⟨e, he, h'⟩
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr ⟨e, he, Nat.lt_of_lt_of_le h' (hv _)⟩))
  · refine ⟨fun i => Nat.le_trans (hi.sverLe i) (Nat.le_succ _), fun j => ?_, fun j e he => Nat.le_trans (hi.depLe j e he) (hv _),
      hi.below, hi.seen, fun j => ?_, hi.why, fun j r hr ha => ?_, hi.prox⟩
    · simp only [XM.ovr, fset]; split
      · exact Nat.le_refl _
      · exact Nat.le_trans (hi.dverLe j) (Nat.le_succ _)
    · by_cases hj : j = k
      · subst hj
        have := mt (hi.none_iff j).2 hs
        simp [XM.ovr, this]
      · simpa [XM.ovr, fset, hj] using hi.none_iff j
    · by_cases hj : j = k
      · subst hj; simp [XM.ovr] at ha
      · exact hi.last j r (by simpa [XM.ovr, fset, hj] using hr) (by simpa [XM.ovr, fset, hj] using ha)

theorem asn_grows (N : Ora P) (st : St P) (k : Nat) (hi : Inv N st) :
    let b : St P := { st with asn := fset st.asn k (st.asn k + 1) }
    Grows st b ∧ Inv N b := by
  have hle : ∀ j, st.asn j ≤ fset st.asn k (st.asn k + 1) j := by
    intro j; simp only [fset]; split <;> simp_all
  refine ⟨⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, hle, fun _ => Nat.le_refl _, fun _ h => h, Nat.le_refl _,
    HeapLe.refl _, fun m => .inl (Eq1.kept ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩, ?_⟩
  refine ⟨hi.sverLe, hi.dverLe, hi.depLe, hi.below, hi.seen, hi.none_iff, fun j hj => ?_, hi.last, hi.prox⟩
  rcases hi.why j hj with h | h
  · exact .inl h
  · exact .inr (Nat.lt_of_lt_of_le h (hle j))

theorem assignD_ok {N : Ora P} {up : Nat → St P → St P} {m : Mode} {n : Nat} {st : St P} {r : Run P}
    (hup : ∀ j, m.below j = true → UpOK N up j) (hp : Pre N m n st r) (d : Nat) (v : JV P) :
    Post N m n st r (assignD N up m d v st r) := by
  unfold assignD
  split
  · exact throwErr_ok hp _
  rename_i hm
  split
  · exact throwErr_ok hp _
  have hb : m.below d = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  obtain ⟨g1, i1⟩ := asn_grows N st d hp.inv
  obtain ⟨hE, hi, hf⟩ := hup d hb _ i1 (.inr (by simp))
  dsimp only at g1 ⊢
  generalize hst1 : up d { st with asn := fset st.asn d (st.asn d + 1) } = st1 at hE hi hf
  have hg := g1.trans hE.toGrows
  have hc : st.asn d < st1.asn d := Nat.lt_of_lt_of_le (by simp) (hE.asn d)
  have hs : st1.d.dval d ≠ none := by
    rw [XM.fresh_der] at hf; exact Option.isSome_iff_ne_none.mp hf.1
  have hfin : Grows st { st1 with d := XM.assignStep (store N) st1.d d v } ∧
      Inv N { st1 with d := XM.assignStep (store N) st1.d d v } := by
    rcases assignStep_cases N st1.d d v with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact ⟨hg, hi⟩
    · rw [h]; exact ovr_ok hg hi d v hc hs
  exact ⟨hfin.1, hfin.2, hp.recs.mono hfin.1, fun h => absurd h hm, fun k hk => by subst hk; exact absurd rfl hm⟩

theorem writeSrc_ok {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} (hp : Pre N m n st r) (i : Nat)
    (v v' : JV P) (h : m.isDer = true → n ≤ i) : Post N m n st r ⟨writeSrc N m i v st, .ok v', r⟩ := by
  unfold writeSrc
  split
  · rename_i hd
    refine Post.quiet hp { Quiet.refl n st with sval := fun j hj => ?_ } rfl hp.own
    have := h hd
    exact fset_ne _ _ (by omega)
  · rename_i hd
    obtain ⟨h1, h2⟩ := setS_grows N i v st hp.inv
    exact ⟨h1, h2, hp.recs.mono h1, hp.own, fun k hk => by subst hk; exact absurd rfl hd⟩

theorem proxify_ok {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} (hp : Pre N m n st r) (v : JV P) (x : Cmp P) :
    Post N m n st r ⟨(proxify v st r).1, x, (proxify v st r).2.2⟩ := by
  obtain ⟨h1, h2, h3⟩ := proxify_quiet v st r hp.src
  refine Post.quiet hp h1 h2 (fun hd i hi => ?_)
  rcases h3 i hi with h | h
  · exact hp.own hd i h
  · exact h

theorem not_rejects_own {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} (hp : Pre N m n st r) {s : Nat}
    (h : ¬ rejects m r s = true) : m.isDer = true → s ∈ r.own ∧ n ≤ s := by
  intro hd
  have : s ∈ r.own := by simpa [rejects, hd] using h
  exact ⟨this, hp.own hd s this⟩

/-- A write of a program to a source that CheckMutation accepts, after CreateStateProxy. -/
theorem proxyWrite_ok {N : Ora P} {m : Mode} {n : Nat} {st : St P} {r : Run P} (hp : Pre N m n st r) (i : Nat)
    (v v' : JV P) (h : m.isDer = true → n ≤ i) :
    Post N m n st r ⟨writeSrc N m i (proxify v st r).2.1 (proxify v st r).1, .ok v', (proxify v st r).2.2⟩ := by
  have h1 := proxify_ok hp v (.ok v')
  exact h1.trans (writeSrc_ok (h1.pre hp) i _ v' h)

end SvelteReactivity.Pkg05DerivedEffects02
