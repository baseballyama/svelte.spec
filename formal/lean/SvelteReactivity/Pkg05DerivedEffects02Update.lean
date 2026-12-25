/-
  Annex D.1, package 05-derived-effects-02: programs, and UpdateDerived, of the machine of
  `Pkg05DerivedEffects02Machine.lean`.

  * `exec_ok`: a program run by an event handler or an effect is a step (`Grows`), and a program run by a
    derived is an evaluation (`Eval`): whatever it calls, it changes no source that existed and no
    up-to-date derived;
  * `upd_ok`: UpdateDerived of `k` is an evaluation, keeps the invariant and leaves `k` up to date;
  * `upd_cases`: UpdateDerived of `k` either finds every recorded dependency, brought up to date, with its
    recorded version, and then `k` is the same, or it evaluates `k` once and stores the result.

  Clause references: sec-get, sec-isdirty, sec-updatederived, sec-executederived, sec-commitdependencies,
  sec-setderivedvalue, sec-checkmutation, sec-assignderived.
-/
import SvelteReactivity.Pkg05DerivedEffects02Eval

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

variable {P : Type} [DecidableEq P]

/-! ### Programs -/

theorem propSrc_gt {ver : Nat} {keys : List String} {key : String} {i : Nat} (h : propSrc ver keys key = some i) :
    ver < i := by
  simp only [propSrc, Option.map_eq_some_iff] at h
  obtain ⟨j, _, rfl⟩ := h; omega

theorem step_ok {N : Ora P} {up : Nat → St P → St P} {m : Mode} {n : Nat} {st : St P} {r : Run P}
    (hup : ∀ j, m.below j = true → UpOK N up j) (hp : Pre N m n st r) (a : Act P) :
    Post N m n st r (step N up m a st r) := by
  have hid : ∀ x, Post N m n st r ⟨st, x, r⟩ := fun x => Post.quiet hp (Quiet.refl n st) rfl hp.own
  unfold step
  cases a with
  | get t s => exact readSig_ok hup hp t s
  | prop o key =>
    dsimp only
    split
    · split
      · exact hid _
      · split
        · exact readSig_ok hup hp true _
        · exact hid _
      · exact hid _
    · exact throwErr_ok hp _
    · exact hid _
  | setProp o key v =>
    dsimp only
    split
    · split
      · rename_i a _ ps h
        exact Post.quiet hp { Quiet.refl n st with
          heap := HeapLe.setPlain _ _ _ _ h
          prox := fun hx b ver keys hb => hx b ver keys (by
            by_cases hab : a = b
            · subst hab
              have := (List.getElem?_eq_some_iff.mp h).1
              simp [List.getElem?_set, this] at hb
            · rwa [List.getElem?_set_ne hab] at hb) } rfl hp.own
      · rename_i a _ ver ps h
        split
        · exact throwErr_ok hp _
        · rename_i hr
          split
          · rename_i i hi
            refine proxyWrite_ok hp i v v (fun hd => ?_)
            have := (not_rejects_own hp hr hd).2
            have := propSrc_gt hi; omega
          · exact hid _
      · exact hid _
    · exact throwErr_ok hp _
    · exact hid _
  | set i v =>
    dsimp only
    split
    · exact throwErr_ok hp _
    · rename_i hr
      exact proxyWrite_ok hp i v v (fun hd => (not_rejects_own hp hr hd).2)
  | assign d v => exact assignD_ok hup hp d v
  | update d pre inc =>
    dsimp only
    have h1 := readSig_ok hup hp true (.der d)
    generalize readSig up m true (.der d) st r = o at h1
    split
    · exact ⟨h1.grows, h1.inv, h1.recs, h1.own, h1.der⟩
    · split
      · exact h1.trans (throwErr_ok (h1.pre hp) _)
      · rename_i new _
        have h2 := h1.trans (assignD_ok hup (h1.pre hp) d new)
        exact ⟨h2.grows, h2.inv, h2.recs, h2.own, h2.der⟩
  | obj ps => exact Post.quiet hp (heap_quiet n st _ (by simp)) rfl hp.own
  | state v => exact proxify_ok hp v _
  | signal => exact Post.quiet hp (Quiet.refl n st) rfl hp.own

theorem exec_ok {N : Ora P} {up : Nat → St P → St P} {m : Mode} {n : Nat}
    (hup : ∀ j, m.below j = true → UpOK N up j) : ∀ (c : Code P) (st : St P) (r : Run P), Pre N m n st r →
    Post N m n st r (exec N up m c st r)
  | .ret v, st, r, hp => Post.quiet hp (Quiet.refl n st) rfl hp.own
  | .throw v, st, r, hp => Post.quiet hp (Quiet.refl n st) rfl hp.own
  | .act a k, st, r, hp => by
    have h1 := step_ok hup hp a
    exact h1.trans (exec_ok hup (k (step N up m a st r).res) _ _ (h1.pre hp))
  | .var v k, st, r, hp => by
    obtain ⟨q, ha, ho⟩ := newVar_quiet v st r hp.src
    have h1 : Post N m n st r ⟨(newVar v st r).1, .ok .undef, (newVar v st r).2.2⟩ := by
      refine Post.quiet hp q ha (fun hd i hi => ?_)
      rcases ho i hi with h | h
      · exact hp.own hd i h
      · exact h
    exact h1.trans (exec_ok hup (k (newVar v st r).2.1) _ _ (h1.pre hp))

theorem Pre.start {N : Ora P} (m : Mode) {n : Nat} {st : St P} (hi : Inv N st) (hn : n ≤ st.nsrc) :
    Pre N m n st {} :=
  ⟨hi, fun _ h => absurd h List.not_mem_nil, hn, fun _ _ h => absurd h List.not_mem_nil⟩

/-- The evaluation of derived `k` (step 6 of sec-updatereaction): its function, or the TypeError of a value
  that is not callable. -/
theorem call_ok {N : Ora P} {up : Nat → St P → St P} {k n : Nat} (hup : ∀ j, j < k → UpOK N up j) (f : Decl P)
    {st : St P} (hi : Inv N st) (hn : n ≤ st.nsrc) :
    Eval k n st (call N up k f st).st ∧ Inv N (call N up k f st).st ∧
      RecOK (call N up k f st).st (call N up k f st).run.acc ∧ RecFresh k (call N up k f st).st (call N up k f st).run.acc := by
  have hup' : ∀ j, (Mode.derived k).below j = true → UpOK N up j := fun j h => hup j (below_lt h)
  have hp := Pre.start (N := N) (.derived k) hi hn
  have key : Post N (.derived k) n st {} (call N up k f st) := by
    unfold call
    cases f with
    | expr c => exact exec_ok hup' c st {} hp
    | byFn c => exact exec_ok hup' c st {} hp
    | byVal _ => exact throwErr_ok hp _
  obtain ⟨a, b⟩ := key.der k rfl
  exact ⟨a, key.inv, key.recs, b (fun _ h => absurd h List.not_mem_nil)⟩

/-! ### SetDerivedValue -/

/-- What an evaluation of derived `k` with the completion `res` stores (sec-setderivedvalue,
  derived.equality): one more evaluation, no assigned value, and the result with a newer version, unless it
  is a value strictly equal to the previous one, and then the derived keeps its value and its version. -/
structure Stored (N : Ora P) (k : Nat) (a b : St P) (res : Cmp P) : Prop where
  runs : b.d.runs k = a.d.runs k + 1
  asg : b.d.asg k = false
  last : b.last k = some res
  eq : same N (a.d.dval k) res = true → b.d.dval k = a.d.dval k ∧ b.d.dver k = a.d.dver k
  ne : same N (a.d.dval k) res = false → b.d.dval k = some res ∧ a.d.dver k < b.d.dver k

theorem commit_ok {N : Ora P} {k n : Nat} {o : Out P} (hi : Inv N o.st) (hrec : RecOK o.st o.run.acc)
    (hrf : RecFresh k o.st o.run.acc) (hread : 0 < o.st.rd k ∨ 0 < o.st.asn k)
    (hwhy : o.st.d.dval k = none ∨ o.st.d.force k = true ∨ ∃ e ∈ o.st.d.deps k, e.ver < o.st.d.curVer e.sig) :
    Eval (k + 1) n o.st (commit N k o) ∧ Inv N (commit N k o) ∧ XM.fresh (commit N k o).d (.der k) ∧
      Stored N k o.st (commit N k o) o.res ∧ (commit N k o).d.deps k = o.run.acc ∧
      (commit N k o).heap = o.st.heap := by
  generalize hc : commit N k o = c
  -- the fields of `c`
  have hf : c.d.sval = o.st.d.sval ∧ c.d.sver = o.st.d.sver ∧ c.d.deps = fset o.st.d.deps k o.run.acc ∧
      c.d.asg = fset o.st.d.asg k false ∧ c.d.force = fset o.st.d.force k false ∧
      c.d.runs = fset o.st.d.runs k (o.st.d.runs k + 1) ∧ c.last = fset o.st.last k (some o.res) ∧
      c.rd = o.st.rd ∧ c.asn = o.st.asn ∧ c.cuts = o.st.cuts ∧ c.made = o.st.made ∧ c.nsrc = o.st.nsrc ∧
      c.heap = o.st.heap := by
    subst hc; unfold commit; dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hv : (same N (o.st.d.dval k) o.res = true ∧ c.d.dval = o.st.d.dval ∧ c.d.dver = o.st.d.dver ∧ c.d.wv = o.st.d.wv) ∨
      (same N (o.st.d.dval k) o.res = false ∧ c.d.dval = fset o.st.d.dval k (some o.res) ∧
        c.d.dver = fset o.st.d.dver k (o.st.d.wv + 1) ∧ c.d.wv = o.st.d.wv + 1) := by
    subst hc; unfold commit; dsimp only
    split
    · rename_i h; exact .inl ⟨h, rfl, rfl, rfl⟩
    · rename_i h; exact .inr ⟨by simpa using h, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := hf
  have hwv : o.st.d.wv ≤ c.d.wv := by rcases hv with h | h <;> omega
  have hdk : c.d.dver k ≤ c.d.wv := by
    rcases hv with ⟨_, _, h, h'⟩ | ⟨_, _, h, h'⟩
    · rw [h, h']; exact hi.dverLe k
    · rw [h, h']; simp
  have hdlek : o.st.d.dver k ≤ c.d.dver k := by
    have := hi.dverLe k
    rcases hv with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
    · rw [h]; exact Nat.le_refl _
    · rw [h]; simp; omega
  have hne : ∀ m, m ≠ k → Eq1 m o.st c := by
    intro m hm
    refine ⟨by rw [f6, fset_ne _ _ hm], by rw [f3, fset_ne _ _ hm], by rw [f7, fset_ne _ _ hm], ?_, ?_,
      by rw [f5, fset_ne _ _ hm], by rw [f4, fset_ne _ _ hm]⟩
    · rcases hv with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [h]; rw [fset_ne _ _ hm]
    · rcases hv with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> rw [h]; rw [fset_ne _ _ hm]
  have hcv : ∀ s, o.st.d.curVer s ≤ c.d.curVer s := by
    intro s
    cases s with
    | src i => simp only [XM.DS.curVer]; rw [f2]; exact Nat.le_refl _
    | der m =>
      simp only [XM.DS.curVer]
      by_cases hm : m = k
      · subst hm; exact hdlek
      · rw [(hne m hm).dver]; exact Nat.le_refl _
  have hE : Eval (k + 1) n o.st c := by
    refine ⟨⟨hcv, fun j => by rw [f8]; exact Nat.le_refl _, fun j => by rw [f9]; exact Nat.le_refl _,
      fun j => by rw [f10]; exact Nat.le_refl _, fun j h => by rw [f11]; exact h, by rw [f12]; exact Nat.le_refl _,
      by rw [f13]; exact HeapLe.refl _, fun m => ?_⟩, f2, fun i _ => by rw [f1], fun m hm => hne m (by omega), fun m hm => ?_, f10, f9, f11⟩
    · by_cases hm : m = k
      · subst hm
        refine .inr ⟨by rw [f6]; simp, ?_, fun _ => by rw [f4]; simp⟩
        rcases hwhy with h | h | ⟨e, he, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr ⟨e, he, Nat.lt_of_lt_of_le h (hcv _)⟩))
      · exact .inl (hne m hm).kept
    · by_cases hmk : m = k
      · subst hmk; rw [f6] at hm; simp at hm
      · exact hne m hmk
  have hst : Stored N k o.st c o.res := by
    refine ⟨by rw [f6]; simp, by rw [f4]; simp, by rw [f7]; simp, fun h => ?_, fun h => ?_⟩
    · rcases hv with ⟨_, h1, h2, _⟩ | ⟨h', _⟩
      · exact ⟨by rw [h1], by rw [h2]⟩
      · rw [h] at h'; cases h'
    · rcases hv with ⟨h', _⟩ | ⟨_, h1, h2, _⟩
      · rw [h] at h'; cases h'
      · have := hi.dverLe k
        exact ⟨by rw [h1]; simp, by rw [h2]; simp; omega⟩
  have hdeps : c.d.deps k = o.run.acc := by rw [f3]; simp
  have hsome : c.d.dval k ≠ none := by
    rcases hv with ⟨h, h1, _⟩ | ⟨_, h1, _⟩
    · rw [h1]; intro h'; rw [h'] at h; simp [same] at h
    · rw [h1]; simp
  refine ⟨hE, ?_, ?_, hst, hdeps, f13⟩
  · refine ⟨fun i => by rw [f2]; exact Nat.le_trans (hi.sverLe i) hwv, fun j => ?_, fun j e he => ?_, fun j e he m hm => ?_,
      fun j e he m hm => ?_, fun j => ?_, fun j hj => ?_, fun j r hr ha => ?_,
      fun a ver keys h => by rw [f13] at h; rw [f12]; exact hi.prox a ver keys h⟩
    · by_cases hj : j = k
      · subst hj; exact hdk
      · rw [(hne j hj).dver]; exact Nat.le_trans (hi.dverLe j) hwv
    · by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact Nat.le_trans (hrec e he).1 (hcv _)
      · rw [(hne j hj).deps] at he; exact Nat.le_trans (hi.depLe j e he) (hcv _)
    · by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact (hrf e he).2.2 m hm
      · rw [(hne j hj).deps] at he; exact hi.below j e he m hm
    · rw [f8]
      by_cases hj : j = k
      · subst hj; rw [hdeps] at he; exact (hrec e he).2 m hm
      · rw [(hne j hj).deps] at he; exact hi.seen j e he m hm
    · by_cases hj : j = k
      · subst hj; rw [f6]; simp [hsome]
      · rw [(hne j hj).dval, (hne j hj).runs]; exact hi.none_iff j
    · rw [f8, f9]
      by_cases hjk : j = k
      · subst hjk; exact hread
      · rw [(hne j hjk).runs] at hj; exact hi.why j hj
    · by_cases hj : j = k
      · subst hj
        refine ⟨o.res, hst.last, ?_⟩
        cases h : same N (o.st.d.dval j) o.res
        · have := (hst.ne h).1; rw [hr] at this; exact .inl (Option.some.inj this)
        · have := (hst.eq h).1; rw [hr] at this; rw [← this] at h; exact .inr h
      · rw [(hne j hj).last]
        exact hi.last j r (by rw [← (hne j hj).dval]; exact hr) (by rw [← (hne j hj).asg]; exact ha)
  · rw [XM.fresh_der]
    refine ⟨Option.isSome_iff_ne_none.mpr hsome, by rw [f5]; simp, fun e he => ?_⟩
    rw [hdeps] at he
    obtain ⟨h1, h2, h3⟩ := hrf e he
    have hff := fresh_sig hE h1
    refine ⟨hff.2.trans h2, fun m hm => ⟨h3 m hm, ?_⟩⟩
    have := hff.1; rw [hm] at this; exact this

/-! ### UpdateDerived -/

/-- The two outcomes of UpdateDerived of derived `k` from state `a` to state `b` (sec-updatederived):
  * `kept`: every recorded dependency, brought up to date, has its recorded version, and `k` is the same;
  * `evaluated`: `k` had no value, was `dirty`, or a recorded dependency, brought up to date, has a newer
    version; then its function was called once, in the state `s`, with the completion `res`, and the result
    was stored. -/
inductive Outcome (N : Ora P) (up : Nat → St P → St P) (f : Decl P) (k : Nat) (a b : St P) : Prop
  | kept : Eq1 k a b → a.d.dval k ≠ none → a.d.force k = false →
      (∀ e ∈ a.d.deps k, XM.fresh b.d e.sig ∧ b.d.curVer e.sig = e.ver) → Outcome N up f k a b
  | evaluated (s : St P) : Eval k a.nsrc a s → Inv N s →
      (a.d.dval k = none ∨ a.d.force k = true ∨ ∃ e ∈ a.d.deps k, e.ver < s.d.curVer e.sig) →
      b = commit N k (call N up k f s) → Stored N k a b (call N up k f s).res →
      b.d.deps k = (call N up k f s).run.acc → b.heap = (call N up k f s).st.heap → Outcome N up f k a b

/-- UpdateDerived restricted to the deriveds below `k`, as the evaluation of `k` uses it. -/
def upBelow (g : Graph P) (k : Nat) : Nat → St P → St P := fun j st => if j < k then upd g j st else st

theorem updStep_ok (g : Graph P) {up : Nat → St P → St P} {k : Nat} (hup : ∀ j, j < k → UpOK g.N up j)
    (st : St P) (hi : Inv g.N st) (hr : 0 < st.rd k ∨ 0 < st.asn k) :
    (Eval (k + 1) st.nsrc st (updStep g up k st) ∧ Inv g.N (updStep g up k st) ∧ XM.fresh (updStep g up k st).d (.der k)) ∧
      Outcome g.N up (g.decl k) k st (updStep g up k st) := by
  -- IsDirty
  have hq : let q := (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps up (st.d.deps k) st)
      Eval k st.nsrc st q.2 ∧ Inv g.N q.2 ∧
      (q.1 = false → st.d.dval k ≠ none ∧ st.d.force k = false ∧
        ∀ e ∈ st.d.deps k, XM.fresh q.2.d e.sig ∧ q.2.d.curVer e.sig = e.ver) ∧
      (q.1 = true → st.d.dval k = none ∨ st.d.force k = true ∨ ∃ e ∈ st.d.deps k, e.ver < q.2.d.curVer e.sig) := by
    dsimp only
    split
    · rename_i h
      refine ⟨Eval.refl _ _ st, hi, fun h => (by cases h), fun _ => ?_⟩
      simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rename_i h
      simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, not_or, Bool.not_eq_true] at h
      obtain ⟨a, b, c, d⟩ := checkDeps_ok (N := g.N) (up := up) k st.nsrc (st.d.deps k) st hi (Nat.le_refl _)
        (fun e he m hm => ⟨hi.below k e he m hm, hi.seen k e he m hm, hup m (hi.below k e he m hm)⟩)
      refine ⟨a, b, fun hf => ⟨h.1, h.2, c hf⟩, fun ht => ?_⟩
      obtain ⟨e, he, hne⟩ := d ht
      have h1 := hi.depLe k e he
      have h2 := a.ver e.sig
      exact .inr (.inr ⟨e, he, by omega⟩)
  unfold updStep
  generalize (if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps up (st.d.deps k) st) = q at hq
  obtain ⟨b, s⟩ := q
  dsimp only at hq ⊢
  obtain ⟨hE, hi1, hfalse, htrue⟩ := hq
  have hk0 := hE.above k (Nat.le_refl _)
  cases b with
  | false =>
    obtain ⟨h1, h2, h3⟩ := hfalse rfl
    refine ⟨⟨hE.weaken (by omega) (Nat.le_refl _), hi1, ?_⟩, .kept hk0 h1 h2 h3⟩
    show XM.fresh s.d (.der k)
    rw [XM.fresh_der]
    refine ⟨by rw [hk0.dval]; exact Option.isSome_iff_ne_none.mpr h1, by rw [hk0.force]; exact h2, fun e he => ?_⟩
    rw [hk0.deps] at he
    refine ⟨(h3 e he).2, fun m hm => ⟨hi.below k e he m hm, ?_⟩⟩
    have := (h3 e he).1; rw [hm] at this; exact this
  | true =>
    have hw := htrue rfl
    simp only [↓reduceIte]
    obtain ⟨c1, c2, c3, c4⟩ := call_ok hup (g.decl k) hi1 (n := st.nsrc) hE.nsrc
    have hk1 := c1.above k (Nat.le_refl _)
    have hkk := hk0.trans hk1
    have hread : 0 < (call g.N up k (g.decl k) s).st.rd k ∨ 0 < (call g.N up k (g.decl k) s).st.asn k := by
      rcases hr with h | h
      · exact .inl (Nat.lt_of_lt_of_le h (Nat.le_trans (hE.rd k) (c1.rd k)))
      · exact .inr (Nat.lt_of_lt_of_le h (Nat.le_trans (hE.asn k) (c1.asn k)))
    have hwhy : (call g.N up k (g.decl k) s).st.d.dval k = none ∨ (call g.N up k (g.decl k) s).st.d.force k = true ∨
        ∃ e ∈ (call g.N up k (g.decl k) s).st.d.deps k, e.ver < (call g.N up k (g.decl k) s).st.d.curVer e.sig := by
      rw [hkk.dval, hkk.force, hkk.deps]
      rcases hw with h | h | ⟨e, he, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨e, he, Nat.lt_of_lt_of_le h (c1.ver _)⟩)
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := commit_ok (n := st.nsrc) c2 c3 c4 hread hwhy
    refine ⟨⟨((hE.trans c1).weaken (by omega) (Nat.le_refl _)).trans d1, d2, d3⟩, .evaluated s hE hi1 hw rfl ?_ d5 d6⟩
    exact ⟨by rw [d4.runs, hkk.runs], d4.asg, d4.last, fun h => by rw [← hkk.dval, ← hkk.dver]; exact d4.eq (hkk.dval ▸ h),
      fun h => by rw [← hkk.dver]; exact d4.ne (hkk.dval ▸ h)⟩

/-- **UpdateDerived** (sec-updatederived) of `k` is an evaluation, keeps the invariant, and leaves `k` up to
  date. -/
theorem upd_ok (g : Graph P) (k : Nat) : UpOK g.N (upd g) k := by
  intro st hi hr
  rw [upd_eq]
  exact (updStep_ok g (fun j hj st' hi' hr' => by simp only [hj, ite_true]; exact upd_ok g j st' hi' hr') st hi hr).1
termination_by k

theorem upBelow_ok (g : Graph P) {k j : Nat} (hj : j < k) : UpOK g.N (upBelow g k) j := by
  intro st' hi' hr'; simp only [upBelow, hj, ite_true]; exact upd_ok g j st' hi' hr'

/-- **UpdateDerived evaluates only for a changed dependency** (sec-isdirty, sec-updatederived; derived.memo,
  derived.error, derived.override.reset): its outcome is one of the two of `Outcome`. -/
theorem upd_cases (g : Graph P) (k : Nat) (st : St P) (hi : Inv g.N st) (hr : 0 < st.rd k ∨ 0 < st.asn k) :
    Outcome g.N (upBelow g k) (g.decl k) k st (upd g k st) := by
  rw [upd_eq]
  exact (updStep_ok g (fun j hj => upBelow_ok g hj) st hi hr).2

theorem checkDeps_id {up : Nat → St P → St P} {st : St P} : ∀ (l : List (Dep (Cmp P))),
    (∀ e ∈ l, st.d.curVer e.sig = e.ver ∧ bring up e.sig st = st) → checkDeps up l st = (false, st)
  | [], _ => rfl
  | e :: rest, h => by
    obtain ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    unfold checkDeps
    simp only [h2, h1, ite_true]
    exact checkDeps_id rest (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- UpdateDerived of an up-to-date derived changes nothing. -/
theorem upd_fresh (g : Graph P) (k : Nat) (st : St P) (hf : XM.fresh st.d (.der k)) : upd g k st = st := by
  rw [upd_eq]
  have hf' := hf
  rw [XM.fresh_der] at hf'
  obtain ⟨h1, h2, h3⟩ := hf'
  have hc : ((st.d.dval k).isNone || st.d.force k) = false := by simp [h2, h1]
  unfold updStep
  simp only [hc, Bool.false_eq_true, ite_false]
  rw [checkDeps_id]
  · rfl
  · intro e he
    obtain ⟨hv, hm⟩ := h3 e he
    refine ⟨hv, ?_⟩
    cases hs : e.sig with
    | src i => rfl
    | der m =>
      obtain ⟨hmk, hfm⟩ := hm m hs
      simp only [bring, hmk, ite_true]
      exact upd_fresh g m st hfm
termination_by k

end SvelteReactivity.Pkg05DerivedEffects02
