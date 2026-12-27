/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-12: reactions that read a `Spring` or a `Tween` (lib.motion.spring.reactive,
  lib.motion.tween.reactive), and `Spring.of` and `Tween.of` (lib.motion.spring.of, lib.motion.spring.of-options, lib.motion.tween.of).
  Clause references: those of `Pkg21StdlibMotion12.lean`, sec-legacy-template-expressions, sec-destroyeffect.
-/
import SvelteStdlib.Pkg21StdlibMotion12React

namespace SvelteStdlib
namespace Pkg21StdlibMotion12

open SvelteReactivity (Sig Rx Status fset fset_same fset_ne)
open SvelteReactivity.Pkg07Reactivity09
open Pkg21StdlibMotion01 (Dbl litD)

variable {H : Host}

/-! ### Reading an accessor property -/

theorem step_own {fl : Bool} {a b : St MV} (m : Step cfg fl a b) {r : Nat} {s : Sig} (h : Ev.own r s ∈ b.log) (hs : a.has s = true) :
    Ev.own r s ∈ a.log := by
  have O : ∀ (q : Sig) (x : St MV), a.has q = false → x.log = a.log → Ev.own r s ∈ (ownS q x).log → Ev.own r s ∈ a.log := by
    intro q x hq e hm
    unfold ownS at hm; split at hm
    · simp only [St.emit, List.mem_append, List.mem_singleton, Ev.own.injEq, e] at hm
      rcases hm with hm | ⟨_, hm⟩
      · exact hm
      · rw [hm, hq] at hs; cases hs
    · rwa [e] at hm
  have K : ∀ e : Ev MV, (∀ r s, e ≠ .own r s) → Ev.own r s ∈ a.log ++ [e] → Ev.own r s ∈ a.log := by
    intro e he hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · exact absurd (List.mem_singleton.mp hm).symm (he r s)
  cases m with
  | newSrc v => exact O (.src a.ns) { a with sval := fset a.sval a.ns v, sver := fset a.sver a.ns 0, ns := a.ns + 1 } (by simp [St.has]) rfl h
  | newDer fn => exact O (.der a.nd) { a with ders := fset a.ders a.nd { fn := fn, owner := a.ae }, nd := a.nd + 1 } (by simp [St.has]) rfl h
  | say v => exact K _ (by simp) h
  | beginD d => exact K _ (by simp) h
  | beginE e => exact K _ (by simp) h
  | newEff | kill | prune | takeUsers => exact h
  | attach e => unfold attach at h; split at h <;> exact h
  | record u q hq => unfold record at h; split at h; exact K _ (by simp) h; exact h
  | wr i v => unfold wr at h; rw [(noteWrite_rest i _).2.2.1] at h; exact K (.wrote a.ae i v) (by simp) h
  | endD => unfold endD at h; split at h <;> exact h
  | endE => unfold endE at h; repeat' split at h
            all_goals exact h
  | endErr => unfold endErr at h; repeat' split at h
              all_goals first | exact h | exact K _ (by simp) h
  | drop e => rw [(drop_rest e a).2.2.2.2.2] at h; exact h
  | settle e => rw [(settle_rest e a).2.2.2.2.2] at h; exact h

/-- A run that did not create a source never comes to own it. (sec-reactivity-owned-sources) -/
theorem later_own {a b : St MV} (m : Later cfg a b) {r i : Nat} (hi : i < a.ns) (h : Ev.own r (.src i) ∈ b.log) : Ev.own r (.src i) ∈ a.log := by
  induction m with
  | refl => exact h
  | step m s ih => exact ih (step_own s h (by simp [St.has, Nat.lt_of_lt_of_le hi (later_val m hi).1]))
  | out _ x ih => refine ih ?_; simpa [St.emit] using h
  | abandon _ ih => refine ih ?_; simpa [abandon] using h

/-- **A read of a source makes the reaction depend on it** (sec-get, sec-adddependency): `F` is the innermost run, of any reaction; its function reaches
    a Get of the source `i`, which the run did not create. The program goes on with the value, and in every later state in which
    the dependencies of the reaction are those of this run, the source is one of them. -/
theorem get_depends {n m i : Nat} {p : Prog MV} {k : MV → Prog MV} {st st' : St MV} {F : Run} {rest : List Run} (h : Inv st)
    (hr : st.runs = F :: rest) (ha : Arrives cfg n p st (m + 2) (rd false i k) st') (hi : i < st'.ns) (ho : Ev.own F.id (.src i) ∉ st'.log) :
    go cfg (m + 2) (.exec (rd false i k)) st' = go cfg (m + 1) (.exec (k (st'.sval i))) (record false (.src i) st') ∧
    ∀ b, Later cfg (record false (.src i) st') b →
      (∀ e, (b.effs e).last = some F.id → hasSig (b.effs e).deps (.src i) = true) ∧
      (∀ d, (b.ders d).last = some F.id → hasSig (b.ders d).deps (.src i) = true) := by
  refine ⟨exec_rd hi, fun b hb => ?_⟩
  have hI : Inv st' := ha.steps.inv h
  have hs : Step cfg true st' (record false (.src i) st') := .record false (.src i) (by simp [St.has, hi])
  have hI1 := hs.one.inv hI
  obtain ⟨G, rest', g1, g2, _⟩ := arrive_run hr ha h
  have hread : Ev.read F.id (.src i) false ∈ (record false (.src i) st').log := by
    unfold record; rw [g1]; simp [St.emit, g2]
  have hread' : Ev.read F.id (.src i) false ∈ b.log := owned_derived.later_log hb _ hread
  have hown : Ev.own F.id (.src i) ∉ b.log := by
    intro hc
    have := later_own hb (by rw [(record_mem _ _ _).ns]; exact hi) hc
    exact ho (step_own hs this (by simp [St.has, hi]))
  exact ⟨fun e he => (effect_deps (hb.inv hI1) he _).mpr ⟨hread', hown⟩, fun d hd => (derived_deps (hb.inv hI1) hd _).mpr ⟨hread', hown⟩⟩

/-- **Reading `current`, `target`, `stiffness`, `damping` or `precision` of a `Spring` in a reaction makes the reaction depend on the corresponding
    source** (lib.motion.spring.reactive), for every reaction, at any point of its function, unless its run created the `Spring`. -/
theorem spring_get_depends {n m : Nat} {p : Prog MV} {k : MV → Prog MV} {st st' : St MV} {F : Run} {rest : List Run} {S : SRef}
    (a : Pkg21StdlibMotion07.Slot) (h : Inv st) (hr : st.runs = F :: rest) (ha : Arrives cfg n p st (m + 2) (springGet false S a k) st')
    (hS : S.Ok st') (ho : Ev.own F.id (.src (S.slot a)) ∉ st'.log) :
    go cfg (m + 2) (.exec (springGet false S a k)) st' = go cfg (m + 1) (.exec (k (st'.sval (S.slot a)))) (record false (.src (S.slot a)) st') ∧
    ∀ b, Later cfg (record false (.src (S.slot a)) st') b →
      (∀ e, (b.effs e).last = some F.id → hasSig (b.effs e).deps (.src (S.slot a)) = true) ∧
      (∀ d, (b.ders d).last = some F.id → hasSig (b.ders d).deps (.src (S.slot a)) = true) :=
  get_depends h hr ha (by cases a <;> first | exact hS.cur | exact hS.tgt | exact hS.k | exact hS.c | exact hS.p) ho

/-- **Reading `current` or `target` of a `Tween` in a reaction makes the reaction depend on it** (lib.motion.tween.reactive). -/
theorem tween_get_depends {n m : Nat} {p : Prog MV} {k : MV → Prog MV} {st st' : St MV} {F : Run} {rest : List Run} {T : TRef}
    (a : Pkg21StdlibMotion09.Slot) (h : Inv st) (hr : st.runs = F :: rest) (ha : Arrives cfg n p st (m + 2) (tweenGet false T a k) st')
    (hT : T.Ok st') (ho : Ev.own F.id (.src (T.slot a)) ∉ st'.log) :
    go cfg (m + 2) (.exec (tweenGet false T a k)) st' = go cfg (m + 1) (.exec (k (st'.sval (T.slot a)))) (record false (.src (T.slot a)) st') ∧
    ∀ b, Later cfg (record false (.src (T.slot a)) st') b →
      (∀ e, (b.effs e).last = some F.id → hasSig (b.effs e).deps (.src (T.slot a)) = true) ∧
      (∀ d, (b.ders d).last = some F.id → hasSig (b.ders d).deps (.src (T.slot a)) = true) :=
  get_depends h hr ha (by cases a <;> first | exact hT.cur | exact hT.tgt) ho

/-! ### A run that reads sources first -/

/-- The run `G` has recorded every read of a source with the version that the source has. -/
def Fresh (G : Run) (st : St MV) : Prop := G.own = [] ∧ ∀ q ∈ G.acc, ∀ i, q.sig = .src i → q.ver = st.sver i

theorem recordAll_fresh : ∀ (is : List Nat) {st : St MV} {G : Run} {rest : List Run}, st.runs = G :: rest → Fresh G st →
    ∃ G', (recordAll false is st).runs = G' :: rest ∧ Fresh G' (recordAll false is st) ∧ (∀ s, hasSig G.acc s = true → hasSig G'.acc s = true) ∧
      ∀ i ∈ is, hasSig G'.acc (.src i) = true
  | [], _, G, _, hr, hf => ⟨G, hr, hf, fun _ h => h, by simp⟩
  | i :: is, st, G, rest, hr, hf => by
    obtain ⟨G1, e1, f1, m1, i1⟩ : ∃ G', (record false (.src i) st).runs = G' :: rest ∧ Fresh G' (record false (.src i) st) ∧
        (∀ s, hasSig G.acc s = true → hasSig G'.acc s = true) ∧ hasSig G'.acc (.src i) = true := by
      have hsv := (record_mem false (.src i) st).sver
      unfold record at hsv ⊢
      rw [hr] at hsv ⊢
      dsimp only at hsv ⊢
      refine ⟨_, rfl, ⟨hf.1, ?_⟩, ?_, ?_⟩
      · dsimp only
        intro q hq j hj
        show q.ver = st.sver j
        split at hq
        · exact hf.2 q hq j hj
        · rcases List.mem_append.mp hq with hq | hq
          · exact hf.2 q hq j hj
          · rw [List.mem_singleton] at hq; subst hq; dsimp only at hj; cases hj; rfl
      · dsimp only
        intro s hs; split
        · exact hs
        · rw [hasSig_append, hs]; rfl
      · dsimp only
        split
        · next h => simpa [hf.1] using h
        · simp [hasSig]
    obtain ⟨G2, e2, f2, m2, i2⟩ := recordAll_fresh is e1 f1
    refine ⟨G2, e2, f2, fun s hs => m2 s (m1 s hs), fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact m2 _ i1
    · exact i2 j hj

/-- The state at the end of a run of the effect `c` whose innermost run is `G`. -/
theorem endE_deps {c : Nat} {q : St MV} {G : Run} {rest : List Run} (hr : q.runs = G :: rest) (hx : G.rx = .eff c) :
    ((endE q).effs c).deps = G.acc ∧ (endE q).sval = q.sval ∧ (endE q).sver = q.sver ∧ (endE q).log = q.log := by
  unfold endE; rw [hr]; dsimp only; rw [hx]; simp [fset_same]

/-- What the effect `c` depends on after its last run from the state `a`, which read the sources `is` first. -/
def ReadAt (c : Nat) (is : List Nat) (a s : St MV) : Prop :=
  ∀ i ∈ is, i < a.ns ∧ ∃ q ∈ (s.effs c).deps, q.sig = .src i ∧ q.ver = a.sver i

/-- A complete run of an effect whose function, in the state of the run, first reads the sources `is`: `f` goes on with their values. -/
theorem run_reads {c n : Nat} {fl : Bool} {is : List Nat} {f : List MV → Prog MV} {a s : St MV} {o : Out MV} (hd : (a.effs c).dead = false)
    (hf : fl = true ∨ fresh (a.effs c) = true) (hfn : go cfg n (.exec (a.effs c).fn) (beginE c a) = go cfg n (.exec (readAll false is f)) (beginE c a))
    (h : go cfg (n + 1) (.runE fl c) a = (s, .ok o))
    (hacc : ∀ m q o, go cfg m (.exec (f (is.map a.sval))) (recordAll false is (beginE c a)) = (q, .ok o) →
      Acc (recordAll false is (beginE c a)) q) :
    ∃ m q o', go cfg m (.exec (f (is.map a.sval))) (recordAll false is (beginE c a)) = (q, .ok o') ∧ ReadAt c is a s ∧ s.sval = q.sval ∧
      s.log = q.log := by
  rw [runE_eq hd hf, hfn] at h
  generalize hq : go cfg n (.exec (readAll false is f)) (beginE c a) = r at h
  obtain ⟨q, x | o'⟩ := r
  · cases h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h, _⟩ := h
    have shq := go_shape cfg n (.exec (readAll false is f)) (beginE c a)
    rw [hq] at shq
    obtain ⟨hi, m, _, hg⟩ := readAll_ok is hq
    have hg : go cfg m (.exec (f (is.map a.sval))) (recordAll false is (beginE c a)) = (q, .ok o') := hg
    obtain ⟨G, rest, g1, g2, _⟩ := shq.cons (F := { id := a.nr, rx := .eff c, ae := some c, start := a.wv }) (rest := a.runs) rfl
    simp only [Run.key, Prod.mk.injEq] at g2
    obtain ⟨e1, e2, _, e4⟩ := endE_deps g1 g2.2.1
    obtain ⟨G', r1, r2, _, r4⟩ := recordAll_fresh is (st := beginE c a) (G := { id := a.nr, rx := .eff c, ae := some c, start := a.wv })
      (rest := a.runs) rfl ⟨rfl, by simp⟩
    have ac := hacc m q o' hg
    unfold Acc at ac
    rw [g1, r1] at ac
    simp only [List.map_cons, List.cons.injEq] at ac
    have hsv : (recordAll false is (beginE c a)).sver = a.sver := (recordAll_mem false is (beginE c a)).sver
    refine ⟨m, q, o', hg, fun i hm => ⟨hi i hm, ?_⟩, by rw [← h]; exact e2, by rw [← h]; exact e4⟩
    obtain ⟨p, hp, hs⟩ := hasSig_iff.mp (r4 i hm)
    refine ⟨p, by rw [← h, e1, ac.1]; exact hp, hs, ?_⟩
    rw [r2.2 p hp i hs, hsv]

/-- **After a flush that completes, the last run of a live effect has read the values that the sources still have.** -/
theorem read_current {c n : Nat} {is : List Nat} {a s st st' : St MV} {o : Out MV} (h : Inv st) (hr : st.runs = [])
    (hf : go cfg n .flush st = (st', .ok o)) (hd : (st'.effs c).dead = false) (hk : (st'.effs c).kind ≠ .eager) (hl : (st'.effs c).lost = false)
    (L : LastRun c a s st') (R : ReadAt c is a s) : is.map a.sval = is.map st'.sval := by
  refine List.map_congr_left (fun i hi => ?_)
  obtain ⟨h1, p, hp, hs, hv⟩ := R i hi
  have hc := (flushed_current h hr hf hd hk hl).2 p (L.deps ▸ hp) i hs
  obtain ⟨m, fl, o', _, g⟩ := L.ran
  have : Later cfg a st' := by
    have := (go_steps cfg (m + 1) (.runE fl c) a).later
    rw [g] at this
    exact this.trans L.later
  exact (later_same L.inv this h1 hv hc).symm

/-! ### Template expressions -/

theorem step_eff {fl : Bool} {c : Nat} {a b : St MV} (m : Step cfg fl a b) (hc : c < a.ne) :
    (b.effs c).fn = (a.effs c).fn ∧ (b.effs c).kind = (a.effs c).kind ∧ (b.effs c).parent = (a.effs c).parent ∧ ((a.effs c).begun = true → (b.effs c).begun = true) := by
  have F : ∀ (x : Nat) (r : ER MV), (r.fn = (a.effs x).fn ∧ r.kind = (a.effs x).kind ∧ r.parent = (a.effs x).parent ∧ ((a.effs x).begun = true → r.begun = true)) →
      ((fset a.effs x r c).fn = (a.effs c).fn ∧ (fset a.effs x r c).kind = (a.effs c).kind ∧ (fset a.effs x r c).parent = (a.effs c).parent ∧ ((a.effs c).begun = true → (fset a.effs x r c).begun = true)) := by
    intro x r h
    by_cases e : c = x
    · subst e; rw [fset_same]; exact h
    · rw [fset_ne _ _ e]; exact ⟨rfl, rfl, rfl, id⟩
  have Z : ∀ {q : St MV}, q.effs c = a.effs c → (q.effs c).fn = (a.effs c).fn ∧ (q.effs c).kind = (a.effs c).kind ∧ (q.effs c).parent = (a.effs c).parent ∧
      ((a.effs c).begun = true → (q.effs c).begun = true) := by
    intro q h; rw [h]; exact ⟨rfl, rfl, rfl, id⟩
  cases m with
  | say | prune | takeUsers | beginD => exact Z rfl
  | newSrc | newDer => refine Z ?_; simp only [newSrc, newDer, (ownS_fields _ _).2.2.1]
  | newEff kind fn => refine Z ?_; simp [newEff, fset_ne _ _ (Nat.ne_of_lt hc)]
  | attach e => unfold attach; split <;> first | exact F _ _ ⟨rfl, rfl, rfl, id⟩ | exact Z rfl
  | record u s h => exact Z (by rw [(record_mem u s a).effs])
  | wr j v => unfold wr; rw [(noteWrite_rest j _).1, mark_effs]; split <;> exact ⟨rfl, rfl, rfl, id⟩
  | beginE e => exact F e { a.effs e with status := .clean, begun := true, lost := false } ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | endD => unfold endD; split <;> exact Z rfl
  | endE => unfold endE; repeat' split
            all_goals first | exact Z rfl | exact F _ _ ⟨rfl, rfl, rfl, id⟩
  | endErr => unfold endErr; repeat' split
              all_goals first | exact Z rfl | exact F _ _ ⟨rfl, rfl, rfl, id⟩
  | kill self e => simp only [kill]; split <;> exact ⟨rfl, rfl, rfl, id⟩
  | drop e => unfold drop; split <;> exact Z rfl
  | settle e =>
    unfold settle; split
    · unfold drop; split <;> exact F e { a.effs e with status := .clean } ⟨rfl, rfl, rfl, id⟩
    · exact Z rfl

/-- The function, the kind and the parent of an effect never change. -/
theorem later_eff {c : Nat} {a b : St MV} (m : Later cfg a b) (hc : c < a.ne) :
    (b.effs c).fn = (a.effs c).fn ∧ (b.effs c).kind = (a.effs c).kind ∧ (b.effs c).parent = (a.effs c).parent ∧ ((a.effs c).begun = true → (b.effs c).begun = true) := by
  have : c < b.ne ∧ (b.effs c).fn = (a.effs c).fn ∧ (b.effs c).kind = (a.effs c).kind ∧ (b.effs c).parent = (a.effs c).parent ∧ ((a.effs c).begun = true → (b.effs c).begun = true) := by
    induction m with
    | refl => exact ⟨hc, rfl, rfl, rfl, id⟩
    | step m s ih =>
      obtain ⟨h0, h1, h2, hp, h3⟩ := ih
      obtain ⟨g1, g2, gp, g3⟩ := step_eff s h0
      exact ⟨Nat.lt_of_lt_of_le h0 (Steps.snoc .refl s).kind.1, g1.trans h1, g2.trans h2, gp.trans hp, fun h => g3 (h3 h)⟩
    | out _ x ih => exact ih
    | abandon _ ih =>
      obtain ⟨h0, h1, h2, hp, h3⟩ := ih
      refine ⟨h0, ?_⟩
      rw [abandon_effs]; split <;> exact ⟨h1, h2, hp, h3⟩
  exact this.2

theorem text_reads (u : Bool) (c : Nat) : ∀ (is : List Nat) (st : St MV) (s : Option MV × Bool),
    (recordAll u is st).log.foldl (textStep c) s = st.log.foldl (textStep c) s
  | [], _, _ => rfl
  | i :: is, st, s => by
    show (recordAll u is (record u (.src i) st)).log.foldl _ _ = _
    rw [text_reads u c is]
    unfold record; split
    · simp only [St.emit, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    · rfl

/-- The events after the last run of an effect do not change its text. -/
theorem text_after {c : Nat} {t : Option MV} : ∀ {l : List (Ev MV)}, (∀ r, .start r (.eff c) ∉ l) → l.foldl (textStep c) (t, false) = (t, false)
  | [], _ => rfl
  | e :: l, h => by
    have : textStep c (t, false) e = (t, false) := by
      cases e with
      | start r x =>
        cases x with
        | eff e =>
          have : e ≠ c := fun hc => h r (by rw [hc]; exact List.mem_cons_self)
          simp [textStep, this]
        | der d => rfl
      | _ => rfl
    rw [List.foldl_cons, this]
    exact text_after (fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- The text that a complete run of the effect of an expression tag has written. (sec-legacy-template-expressions) -/
theorem tag_run {c n : Nat} {fl : Bool} {m : Mode} {is : List Nat} {f : List MV → MV} {a s : St MV} {o : Out MV} (hm : m.tracked = true)
    (hd : (a.effs c).dead = false) (hf : fl = true ∨ fresh (a.effs c) = true) (hfn : (a.effs c).fn = tagFn m is f)
    (h : go cfg (n + 1) (.runE fl c) a = (s, .ok o)) :
    ReadAt c is a s ∧ ∀ x, s.log.foldl (textStep c) x = (some (f (is.map a.sval)), false) := by
  have E : ∀ m q o, go cfg m (.exec (.say (f (is.map a.sval)) (.ret undef))) (recordAll false is (beginE c a)) = (q, .ok o) →
      q = (recordAll false is (beginE c a)).emit (.say (f (is.map a.sval))) := by
    intro m q o hg
    match m with
    | 0 => cases hg
    | 1 => cases hg
    | m + 2 =>
      have : go cfg (m + 2) (.exec (.say (f (is.map a.sval)) (.ret undef))) (recordAll false is (beginE c a)) = (_, .ok (.val undef)) :=
        (exec_step rfl).trans (exec_ret m undef _)
      rw [this] at hg; simp only [Prod.mk.injEq] at hg; exact hg.1.symm
  have hfn' : (a.effs c).fn = readAll false is fun vs => .say (f vs) (.ret undef) := by rw [hfn]; unfold tagFn; rw [hm]; rfl
  obtain ⟨m', q, o', g, R, _, g3⟩ := run_reads hd hf (by rw [hfn']) h (fun m q o hg => by rw [E m q o hg]; rfl)
  refine ⟨R, fun x => ?_⟩
  rw [g3, E _ _ _ g]
  simp only [St.emit, List.foldl_append, List.foldl_cons, List.foldl_nil, text_reads]
  simp only [beginE, St.emit, List.foldl_append, List.foldl_cons, List.foldl_nil, textStep, ite_true]

/-- **After a flush that completes, a template expression shows the current values** (lib.motion.spring.reactive, lib.motion.tween.reactive;
    sec-legacy-template-expressions): in runes mode and in an unmarked legacy component, for every program (any handlers, frames, flushes and
    destructions before), every expression over the sources `is`, and every effect of such an expression that is live and whose last run did not
    throw, the text of its node is the expression of the values that the sources have now. -/
theorem tag_shows {st0 st : St MV} (h : Reach H st0) {n : Nat} {o : Out MV} (hf : go cfg n .flush st0 = (st, .ok o)) {c : Nat} {m : Mode}
    {is : List Nat} {f : List MV → MV} (hm : m.tracked = true) (hfn : (st.effs c).fn = tagFn m is f) (hd : (st.effs c).dead = false)
    (hk : (st.effs c).kind = .render) (hb : (st.effs c).begun = true) (hl : (st.effs c).lost = false) :
    textOf c st.log = some (f (is.map st.sval)) := by
  have R := ran_go (c := c) n .flush st0 (last_run h c)
  rw [hf] at R
  obtain ⟨h1, _, h3⟩ := R
  obtain ⟨a, s, L⟩ := h3 (live_lt h1 hd) hb hl
  obtain ⟨n', fl, o', hfl, g⟩ := L.ran
  obtain ⟨r1, r2⟩ := tag_run hm L.live hfl (L.fn.symm.trans hfn) g
  have rc := read_current (reach_inv h) (reach_nil h) hf hd (by rw [hk]; decide) hl L r1
  obtain ⟨l, e, hls⟩ := L.after
  have e : st.log = s.log ++ l := e
  unfold textOf
  rw [e, List.foldl_append, r2, text_after hls, rc]

/-- **A template expression is updated after each frame that changes a value that it reads** (lib.motion.spring.reactive, lib.motion.tween.reactive):
    `st0` is any state that a program reaches, in which the effect `c` of an expression over the sources `is` is live and has run; the frame tasks
    of any objects run at the time `now`, and the flush after the frame completes. Then the text is the expression of the values that the
    sources have after the frame, and if the frame changed one of them, the effect has run again since the frame started. (`hd`, `hl`: the effect
    was not destroyed, and its last run did not throw.) -/
theorem frame_template {st0 st : St MV} (h : Reach H st0) {n0 n : Nat} {now : Dbl} {os : List Obj} {o : Out MV} {is : List Nat}
    (hf : go cfg n .flush (act H n0 st0 (.frame now os)) = (st, .ok o)) {c : Nat} {m : Mode}
    {f : List MV → MV} (hm : m.tracked = true) (hfn : (st0.effs c).fn = tagFn m is f) (hd0 : (st0.effs c).dead = false)
    (hk : (st0.effs c).kind = .render) (hb : (st0.effs c).begun = true) (hl0 : (st0.effs c).lost = false)
    (hd : (st.effs c).dead = false) (hl : (st.effs c).lost = false) :
    textOf c st.log = some (f (is.map st.sval)) ∧
    ((∃ i ∈ is, (act H n0 st0 (.frame now os)).sval i ≠ st0.sval i) →
      ∃ l, st.log = st0.log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ Ev.fail c ∈ l)) := by
  have hI := reach_inv h
  have hlt := live_lt hI hd0
  have hr1 : Reach H (act H n0 st0 (.frame now os)) := h.act _ _
  have hla := act_later H n0 (.frame now os) st0
  have hlb : Later cfg (act H n0 st0 (.frame now os)) st := by
    have := (go_steps cfg n .flush (act H n0 st0 (.frame now os))).later; rw [hf] at this; exact this
  obtain ⟨k1, k2, _, k3⟩ := later_eff (hla.trans hlb) hlt
  refine ⟨?_, ?_⟩
  · exact tag_shows hr1 hf hm (k1.trans hfn) hd (k2.trans hk) (k3 hb) hl
  · rintro ⟨a, ha, hne⟩
    obtain ⟨a0, s0, L⟩ := (last_run h c).2.2 hlt hb hl0
    obtain ⟨n', fl, o', hfl, g⟩ := L.ran
    obtain ⟨r1, _⟩ := tag_run hm L.live hfl (L.fn.symm.trans hfn) g
    obtain ⟨hi, p, hp, hs, _⟩ := r1 a ha
    have hlt0 : a < st0.ns := by
      have : Later cfg a0 st0 := by
        have := (go_steps cfg (n' + 1) (.runE fl c) a0).later
        rw [g] at this
        exact this.trans L.later
      exact Nat.lt_of_lt_of_le hi (later_val this hi).1
    obtain ⟨l, e, w⟩ := changed_reruns hI hlt0 hd0 (by rw [hk]; decide) hl0 (last_run h c).2.1
      (hasSig_iff.mpr ⟨p, L.deps ▸ hp, hs⟩) hla hne (reach_nil hr1) hf
    refine ⟨l, e, ?_⟩
    rcases w with w | w | w
    · exact .inl w
    · rw [w] at hd; cases hd
    · exact .inr w

/-- **`{spring.current}`** (lib.motion.spring.reactive): `frame_template` for an expression over the properties `ps` of a `Spring`. -/
theorem spring_template {st0 st : St MV} (h : Reach H st0) {n0 n : Nat} {now : Dbl} {os : List Obj} {o : Out MV} {S : SRef}
    {ps : List Pkg21StdlibMotion07.Slot} (hf : go cfg n .flush (act H n0 st0 (.frame now os)) = (st, .ok o)) {c : Nat} {m : Mode}
    {f : List MV → MV} (hm : m.tracked = true) (hfn : (st0.effs c).fn = tagFn m (ps.map S.slot) f) (hd0 : (st0.effs c).dead = false)
    (hk : (st0.effs c).kind = .render) (hb : (st0.effs c).begun = true) (hl0 : (st0.effs c).lost = false)
    (hd : (st.effs c).dead = false) (hl : (st.effs c).lost = false) :
    textOf c st.log = some (f (ps.map fun a => st.sval (S.slot a))) ∧
    (.current ∈ ps → (act H n0 st0 (.frame now os)).sval S.cur ≠ st0.sval S.cur →
      ∃ l, st.log = st0.log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ Ev.fail c ∈ l)) := by
  obtain ⟨h1, h2⟩ := frame_template h hf hm hfn hd0 hk hb hl0 hd hl
  refine ⟨by rw [h1, List.map_map]; rfl, fun ha hne => h2 ⟨S.slot .current, List.mem_map_of_mem ha, hne⟩⟩

/-- **`{tween.current}`** (lib.motion.tween.reactive): `frame_template` for an expression over the properties `ps` of a `Tween`. -/
theorem tween_template {st0 st : St MV} (h : Reach H st0) {n0 n : Nat} {now : Dbl} {os : List Obj} {o : Out MV} {T : TRef}
    {ps : List Pkg21StdlibMotion09.Slot} (hf : go cfg n .flush (act H n0 st0 (.frame now os)) = (st, .ok o)) {c : Nat} {m : Mode}
    {f : List MV → MV} (hm : m.tracked = true) (hfn : (st0.effs c).fn = tagFn m (ps.map T.slot) f) (hd0 : (st0.effs c).dead = false)
    (hk : (st0.effs c).kind = .render) (hb : (st0.effs c).begun = true) (hl0 : (st0.effs c).lost = false)
    (hd : (st.effs c).dead = false) (hl : (st.effs c).lost = false) :
    textOf c st.log = some (f (ps.map fun a => st.sval (T.slot a))) ∧
    (.current ∈ ps → (act H n0 st0 (.frame now os)).sval T.cur ≠ st0.sval T.cur →
      ∃ l, st.log = st0.log ++ l ∧ ((∃ r, Ev.start r (.eff c) ∈ l) ∨ Ev.fail c ∈ l)) := by
  obtain ⟨h1, h2⟩ := frame_template h hf hm hfn hd0 hk hb hl0 hd hl
  refine ⟨by rw [h1, List.map_map]; rfl, fun ha hne => h2 ⟨T.slot .current, List.mem_map_of_mem ha, hne⟩⟩

end Pkg21StdlibMotion12
end SvelteStdlib
