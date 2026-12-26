/-
  Annex D.1, package 14-element-directives-06: use.update.deep on the page.

  `lift_exec` relates the run of an operation on state proxies as code of the page (`op`) to the run of
  the program (`Prg.exec`) that the theorems about DeepRead and about the writes speak about.
  `use_update_deep` combines them with the machine of the update effect.

  Clause references: sec-applyaction, sec-deepreadstate, sec-safeequals, use.update.deep.
-/
import SvelteReactivity.Pkg14ElementDirectives06Write

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg14ElementDirectives06

open SvelteReactivity SvelteReactivity.XM SvelteReactivity.StateExt

variable {P : Type} [DecidableEq P] {X R : Type} {g : XGraph (SV P) X R} (h : Host (SV P) X)

theorem curVer_mono {a b c : DS (SV P) X R} (h1 : VerStep a b) (h2 : VerStep b c) {s : Sig}
    (hs : c.curVer s ≠ b.curVer s) : c.curVer s ≠ a.curVer s := by
  have := h2.verFresh s hs
  by_cases hq : b.curVer s = a.curVer s
  · rw [← hq]; exact hs
  · have := h1.srcLe s; have := h1.wv; omega

/-- The memory and the signals after the run of a program: `d` before, `d'` after, `r` the result, and the
  end of the operation writes the memory back. -/
def back (ex : Err → X) {α : Type} (k : α → Code (SV P) X) (tr act : Bool) (r : Res P α) (acc : List (Dep (Except X (SV P)))) (ks : List (Eff (SV P) X))
    (m : Mem (SV P) X R) : Out (SV P) X R :=
  match r with
  | .ok a hp => exec g h tr act (k a) acc ks { m with ds := setS g cell (.mem (endRun hp)) m.ds }
  | .err e hp => ⟨.throw (ex e), acc, ks, { m with ds := setS g cell (.mem (endRun hp)) m.ds }⟩

/-- **A program on the page (`lift`) is the program on the values of the sources**: it ends with the same
  result and the same values; the signals that it reads with Get are the sources that the program
  reads with Get, and a Set of the program that changes a source changes its version. -/
theorem lift_exec (ex : Err → X) {α : Type} (k : α → Code (SV P) X) (tr act : Bool) :
    ∀ (p : Prg (SV P) (Res P α)) (acc : List (Dep (Except X (SV P)))) (ks : List (Eff (SV P) X)) (m : Mem (SV P) X R), XM.Inv g m.ds →
      ∃ ds' acc', ds'.sval = (p.exec g.srcEquals m.ds.sval).2.2 ∧ XM.Inv g ds' ∧ VerStep m.ds ds' ∧
        (∀ s, p.Changes g.srcEquals s m.ds.sval → ds'.curVer (.src s) ≠ m.ds.curVer (.src s)) ∧
        exec g h tr act (lift ex k p) acc ks m = back (g := g) h ex k tr act (p.exec g.srcEquals m.ds.sval).1 acc' ks { m with ds := ds' } ∧
        ∀ s ∈ gets (p.exec g.srcEquals m.ds.sval).2.1, Sig.src s ∈ reads (g := g) act true (lift ex k p) m := by
  intro p
  induction p with
  | ret r =>
    intro acc ks m hi
    refine ⟨m.ds, acc, rfl, hi, VerStep.refl (curVer_le hi), fun _ hc => hc.elim, ?_, fun s hs => by simp [Prg.exec, gets, Prg.Act.tracked] at hs⟩
    cases r <;> rfl
  | get t f ih =>
    intro acc ks m hi
    obtain ⟨ds', acc', h1, h2, h3, h4, h5, h6⟩ := ih (m.ds.sval t) (if tr then recordX acc (.src t) (m.ds.curVer (.src t)) (.ok (m.ds.sval t)) else acc) ks m hi
    refine ⟨ds', acc', h1, h2, h3, h4, h5, fun s hs => ?_⟩
    simp only [Prg.exec, gets, Prg.Act.tracked, List.mem_cons] at hs
    simp only [lift, reads, List.mem_cons]
    rcases hs with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr (h6 s hs)
  | peek t f ih =>
    intro acc ks m hi
    exact ih (m.ds.sval t) acc ks m hi
  | set t v p ih =>
    intro acc ks m hi
    have hs : (setS g t v m.ds).sval = if g.srcEquals t v (m.ds.sval t) = true then m.ds.sval else fset m.ds.sval t v := by
      unfold setS; split <;> rfl
    obtain ⟨ds', acc', h1, h2, h3, h4, h5, h6⟩ := ih acc ks { m with ds := setS g t v m.ds } (setS_inv g hi t v)
    have v1 := set_vs hi t v
    dsimp only at h1 h3 h4 h5 h6
    rw [hs] at h1 h4 h5 h6
    refine ⟨ds', acc', h1, h2, v1.trans h3, fun s hc => ?_, h5, h6⟩
    rcases hc with ⟨rfl, hc⟩ | hc
    · have := set_changes m.ds hi t v hc
      by_cases hq : ds'.curVer (.src t) = (setS g t v m.ds).curVer (.src t)
      · rw [hq]; exact this
      · exact curVer_mono v1 h3 hq
    · exact curVer_mono v1 h3 (h4 s hc)

variable (E : Env P) (D : DOracle)

/-- The update effect of the directive `i` with the parameter expression `pc`, whose state is `u`, ran for
  the last time as follows, and `d` is a later state of the signals: the parameter expression
  evaluated to the JavaScript value `v`, and the deep read of `v` (to the depth `n`) began in the
  memory `hp` with the values `σ`, completed, left the memory `h'`, and read the sources `T` with
  Get. -/
structure LastRun (g : XGraph (SV P) X R) (h : Host (SV P) X) (n : Nat) (i : Nat) (f : SV P) (pc : Code (SV P) X) (u : Upd (SV P) X)
    (v : XJ P) (hp h' : H P) (σ : Nat → SV P) (T : List Nat) (d : DS (SV P) X R) : Prop where
  run : ∃ (m0 m1 : Mem (SV P) X R) (acts : List (Prg.Act (SV P))) (all : List (XJ P)), XM.Inv g m0.ds ∧
    (exec g h true true pc [] [] m1).res.toVal = .ok (.js v) ∧
    σ = (exec g h true true pc [] [] m1).m.ds.sval ∧ σ cell = .mem hp ∧
    (deepReadState E D n v (startRun .effect hp)).exec g.srcEquals σ = (.ok all h', acts, σ) ∧ T = gets acts ∧
    ((∃ fn u1, m1 = m0 ∧ (initUpd g h i fn pc m0).1 = some u1 ∧ u.deps = u1.deps ∧ VerStep (initUpd g h i fn pc m0).2.ds d) ∨
     (∃ u0, m1 = (killL g h u0.kids m0).tick ∧ GoodL m0.ds m0.next u0.kids ∧ u.deps = (rerunUpd g h i f pc u0 m0).1.deps ∧
       VerStep (rerunUpd g h i f pc u0 m0).2.ds d))

variable {E D}

include h in
/-- What the deep read reads is read by the update effect. -/
theorem deep_reads_sig (ex : Err → X) (n : Nat) {m : Mem (SV P) X R} (hi : XM.Inv g m.ds) {v : XJ P} {hp : H P}
    (hc : m.ds.sval cell = .mem hp) {s : Nat} (hs : s ∈ gets ((deepReadState E D n v (startRun .effect hp)).exec g.srcEquals m.ds.sval).2.1) :
    Sig.src s ∈ reads (g := g) true true (deepOf E D ex n (.js v)) m := by
  have : reads (g := g) true true (deepOf E D ex n (.js v)) m =
      reads (g := g) true true (lift ex (fun _ => .ret .missing) (deepReadState E D n v (startRun .effect hp))) m := by
    change reads (g := g) true true (lift ex (fun _ => .ret .missing) (deepReadState E D n v (enter true (memOf (m.ds.sval cell))))) m = _
    rw [hc]; rfl
  rw [this]
  obtain ⟨_, _, _, _, _, _, _, h6⟩ := lift_exec h ex (fun _ : List (XJ P) => .ret .missing) true true _ [] [] m hi
  exact h6 s hs

/-- **A plain array, a function, an EventTarget and a primitive value are not read (use.update.deep).** The
  deep read of such a value makes no signal a dependency of the update effect, so a change of a
  state proxy that it holds does not evaluate the parameter expression again (`use_update_only`). -/
theorem deep_ignored (ex : Err → X) (n : Nat) (tr act : Bool) (acc : List (Dep (Except X (SV P)))) (ks : List (Eff (SV P) X)) (m : Mem (SV P) X R) {v : XJ P} {hp : H P}
    (hc : m.ds.sval cell = .mem hp) (hv : skips E D hp v = true ∨ (isStateProxy E v = false ∧ kindOf E hp.objs v = some .array)) :
    (exec g h tr act (deepOf E D ex n (.js v)) acc ks m).acc = acc ∧ reads (g := g) act tr (deepOf E D ex n (.js v)) m = [] := by
  have e : (enter true (memOf (m.ds.sval cell))).objs = hp.objs := by rw [hc]; rfl
  have hv' : skips E D (enter true (memOf (m.ds.sval cell))) v = true ∨ (isStateProxy E v = false ∧ kindOf E (enter true (memOf (m.ds.sval cell))).objs v = some .array) := by
    rw [skips_same (h := hp) e, e]; exact hv
  have r := deep_ignores (E := E) (D := D) n v (enter true (memOf (m.ds.sval cell))) hv'
  constructor
  · change (exec g h tr act (lift ex (fun _ => .ret .missing) (deepReadState E D n v (enter true (memOf (m.ds.sval cell))))) acc ks m).acc = acc
    rw [r]; rfl
  · change reads (g := g) act tr (lift ex (fun _ => .ret .missing) (deepReadState E D n v (enter true (memOf (m.ds.sval cell))))) m = []
    rw [r]; rfl

/-- A source that the deep read of the last run has read and that has changed since makes the update effect
  stale (`Upd.Changed`). -/
theorem LastRun.changed (hg : g.Acyclic) {ex : Err → X} {n : Nat} (hd : h.deep = deepOf E D ex n) {i : Nat} {f : SV P} {pc : Code (SV P) X} {u : Upd (SV P) X}
    {v : XJ P} {hp h' : H P} {σ : Nat → SV P} {T : List Nat} {d d' : DS (SV P) X R} (hl : LastRun E D g h n i f pc u v hp h' σ T d)
    (hs : VerStep d d') {s : Nat} (ht : s ∈ T) (hc : d'.curVer (.src s) ≠ d.curVer (.src s)) : u.Changed g h i f pc (.src s) d' := by
  obtain ⟨m0, m1, acts, all, hi, e1, e2, e3, e4, e5, e6⟩ := hl.run
  have key : XM.Inv g m1.ds → Sig.src s ∈ reads (g := g) true true (h.deep (.js v)) (exec g h true true pc [] [] m1).m := by
    intro i1
    rw [hd]
    refine deep_reads_sig h ex n (exec_ok h hg true true pc [] [] m1 i1).step.inv (hp := hp) (by rw [← e2]; exact e3) ?_
    rw [← e2, e4, ← e5]; exact ht
  refine ⟨m0, hi, ?_⟩
  rcases e6 with ⟨fn, u1, a1, a2, a3, a4⟩ | ⟨u0, a1, a2, a3, a4⟩
  · subst a1
    refine Or.inl ⟨fn, u1, a2, a3, ?_, a4.trans hs, curVer_mono a4 hs hc⟩
    unfold initReads
    dsimp only
    rw [e1]
    exact List.mem_append_right _ (key hi)
  · subst a1
    refine Or.inr ⟨u0, a2, a3, ?_, a4.trans hs, curVer_mono a4 hs hc⟩
    unfold updReads
    dsimp only
    rw [e1]
    refine List.mem_append_right _ ?_
    split
    · rename_i hx; cases hx
    · rename_i w hx
      cases hx
      exact List.mem_append_left _ (key (killL_ok h hg u0.kids m0 hi a2).1.inv)

/-- The page after the code of a handler that performs the operation `m`: it is `Ready`, its directives are
  the same, and each source that `m` changes has another version. -/
theorem handler_op (hg : g.Acyclic) (ex : Err → X) {p : Page (SV P) X R} (hp : Ready g h p) (m : M P Unit) {h2 : H P}
    (hc : p.m.ds.sval cell = .mem h2) :
    let p' := p.step g h (.handler (op ex false m (fun _ => .ret .missing)))
    Ready g h p' ∧ p'.dirs = p.dirs ∧ VerStep p.m.ds p'.m.ds ∧
      ∀ s, s ≠ cell → (m (endRun h2)).Changes g.srcEquals s p.m.ds.sval → p'.m.ds.curVer (.src s) ≠ p.m.ds.curVer (.src s) := by
  intro p'
  obtain ⟨a1, a2⟩ := step_ok h hg p hp.good hp.exc (.handler (op ex false m (fun _ => .ret .missing)))
  have ds : p'.m.ds = (exec g h false false (op ex false m (fun _ => .ret .missing)) [] [] p.m).m.ds := by
    change (Page.step g h p _).m.ds = _
    unfold Page.step; dsimp only; split <;> rfl
  have dirs : p'.dirs = p.dirs ∧ p'.alive = p.alive := by
    change (Page.step g h p _).dirs = _ ∧ (Page.step g h p _).alive = _
    unfold Page.step; dsimp only; split <;> exact ⟨rfl, rfl⟩
  refine ⟨⟨a1.good, dirs.2.trans hp.alive, a2⟩, dirs.1, a1.step.vs, fun s hcell hs => ?_⟩
  have e : exec g h false false (op ex false m (fun _ => .ret .missing)) [] [] p.m =
      exec g h false false (lift ex (fun _ : Unit => .ret .missing) (m (endRun h2))) [] [] p.m := by
    change exec g h false false (lift ex (fun _ => .ret .missing) (m (enter false (memOf (p.m.ds.sval cell))))) [] [] p.m = _
    rw [hc]; rfl
  obtain ⟨ds', acc', b1, b2, b3, b4, b5, _⟩ := lift_exec h ex (fun _ : Unit => .ret .missing) false false (m (endRun h2)) [] [] p.m hp.good.1
  have hne : ∀ hq : H P, (setS g cell (.mem hq) ds').curVer (.src s) = ds'.curVer (.src s) := fun hq => by
    unfold setS; split
    · rfl
    · simp only [DS.curVer, fset, ite_eq_right hcell]
  rw [ds, e, b5]
  unfold back
  split
  · change (setS g cell _ ds').curVer (.src s) ≠ _
    rw [hne]; exact b4 s hs
  · change (setS g cell _ ds').curVer (.src s) ≠ _
    rw [hne]; exact b4 s hs

/-- Event handlers keep the page `Ready` and its directives, and a source that had another version before
  them has another version after them. -/
theorem handlers_ok (hg : g.Acyclic) : ∀ (cs : List (Code (SV P) X)) {p : Page (SV P) X R}, Ready g h p →
    Ready g h (p.runOps g h (cs.map .handler)) ∧ (p.runOps g h (cs.map .handler)).dirs = p.dirs ∧
      VerStep p.m.ds (p.runOps g h (cs.map .handler)).m.ds
  | [], p, hp => ⟨hp, rfl, VerStep.refl (curVer_le hp.good.1)⟩
  | c :: cs, p, hp => by
    obtain ⟨a1, a2⟩ := step_ok h hg p hp.good hp.exc (.handler c)
    have ha : (p.step g h (.handler c)).dirs = p.dirs ∧ (p.step g h (.handler c)).alive = p.alive := by
      unfold Page.step; dsimp only; split <;> exact ⟨rfl, rfl⟩
    obtain ⟨b1, b2, b3⟩ := handlers_ok hg cs (p := p.step g h (.handler c)) ⟨a1.good, ha.2.trans hp.alive, a2⟩
    exact ⟨b1, b2.trans ha.1, a1.step.vs.trans b3⟩

/-- **use.update.deep.** An action has been applied to a directive with the parameter expression `pc`, and the
  object that it returned has `update`. In its last run the update effect evaluated the parameter to
  the value `v` and read it deeply (`LastRun`). Let `w` be a state proxy that the deep read reached:
  `v` itself, a state proxy that an enumerable property of the object `v` holds, or a value nested in
  such a proxy at any depth (`Reaches`). If an event handler then changes an own String property of `w`
  (`Alters`: an assignment of another value, a new property, a deletion, or an assignment of another
  `length` to an array), and whatever the handlers do after it (`cs`), the next flush, if it does not
  throw, evaluates the parameter expression again, to `v'`, and invokes `update(v')` (always when `v'` is an
  Object, such as `v` itself, `needs_same`).

  `h2` is the memory of the state proxies when the handler runs, and `r2` the record of `w` in it. `hr` and `hk`
  say that the properties of `w` are still those of the last run: a proxy keeps its [[Version]] and
  its sources for ever (sec-state-proxy-records), and a property that was added in between has already
  changed [[Version]]. -/
theorem use_update_deep (hg : g.Acyclic) (hE : ∀ s a b, g.srcEquals s a b = true → a = b) (hl : ∀ a b, h.strictEq a b = true → h.isObj a = h.isObj b)
    (hT : TLaws E.T) (hF : EnvReads E) {ex : Err → X} {n : Nat} (hd : h.deep = deepOf E D ex n)
    {p : Page (SV P) X R} (hp : Ready g h p) {j : Nat} {ref pc : Code (SV P) X} {a : App (SV P) X} {u : Upd (SV P) X}
    (hj : p.dirs[j]? = some (.use ref (some pc), .use (some a))) (hu : a.upd = some u)
    {v : XJ P} {hp0 h' : H P} {σ : Nat → SV P} {T : List Nat} (hlast : LastRun E D g h n j a.f pc u v hp0 h' σ T p.m.ds)
    (hok : Ok E σ (startRun .effect hp0)) (hv : Here E (startRun .effect hp0) v) (hsv : skips E D h' v = false)
    {w : XJ P} {i : Nat} (hw : Reaches E D σ h' v w) (hsw : skips E D h' w = false) (hi : proxyOf E w = some i)
    {h2 : H P} (hc : p.m.ds.sval cell = .mem h2) {r r2 : PR P} (hr' : prxAt h' i = some r) (hr2 : prxAt h2 i = some r2)
    (hr : r2.version = r.version) (hlt : r2.version < h2.nsrc) (hpos : 0 < r2.version ∧ ∀ q ∈ r2.sources, 0 < q.2)
    (hk : ∀ k s, OwnKey E p.m.ds.sval (endRun h2) r2 k → srcOf r2.sources k = some s → OwnKey E σ h' r k ∧ srcOf r.sources k = some s)
    {m : M P Unit} (ha : Alters E p.m.ds.sval (endRun h2) w r2 m) (cs : List (Code (SV P) X)) :
    let p' := (p.step g h (.handler (op ex false m (fun _ => .ret .missing)))).runOps g h (cs.map .handler)
    ∀ {N : Nat}, (p'.flush g h (N + 1)).2.Fine →
      ∃ v' vs m0, VerStep p'.m.ds m0.ds ∧ (exec g h true true pc [] [] m0).res.toVal = .ok v' ∧
        proj j (since p'.m (p'.flush g h (N + 1)).1.m) = trace h j a.f u.prev (v' :: vs) ∧
        (h.isObj v' = true → h.strictEq v' v' = true → .update j a.f v' ∈ since p'.m (p'.flush g h (N + 1)).1.m) := by
  intro p' N hf
  obtain ⟨s, h1, h3⟩ := alters_changes hE E (h := endRun h2) hi hr2 (Or.inl rfl) hlt ha
  have hs : s ∈ T ∧ s ≠ cell := by
    obtain ⟨m0, m1, acts, all, _, _, _, _, e4, e5, _⟩ := hlast.run
    have c := (deep_covers (D := D) hT hF n v hok hv (eq := g.srcEquals)).2
    rw [e4] at c
    obtain ⟨r0, c1, c2, c3⟩ := c.2 all h' rfl hsv w hw hsw i hi
    rw [hr'] at c1; cases c1
    rw [← e5] at c2 c3
    rcases h1 with rfl | ⟨k, h1, h4⟩
    · exact ⟨by rw [hr]; exact c2, Nat.ne_of_gt hpos.1⟩
    · obtain ⟨b1, b2⟩ := hk k s h1 h4
      obtain ⟨s', b3, b4⟩ := c3 k b1 (Or.inr (by rw [b2]; rfl))
      rw [b2] at b3; cases b3
      exact ⟨b4, Nat.ne_of_gt (hpos.2 _ (srcOf_mem' _ _ _ h4))⟩
  obtain ⟨q1, q2, q3, q4⟩ := handler_op h hg ex hp m hc
  obtain ⟨t1, t2, t3⟩ := handlers_ok h hg cs q1
  have hne : p'.m.ds.curVer (.src s) ≠ p.m.ds.curVer (.src s) := by
    have k := q4 s hs.2 h3
    by_cases hq : p'.m.ds.curVer (.src s) = (p.step g h (.handler (op ex false m (fun _ => .ret .missing)))).m.ds.curVer (.src s)
    · rw [hq]; exact k
    · exact curVer_mono q3 t3 hq
  have hch := hlast.changed h hg hd (q3.trans t3) hs.1 hne
  obtain ⟨v', vs, m0, x1, x2, x3, x4, _⟩ := use_update_tracked h hg hl t1 (by rw [t2, q2]; exact hj) hu hch hf
  exact ⟨v', vs, m0, x1, x2, x3, x4⟩

end SvelteReactivity.Pkg14ElementDirectives06
