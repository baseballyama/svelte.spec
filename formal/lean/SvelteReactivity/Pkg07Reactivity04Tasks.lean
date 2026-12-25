/-
  Annex D.1, package 07-reactivity-04: every task of the machine `goB` keeps the invariants (`task_ok`).

  Clause references: sec-runeffect, sec-updatereaction, sec-createeffect, sec-destroyeffect, sec-flushbatch,
  sec-processbatch, sec-flush, sec-invokeerrorboundary, sec-boundaryhandleerror, sec-boundaryfail.
-/
import SvelteReactivity.Pkg07Reactivity04Inv

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity04

open SvelteReactivity SvelteReactivity.XM
open SvelteReactivity.Pkg07Reactivity03 (Q schedule_q ensureBatch_q)

variable {V X R : Type} [Inhabited V] [DecidableEq V] {g : BG V X R} (hg : g.x.Acyclic)
include hg

/-! ### Every task -/

omit hg in
theorem mem_ordered {m : MS V X R} {l : List Nat} {e : Nat} (h : e ∈ l) : e ∈ ordered m l := by
  unfold ordered
  by_cases hp : e ∈ preorder m (2 * m.next + 1) (tops m)
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hp, by simpa using h⟩)
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simpa using hp⟩)

/-- Nothing but events. -/
theorem Bs.log {st : BS V X R} (hb : Bs g st) (l : List (BE X)) : Sm g [] [] st.m st.log st.m (st.log ++ l) :=
  Sm.of_em hg (Em.refl hg hb.good) hb.vi hb.ti rfl ⟨l, rfl⟩

theorem Bs.refl {st : BS V X R} (hb : Bs g st) : Sm g [] [] st.m st.log st.m st.log :=
  Sm.of_em hg (Em.refl hg hb.good) hb.vi hb.ti rfl ⟨[], by simp⟩

theorem Bs.em {st : BS V X R} (hb : Bs g st) {P L : List Nat} {m : MS V X R} (h : Em g P L st.m m) (hk : m.stk.map sk = st.m.stk.map sk)
    (l : List (BE X)) : Sm g P L st.m st.log m (st.log ++ l) := Sm.of_em hg h hb.vi hb.ti hk ⟨l, rfl⟩

theorem Bs.em0 {st : BS V X R} (hb : Bs g st) {P L : List Nat} {m : MS V X R} (h : Em g P L st.m m) (hk : m.stk.map sk = st.m.stk.map sk) :
    Sm g P L st.m st.log m st.log := Sm.of_em hg h hb.vi hb.ti hk ⟨[], by simp⟩

omit hg in
theorem live_of {m : MS V X R} {e : Nat} {r : ER V X} (h : m.effs e = some r) (hd : r.dead = false) : m.live e = true := by
  unfold MS.live; rw [h]; simp [hd]

omit hg in
theorem live_isSome {m : MS V X R} {e : Nat} (h : m.live e = true) : (m.effs e).isSome = true := by
  obtain ⟨r, h, _⟩ := live_some h; simp [h]

/-- The start of a destruction of the children of `e`: they are children no more (steps 1 and 2 of
  sec-destroyeffectchildren). -/
theorem Bs.clear {st : BS V X R} (hb : Bs g st) (e : Nat) (l : List (BE X)) {st1 : BS V X R} (h1 : st1.m = clearKids e st.m)
    (h2 : st1.log = st.log ++ l) (h3 : st1.err = none) :
    Sm g [] [] st.m st.log st1.m st1.log ∧ Bs g st1 ∧ (∀ c ∈ kidsOf st.m e, c < st1.m.next ∧ Un st1.m c) ∧
      ∀ {b : MS V X R} {lb : List (BE X)}, Sm g (kidsOf st.m e) [] st1.m st1.log b lb → Sm g [] [] st.m st.log b lb := by
  have h := hb.em hg (clearKids_em hg hb.good e) (by rw [clearKids_stk]) l
  rw [← h1, ← h2] at h
  refine ⟨h, h.bs hb h3, fun c hc => ⟨Nat.lt_of_lt_of_le (kidsOf_lt hb.good hb.ti hc) h.pg.next, ?_⟩, fun k => ?_⟩
  · rw [h1]; exact (clearKids_un hb.ti e c hc).1
  · exact ((h.weaken (fun _ h => by cases h) (fun _ h => h)).trans k).drop (fun c hc => (clearKids_un hb.ti e c hc).2)
      (fun _ h => by cases h) hb.good

omit hg in
theorem topEff_isSome {st : BS V X R} (hb : Bs g st) {p : Nat} (h : topEff st.m = some p) : (st.m.effs p).isSome = true := by
  unfold topEff at h
  cases hk : st.m.stk with
  | nil => rw [hk] at h; cases h
  | cons f fs => rw [hk] at h; cases h; exact hb.stk f.e (by rw [hk]; simp)

/-- The rest of a function: what a step inside it and the rest guarantee together. -/
theorem exec_trans {p : BP V X} {st st1 s : BS V X R} (h : Pg g [] [] st.m st.log st1.m st1.log)
    (hh : ∀ Z, Hl [] Z Z st.m st.log st1.m st1.log) (hf : st1.m.frames = st.m.frames)
    (hk : (st1.m.stk.map sk).tail = (st.m.stk.map sk).tail) (he : st1.m.stk.map Fr.e = st.m.stk.map Fr.e)
    (k : Post g (.exec p) st1 s) {p' : BP V X} : Post g (.exec p') st s := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  refine ⟨h.trans k1, fun Z => (hh Z).trans (k2 Z) h.log k1.log, k3.trans hk, k4.trans hf, fun f fs hs => ?_⟩
  rw [hs] at he
  cases hs1 : st1.m.stk with
  | nil => rw [hs1] at he; cases he
  | cons f1 fs1 =>
    rw [hs1] at he; simp only [List.map_cons, List.cons.injEq] at he
    rw [← he.1]; exact k5 f1 fs1 hs1

theorem exec_sm {p p' : BP V X} {st st1 s : BS V X R} (h : Sm g [] [] st.m st.log st1.m st1.log)
    (k : Post g (.exec p) st1 s) : Post g (.exec p') st s :=
  exec_trans hg h.pg h.held h.frames (by rw [h.stk]) (sk_e h.stk) k

omit hg in
theorem sm_stk {st st1 : BS V X R} {P L : List Nat} (h : Sm g P L st.m st.log st1.m st1.log) (hs : st.m.stk ≠ []) : st1.m.stk ≠ [] := by
  intro h'; have := h.stk; rw [h'] at this; simp at this; exact hs this

/-- **What every task guarantees** (sec-reactivity-errors): see `Post`. -/
theorem step_ok (t : T V X) (st : BS V X R) (hj : Bs g st ∧ Pre t st) :
    (stepB g t st).All (fun t st => Bs g st ∧ Pre t st) (Post g) (Post g t st) := by
  obtain ⟨hb, hp⟩ := hj
  have r0 := hb.refl hg
  cases t with
  | invoke x a =>
    rw [step_invoke]; cases a with
    | none => exact ⟨⟨hb, trivial⟩, fun s h => h⟩
    | some e => dsimp only; split
                · exact r0
                · exact ⟨⟨hb, trivial⟩, fun s h => h⟩
  | up x a =>
    rw [step_up]; cases a with
    | none => exact r0
    | some e =>
      dsimp only; split
      · split
        · simp only [all_bind, all_perform]
          refine ⟨⟨hb, trivial⟩, fun s h => ?_⟩
          have h : Sm g [] [] st.m st.log s.m s.log := h
          split
          · exact h
          · exact ⟨⟨h.bs (s := s.throwing none) hb rfl, trivial⟩, fun s' h' => h.trans h'⟩
        · exact r0
      · exact ⟨⟨hb, trivial⟩, fun s h => h⟩
  | handle b x =>
    rw [step_handle]; dsimp only
    obtain ⟨_, h2, h3, h4⟩ := hb.clear hg b [.pass b x] (st1 := (st.emit (.pass b x)).up (clearKids b)) rfl rfl hb.err
    have fail : Post g (.handle b x) st ((st.emit (.pass b x)).throwing (some x)) := hb.log hg [.pass b x]
    split
    · split
      · simp only [all_seqE, all_perform, all_done]
        exact ⟨⟨h2, h3⟩, fun s h => ⟨fun _ => h4 h, fun _ => h4 h⟩⟩
      · exact fail
    · exact fail
  | tear e =>
    rw [step_tear]; split
    · exact r0
    · rename_i r hr
      dsimp only; split
      · have h := hb.em hg (teardownE_em hg hb.good e) (teardownE_sk e st.m) [.td e]
        split
        · exact ⟨⟨h.bs (s := (st.up (teardownE g.mg e)).emit (.td e)) hb hb.err, trivial⟩, fun s h' => h.trans h'⟩
        · exact h
      · exact r0
  | kids cs =>
    rw [step_kids]; cases cs with
    | nil => exact r0
    | cons c cs =>
      have hc := hp c (by simp)
      have hcs : ∀ c' ∈ cs, c' < st.m.next ∧ Un st.m c' := fun c' h => hp c' (by simp [h])
      dsimp only; split
      · have em := detach_em hg hb.good c hc.2
        have h := hb.em0 hg em (by rw [detach_stk])
        refine ⟨⟨h.bs (s := st.up (detach c)) hb hb.err, fun c' h' => ⟨Nat.lt_of_lt_of_le (hcs c' h').1 h.pg.next, em.un hb.ti c' (by simp) (hcs c' h').2⟩⟩,
          fun s h' => ?_⟩
        exact (h.weaken (fun x hx => by simp at hx; simp [hx]) (fun _ h => h)).trans (Sm.weaken h' (fun x hx => List.mem_cons_of_mem _ hx) (fun _ h => h))
      · simp only [all_seqE, all_perform]
        refine ⟨⟨hb, trivial⟩, fun s h => ?_⟩
        have h : Sm g [] [] st.m st.log s.m s.log := h
        have hw : Sm g (c :: cs) [] st.m st.log s.m s.log := h.weaken (fun _ h => by cases h) (fun _ h => h)
        refine ⟨fun _ => hw, fun he => ⟨⟨h.bs hb he, fun c' h' => ⟨Nat.lt_of_lt_of_le (hcs c' h').1 h.pg.next, h.pg.un c' (hcs c' h').1 (by simp) (hcs c' h').2⟩⟩, fun s' h' => ?_⟩⟩
        exact hw.trans (Sm.weaken h' (fun x hx => List.mem_cons_of_mem _ hx) (fun _ h => h))
  | destroy e =>
    rw [step_destroy]; split
    · obtain ⟨_, h2, h3, h4⟩ := hb.clear hg e [] (st1 := { st with m := clearKids e st.m, dying := fset st.dying e true }) rfl (by simp) hb.err
      simp only [all_seqE, all_perform, all_done]
      refine ⟨⟨h2, h3⟩, fun s h => ⟨fun _ => h4 h, fun he => ?_⟩⟩
      have k := h4 h
      refine ⟨⟨k.bs hb he, trivial⟩, fun s' h' => ⟨fun _ => k.trans h', fun he' => ?_⟩⟩
      have k' := k.trans h'
      have b' := k'.bs hb he'
      exact k'.trans (b'.em0 hg (markDead_em hg b'.good e) (congrArg (List.map sk) (markDead_stk e _)))
    · exact r0
  | run e =>
    rw [step_run]; split
    · rename_i hl
      obtain ⟨_, h2, h3, h4⟩ := hb.clear hg e [] (st1 := st.up (clearKids e)) rfl (by simp [BS.up]) hb.err
      simp only [all_seqE, all_perform]
      refine ⟨⟨h2, h3⟩, fun s h => ⟨fun he => ?_, fun he => ?_⟩⟩
      · have k := h4 h; exact ⟨k.pg, k.stk, k.frames, fun h => absurd h he⟩
      have k := h4 h
      refine ⟨⟨k.bs hb he, trivial⟩, fun s' h' => ⟨fun he' => ?_, fun he' => ?_⟩⟩
      · have k := k.trans h'; exact ⟨k.pg, k.stk, k.frames, fun h => absurd h he'⟩
      have k := k.trans h'
      have b := k.bs hb he'
      have dead : ∀ r, s'.m.effs e = some r → r.dead = true → Post g (.run e) st s' := fun r hr hd =>
        ⟨k.pg, k.stk, k.frames, fun _ Z x deps hx hh => by
          rcases k.held (e :: Z) x deps hx hh with h | h
          · obtain ⟨q, h1, h2⟩ := h
            by_cases hxe : x = e
            · subst hxe; rw [hr] at h1; cases h1; exact .inl ⟨r, hr, .inl hd⟩
            · exact .inl ⟨q, h1, h2.imp id (fun ⟨a, c, d⟩ => ⟨a, c, fun h => (d h).imp id (fun h => (List.mem_cons.mp h).resolve_left hxe)⟩)⟩
          · exact .inr h⟩
      split
      · rename_i hn
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (live_isSome hl)
        obtain ⟨r', h1, _⟩ := k.pg.eff e r hr
        rw [hn] at h1; cases h1
      · rename_i r hr
        split
        · rename_i hd; exact dead r hr hd
        · obtain ⟨p1, p2, p3, p4⟩ := startRun_pg hg b.good b.vi b.ti hr s'.log
          have p := k.pg.trans p1
          refine ⟨⟨⟨p1.good, p1.vi, p1.ti, fun x hx => ?_, he'⟩, ?_⟩, fun s2 h2 => ?_⟩
          · have hx : x ∈ (startRun g.mg e s'.m).stk.map Fr.e := hx
            have e1 : (startRun g.mg e s'.m).stk.map Fr.e = e :: s'.m.stk.map Fr.e := by
              have := congrArg (List.map Prod.fst) p3
              simpa [List.map_map, Function.comp_def, sk] using this
            rw [e1] at hx
            have old : (s'.m.effs x).isSome = true := by
              rcases List.mem_cons.mp hx with hx | hx
              · subst hx; simp [hr]
              · exact b.stk x hx
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp old
            obtain ⟨q', h1, _⟩ := p1.eff x q hq
            show ((startRun g.mg e s'.m).effs x).isSome = true
            rw [h1]; rfl
          · intro h'
            have h' : (startRun g.mg e s'.m).stk = [] := h'
            rw [h'] at p3; cases p3
          · obtain ⟨q1, q2, q3, q4, _⟩ := h2
            refine ⟨p.trans q1, ?_, q4.trans (p2.trans k.frames), fun _ Z => ?_⟩
            · rw [q3]; show ((startRun g.mg e s'.m).stk.map sk).tail = _; rw [p3]; exact k.stk
            · exact ((k.held (e :: Z)).trans (p4 (e :: Z) Z (fun x hx => List.mem_cons.mp hx)) k.pg.log p1.log).trans (q2 Z) p.log q1.log
    · rename_i hl
      refine ⟨r0.pg, r0.stk, r0.frames, fun _ Z x deps _ hh => .inl ?_⟩
      obtain ⟨q, h1, h2⟩ := hh
      by_cases hxe : x = e
      · subst hxe
        refine ⟨q, h1, .inl ?_⟩
        unfold MS.live at hl; rw [h1] at hl; simpa using hl
      · exact ⟨q, h1, h2.imp id (fun ⟨a, c, d⟩ => ⟨a, c, fun h => (d h).imp id (fun h => (List.mem_cons.mp h).resolve_left hxe)⟩)⟩
  | exec p =>
    cases p with
    | ret td tx =>
      rw [step_ret]; split
      · rename_i h; exact absurd h hp
      · rename_i f fs hs
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb.stk f.e (by rw [hs]; simp))
        split
        · rename_i hd
          have hd : r.dead = true := by unfold MS.dead at hd; rw [hr] at hd; exact hd
          obtain ⟨p1, p2, p3, p4, p5⟩ := commitRun_pg hg hb.good hb.vi hb.ti hs hr none (fun _ => rfl) st.log
          have base : Post g (.exec (.ret td tx)) st (st.up (commitRun g.mg none)) :=
            ⟨p1, p4, by rw [hs]; exact p3, p2, fun f' fs' h' => by rw [hs] at h'; cases h'; exact p5⟩
          have hb1 : Bs g (st.up (commitRun g.mg none)) := Bs.of hb p1 (fun x hx => by
            have hx : x ∈ (commitRun g.mg none st.m).stk.map Fr.e := hx
            rw [sk_e p3] at hx; rw [hs]; exact List.mem_cons_of_mem _ hx) hb.err
          have add : ∀ s, Sm g [] [] (st.up (commitRun g.mg none)).m (st.up (commitRun g.mg none)).log s.m s.log → Post g (.exec (.ret td tx)) st s := by
            intro s h
            obtain ⟨b1, b2, b3, b4, b5⟩ := base
            exact ⟨b1.trans h.pg, fun Z => (b2 Z).trans (h.held Z) b1.log h.pg.log, h.stk.trans b3, h.frames.trans b4,
              fun f' fs' h' => h.pg.rd f'.e (by simp) (b5 f' fs' h')⟩
          cases td with
          | none => exact base
          | some ws =>
            dsimp only
            have h := hb1.em hg (wrList_em hg hb1.good ws) (wrList_sk ws _) [.td f.e]
            cases tx with
            | none => exact add _ h
            | some x => exact ⟨⟨h.bs (s := ((st.up (commitRun g.mg none)).up (wrList g.mg ws)).emit (.td f.e)) hb1 hb1.err, trivial⟩, fun s h' => add s (h.trans h')⟩
        · rename_i hd
          obtain ⟨p1, p2, p3, p4, p5⟩ := commitRun_pg hg hb.good hb.vi hb.ti hs hr td
            (fun h => absurd (by unfold MS.dead; rw [hr]; exact h) hd) st.log
          exact ⟨p1, p4, by rw [hs]; exact p3, p2, fun f' fs' h' => by rw [hs] at h'; cases h'; exact p5⟩
    | throw x =>
      rw [step_throw]; split
      · rename_i h; exact absurd h hp
      · rename_i f fs hs
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hb.stk f.e (by rw [hs]; simp))
        obtain ⟨p1, p2, p3, _, _, p4, ⟨r', p5, p6, p7, _⟩, _⟩ := popRun_pg hg hb.good hb.vi hb.ti hs hr st.log
        have rd : RD (popRun st.m) f.e := ⟨r', p5, by
          cases hd : r.dead with
          | true => exact .inr (p6.trans hd)
          | false => exact .inl (p7 hd).1⟩
        have base : Post g (.exec (.throw x)) st (st.up popRun) :=
          ⟨p1, p4, by rw [hs]; exact congrArg (List.map sk) p3, p2, fun f' fs' h' => by rw [hs] at h'; cases h'; exact rd⟩
        split
        · have hb1 : Bs g (st.up popRun) := Bs.of hb p1 (fun y hy => by
            have hy : y ∈ (popRun st.m).stk.map Fr.e := hy
            rw [p3] at hy; rw [hs]; exact List.mem_cons_of_mem _ hy) hb.err
          refine ⟨⟨hb1, trivial⟩, fun s h => ?_⟩
          have h : Sm g [] [] (st.up popRun).m (st.up popRun).log s.m s.log := h
          obtain ⟨b1, b2, b3, b4, b5⟩ := base
          exact ⟨b1.trans h.pg, fun Z => (b2 Z).trans (h.held Z) b1.log h.pg.log, h.stk.trans b3, h.frames.trans b4,
            fun f' fs' h' => h.pg.rd f'.e (by simp) (b5 f' fs' h')⟩
        · exact base
    | read s k =>
      rw [step_read]
      have em := readE_em hg hb.good (tracksTop g.mg st.m) s
      have h := Pg.of_em hg (la := st.log) (lb := st.log) em hb.vi hb.ti ⟨[], by simp⟩
      have hk : ((readE g.mg (tracksTop g.mg st.m) s st.m).1.stk.map sk).tail = (st.m.stk.map sk).tail := by
        cases hs : st.m.stk with
        | nil => exact absurd hs hp
        | cons f fs => rw [readE_sk _ s st.m hs]; rfl
      refine ⟨⟨Bs.of (s := { st with m := (readE g.mg (tracksTop g.mg st.m) s st.m).1 }) hb h (fun x hx => by
        have hx : x ∈ (readE g.mg (tracksTop g.mg st.m) s st.m).1.stk.map Fr.e := hx
        rw [em.keep.stk] at hx; exact hx) hb.err, fun h' => ?_⟩, fun s' h' => exec_trans hg h (fun Z x deps _ hh => .inl (em.held hh)) em.keep.frames hk em.keep.stk h'⟩
      have h' : (readE g.mg (tracksTop g.mg st.m) s st.m).1.stk = [] := h'
      have := em.keep.stk; rw [h'] at this; simp at this; exact hp this
    | readU s k =>
      rw [step_readU]
      have em := readE_em hg hb.good false s
      have h := hb.em0 hg em (by
        cases hs : st.m.stk with
        | nil => exact absurd hs hp
        | cons f fs => rw [readE_sk _ s st.m hs]; rfl)
      exact ⟨⟨h.bs (s := { st with m := (readE g.mg false s st.m).1 }) hb hb.err, sm_stk (st1 := { st with m := (readE g.mg false s st.m).1 }) h hp⟩,
        fun s' h' => exec_sm hg (st1 := { st with m := (readE g.mg false s st.m).1 }) h h'⟩
    | write i v next =>
      rw [step_write]
      have h := hb.em0 hg (wr_em hg hb.good (tracksTop g.mg st.m) i v) (wr_sk _ _ _ _)
      exact ⟨⟨h.bs (s := st.up (fun m => wr g.mg (tracksTop g.mg m) m i v)) hb hb.err, sm_stk (st1 := st.up (fun m => wr g.mg (tracksTop g.mg m) m i v)) h hp⟩,
        fun s' h' => exec_sm hg (st1 := st.up (fun m => wr g.mg (tracksTop g.mg m) m i v)) h h'⟩
    | assign d v next =>
      rw [step_assign]
      have h := hb.em0 hg (asgE_em hg hb.good d v) (asgE_sk _ _ _)
      exact ⟨⟨h.bs (s := st.up (asgE g.mg d v)) hb hb.err, sm_stk (st1 := st.up (asgE g.mg d v)) h hp⟩,
        fun s' h' => exec_sm hg (st1 := st.up (asgE g.mg d v)) h h'⟩
    | spawn t k =>
      rw [step_exec_spawn]; simp only [all_bind, all_perform]
      refine ⟨⟨hb, ?_⟩, fun s h => ?_⟩
      · cases ht : topEff st.m with
        | none => trivial
        | some p => exact topEff_isSome hb ht
      have h : Sm g [] [] st.m st.log s.m s.log := h
      exact ⟨⟨h.bs (s := s.throwing none) hb rfl, sm_stk (st1 := s.throwing none) h hp⟩, fun s' h' => exec_sm hg (st1 := s.throwing none) h h'⟩
    | destroy e k =>
      rw [step_exec_destroy]; simp only [all_bind, all_perform]
      refine ⟨⟨hb, trivial⟩, fun s h => ?_⟩
      have h : Sm g [] [] st.m st.log s.m s.log := h
      exact ⟨⟨h.bs (s := s.throwing none) hb rfl, sm_stk (st1 := s.throwing none) h hp⟩, fun s' h' => exec_sm hg (st1 := s.throwing none) h h'⟩
    | flush k =>
      rw [step_exec_flush]; simp only [all_bind, all_perform]
      refine ⟨⟨hb, trivial⟩, fun s h => ?_⟩
      have h : Sm g [] [] st.m st.log s.m s.log := h
      exact ⟨⟨h.bs (s := s.throwing none) hb rfl, sm_stk (st1 := s.throwing none) h hp⟩, fun s' h' => exec_sm hg (st1 := s.throwing none) h h'⟩
  | spawn par t =>
    rw [step_spawn]; dsimp only
    obtain ⟨p1, p2, p3, p4, p5⟩ := createP_pg hg hb.good hb.vi hb.ti par t (fun p h => by subst h; exact hp) st.log
    have c0 : Sm g [] [] st.m st.log (createP par t st.m) st.log := ⟨p1, p2, rfl, rfl⟩
    have b0 : Bs g (st.up (createP par t)) := c0.bs (s := st.up (createP par t)) hb hb.err
    have fin : ∀ {b : MS V X R} {lb : List (BE X)}, Sm g [] [st.m.next] st.m st.log b lb → Sm g [] [] st.m st.log b lb := fun h =>
      h.drop (fun _ h => by cases h) (fun c hc => by simp at hc; omega) hb.good
    have wk : ∀ {a b : MS V X R} {la lb : List (BE X)}, Sm g [] [] a la b lb → Sm g [] [st.m.next] a la b lb := fun h =>
      h.weaken (fun _ h => h) (fun _ h => by cases h)
    split
    · have k1 := b0.em0 hg (ensureBatch_em hg b0.good) (by rw [ensureBatch_stk])
      have b1 : Bs g ((st.up (createP par t)).up ensureBatch) := k1.bs (s := (st.up (createP par t)).up ensureBatch) b0 b0.err
      have k2 := b1.em0 hg (schedule_em hg b1.good st.m.next) (by rw [schedule_stk])
      have b2 : Bs g (((st.up (createP par t)).up ensureBatch).up (fun m => schedule m st.m.next)) := k2.bs (s := ((st.up (createP par t)).up ensureBatch).up (fun m => schedule m st.m.next)) b1 b1.err
      have heff : (schedule (ensureBatch (createP par t st.m)) st.m.next).effs st.m.next = some ⟨t, par, [], [], false, false, false, none, 0, false⟩ := by
        rw [(schedule_q _ _).effs, (ensureBatch_q _).effs]; exact p5
      rename_i hk
      have k3 := b2.em0 hg (attachB_em hg b2.good heff (.inr (.inr hk)) (fun p h => (b2.ti.lt st.m.next _ p heff h).1)) (by rw [attachB_stk])
      exact fin ((wk ((c0.trans k1).trans k2)).trans k3)
    · obtain ⟨q1, q2, q3, q4⟩ := startRun_pg hg (m := createP par t st.m) b0.good b0.vi b0.ti p5 st.log
      have eS : (startRun g.mg st.m.next (createP par t st.m)).stk.map Fr.e = st.m.next :: st.m.stk.map Fr.e := by
        have := congrArg (List.map Prod.fst) q3
        rw [List.map_map] at this; exact this.trans (by simp [List.map_map, Function.comp_def, sk, createP])
      simp only [all_bind, all_perform]
      refine ⟨⟨⟨q1.good, q1.vi, q1.ti, fun x hx => ?_, hb.err⟩, fun h => ?_⟩, fun s h => ?_⟩
      · have hx : x ∈ (startRun g.mg st.m.next (createP par t st.m)).stk.map Fr.e := hx
        rw [eS] at hx
        have old : ((createP par t st.m).effs x).isSome = true := by
          rcases List.mem_cons.mp hx with hx | hx
          · subst hx; rw [p5]; rfl
          · exact b0.stk x hx
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp old
        obtain ⟨q', h1, _⟩ := q1.eff x q hq
        show ((startRun g.mg st.m.next (createP par t st.m)).effs x).isSome = true
        rw [h1]; rfl
      · have h : (startRun g.mg st.m.next (createP par t st.m)).stk = [] := h
        rw [h] at eS; cases eS
      obtain ⟨u1, u2, u3, u4, u5⟩ := h
      have u1 : Pg g [] [] (startRun g.mg st.m.next (createP par t st.m)) (st.log ++ [.run st.m.next]) s.m s.log := u1
      have pg2 := q1.trans u1
      have r1 : RD s.m st.m.next := by
        cases hs : (startRun g.mg st.m.next (createP par t st.m)).stk with
        | nil => rw [hs] at eS; cases eS
        | cons f fs => rw [hs] at eS; simp at eS; rw [← eS.1]; exact u5 f fs hs
      have c1 : Sm g [] [] st.m st.log s.m s.log := by
        refine ⟨p1.trans pg2, fun Z => ((p2 Z).trans (q4 Z Z (fun _ h => .inr h)) p1.log q1.log).trans (u2 Z) (p1.trans q1).log u1.log, ?_, u4.trans q2⟩
        rw [u3]; show ((startRun g.mg st.m.next (createP par t st.m)).stk.map sk).tail = _; rw [q3]; rfl
      have un1 : Un s.m st.m.next := pg2.un st.m.next p4 (by simp) p3
      have att : ∀ (s2 : BS V X R), Sm g [] [st.m.next] st.m st.log s2.m s2.log → Bs g s2 → RD s2.m st.m.next →
          Sm g [] [] st.m st.log (attachB st.m.next s2.m) s2.log := by
        intro s2 h2 hb2 ⟨rc, h3, h4⟩
        exact fin (h2.trans (hb2.em0 hg (attachB_em hg hb2.good h3 (h4.imp id .inl) (fun p h => (hb2.ti.lt _ _ p h3 h).1)) (by rw [attachB_stk])))
      split
      · rename_i he
        exact att s (wk c1) (c1.bs hb he) r1
      · rename_i x he
        have b1 : Bs g (s.throwing none) := c1.bs (s := s.throwing none) hb rfl
        split
        · have k1 := setRan_sm hg b1.good b1.vi b1.ti st.m.next un1 false s.log
          have c2 := (wk c1).trans k1
          have b2 : Bs g ((s.throwing none).up (setRan st.m.next false)) := k1.bs (s := (s.throwing none).up (setRan st.m.next false)) b1 rfl
          have un2 : Un (setRan st.m.next false s.m) st.m.next := by
            intro p q hq hc
            unfold setRan at hq
            obtain ⟨rc, h3, _⟩ := r1
            rw [h3] at hq; simp only [oset] at hq
            split at hq
            · rename_i h; subst h; cases hq; exact un1 _ rc h3 hc
            · exact un1 p q hq hc
          simp only [all_bind, all_perform]
          refine ⟨⟨b2, trivial⟩, fun s2 h2 => ?_⟩
          have h2 : Sm g [] [] (setRan st.m.next false s.m) s.log s2.m s2.log := h2
          have c3 := c2.trans (wk h2)
          have hlt : st.m.next < s.m.next := Nat.lt_of_lt_of_le p4 pg2.next
          have hlt' : st.m.next < (setRan st.m.next false s.m).next := Nat.lt_of_lt_of_le hlt k1.pg.next
          split
          · rename_i he2
            have b3 := h2.bs (st := (s.throwing none).up (setRan st.m.next false)) b2 he2
            have un3 : Un s2.m st.m.next := h2.pg.un _ hlt' (by simp) un2
            have k3 := setRan_sm hg b3.good b3.vi b3.ti st.m.next un3 true s2.log
            refine att (s2.up (setRan st.m.next true)) (c3.trans k3) (k3.bs (s := s2.up (setRan st.m.next true)) b3 he2) ?_
            obtain ⟨rc, h3, _⟩ := r1
            obtain ⟨r2, h4, _⟩ := (k1.pg.trans (wk h2).pg).eff _ rc h3
            exact ⟨{ r2 with ran := true }, by show (setRan st.m.next true s2.m).effs st.m.next = _; unfold setRan; rw [h4]; simp [oset], .inl rfl⟩
          · refine ⟨⟨h2.bs (st := (s.throwing none).up (setRan st.m.next false)) (s := s2.throwing none) b2 rfl, trivial⟩, fun s3 h3 => fin (c3.trans (wk h3))⟩
        · simp only [all_bind, all_perform]
          exact ⟨⟨b1, trivial⟩, fun s2 h2 => c1.trans h2⟩
  | visits es fs =>
    rw [step_visits]; cases es with
    | nil =>
      exact ⟨Pg.same hg hb.good hb.vi hb.ti rfl rfl rfl rfl rfl rfl ⟨[], by simp [BS.up]⟩, rfl,
        fun _ => ⟨rfl, fun Z x deps _ hh => .inl (heldX_same (a := st.m) rfl rfl id id hh)⟩⟩
    | cons e es =>
      dsimp only
      have h1 := Pg.same (b := { st.m with frames := es :: fs }) (la := st.log) (lb := st.log) hg hb.good hb.vi hb.ti rfl rfl rfl rfl rfl rfl ⟨[], by simp⟩
      have b1 : Bs g (st.up (fun m => { m with frames := es :: fs })) := Bs.of hb h1 (fun _ h => h) hb.err
      have skip : ∀ {st1 : BS V X R}, Pg g [] [] st.m st.log st1.m st1.log → st1.m.stk.map sk = st.m.stk.map sk →
          (∀ Z, Hl [] (e :: es ++ Z) (es ++ Z) st.m st.log st1.m st1.log) → ∀ s, Post g (.visits es fs) st1 s → Post g (.visits (e :: es) fs) st s := by
        intro st1 k1 k2 k3 s ⟨q1, q2, q3⟩
        exact ⟨k1.trans q1, q2.trans k2, fun he => ⟨(q3 he).1, fun Z => (k3 Z).trans ((q3 he).2 Z) k1.log q1.log⟩⟩
      split
      · have em := isDirtyE_em hg b1.good e
        have k := Sm.of_em hg (la := st.log) (lb := st.log) em b1.vi b1.ti (isDirtyE_sk e _) ⟨[], by simp⟩
        have b2 : Bs g { (st.up (fun m => { m with frames := es :: fs })) with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 } :=
          k.bs (s := { (st.up (fun m => { m with frames := es :: fs })) with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 }) b1 hb.err
        split
        · simp only [all_seqE, all_perform]
          refine ⟨⟨b2, trivial⟩, fun s ⟨q1, q2, q3, q4⟩ => ⟨fun he => ?_, fun he => ?_⟩⟩
          · exact ⟨(h1.trans k.pg).trans q1, q2.trans k.stk, fun h => absurd h he⟩
          · refine ⟨⟨Bs.of b2 q1 (fun x hx => by rw [sk_e q2] at hx; exact hx) he, trivial⟩, skip ((h1.trans k.pg).trans q1) (q2.trans k.stk) (fun Z => ?_)⟩
            exact Hl.trans (Hl.trans (Z := e :: es ++ Z) (fun x deps _ hh => .inl (heldX_same (a := st.m) (b := { st.m with frames := es :: fs }) rfl rfl id id hh)) (k.held _) h1.log k.pg.log)
              (q4 he (es ++ Z)) (h1.trans k.pg).log q1.log
        · rename_i hnd
          refine ⟨⟨b2, trivial⟩, skip (h1.trans k.pg) k.stk (fun Z x deps _ hh => .inl ?_)⟩
          have hh1 : HeldX (e :: es ++ Z) x deps { st.m with frames := es :: fs } := heldX_same (a := st.m) rfl rfl id id hh
          obtain ⟨q, w1, w2⟩ := em.held hh1
          refine ⟨q, w1, ?_⟩
          rcases w2 with w2 | ⟨a, c, d⟩
          · exact .inl w2
          · cases hqd : q.dead with
            | true => exact .inl rfl
            | false =>
              refine .inr ⟨a, c, fun hy => ?_⟩
              by_cases hxe : x = e
              · subst hxe
                exact .inl ((isDirtyE_ok g.mg hg b1.good x).2 (by simpa using hnd) (live_of w1 hqd) c hy)
              · exact (d hy).imp id (fun h => (List.mem_cons.mp h).resolve_left hxe)
      · rename_i hl
        refine ⟨⟨b1, trivial⟩, skip h1 rfl (fun Z x deps _ hh => .inl ?_)⟩
        obtain ⟨q, w1, w2⟩ := hh
        by_cases hxe : x = e
        · subst hxe; refine ⟨q, w1, .inl ?_⟩
          unfold MS.live at hl; rw [w1] at hl; simpa using hl
        · exact ⟨q, w1, w2.imp id (fun ⟨a, c, d⟩ => ⟨a, c, fun hy => (d hy).imp id (fun h => (List.mem_cons.mp h).resolve_left hxe)⟩)⟩
  | round =>
    rw [step_round]; dsimp only
    have h1 := Pg.same (b := { st.m with sched := [] }) (la := st.log) (lb := st.log) hg hb.good hb.vi hb.ti rfl rfl rfl rfl rfl rfl ⟨[], by simp⟩
    have b1 : Bs g (st.up (fun m => { m with sched := [] })) := Bs.of hb h1 (fun _ h => h) hb.err
    simp only [all_seqE, all_perform]
    refine ⟨⟨b1, trivial⟩, fun s ⟨q1, q2, q3⟩ => ⟨fun he => ⟨h1.trans q1, q2, fun h => absurd h he⟩, fun he => ?_⟩⟩
    obtain ⟨q4, q5⟩ := q3 he
    have pg := h1.trans q1
    have b2 : Bs g s := Bs.of b1 q1 (fun x hx => by rw [sk_e q2] at hx; exact hx) he
    have hh : ∀ Z, Hl [] Z ((visitList g st.m).filter (isUser g st.m) ++ Z) st.m st.log s.m s.log := by
      intro Z
      refine Hl.trans (Z := (visitList g st.m).filter (fun e => !isUser g st.m e) ++ ((visitList g st.m).filter (isUser g st.m) ++ Z))
        (fun x deps _ hh => .inl (heldX_same (a := st.m) (b := { st.m with sched := [] }) rfl rfl id (fun h => .inr ?_) hh)) (q5 _) h1.log q1.log
      rcases h with h | h
      · have : x ∈ visitList g st.m := mem_ordered (List.mem_append_left _ h)
        cases hu : isUser g st.m x with
        | true => simp [this, hu]
        | false => simp [this, hu]
      · simp [h]
    split
    · refine ⟨⟨b2, trivial⟩, fun s' ⟨u1, u2, u3⟩ => ⟨pg.trans u1, u2.trans q2, fun he' => ⟨(u3 he').1, fun Z => (hh Z).trans ((u3 he').2 Z) pg.log u1.log⟩⟩⟩
    · refine ⟨pg.trans (Pg.same (a := s.m) (la := s.log) hg b2.good b2.vi b2.ti rfl rfl rfl rfl rfl rfl ⟨[], by simp [BS.up]⟩), q2, fun _ => ⟨rfl, fun Z => ?_⟩⟩
      refine (hh Z).trans (fun x deps _ hh => .inl (heldX_same (a := s.m) rfl rfl id (fun h => ?_) hh)) pg.log ⟨[], by simp [BS.up]⟩
      simp only [BS.up, List.mem_append, List.mem_filter] at h ⊢
      by_cases hx : x ∈ s.m.sched
      · exact .inl (.inr hx)
      · rcases h with h | h | h
        · exact absurd h hx
        · exact .inl (.inl ⟨h, by simpa using hx⟩)
        · exact .inr h
  | flush =>
    rw [step_flush]; dsimp only
    -- a step that changes only the counter and the events
    have qt : ∀ (st1 : BS V X R), st1.m.d = st.m.d → st1.m.effs = st.m.effs → st1.m.next = st.m.next → st1.m.stk = st.m.stk → st1.m.bws = st.m.bws →
        st1.m.bid = st.m.bid → st1.m.frames = st.m.frames → st1.m.sched = st.m.sched → (∃ l, st1.log = st.log ++ l) → Sm g [] [] st.m st.log st1.m st1.log := by
      intro st1 e1 e2 e3 e4 e5 e6 e7 e8 e9
      refine ⟨Pg.same hg hb.good hb.vi hb.ti e1 e2 e3 e4 e5 e6 e9, fun Z x deps _ hh => .inl (heldX_same (a := st.m) e2 e1 (fun h => ?_) (fun h => by rw [e8]; exact h) hh), by rw [e4], e7⟩
      unfold MS.running at h ⊢; rw [e4]; exact h
    have drop : ∀ (s : BS V X R), Pg g [] [] st.m st.log s.m s.log → s.m.stk.map sk = st.m.stk.map sk → Post g .flush st (dropB st.m.frames s) := by
      intro s h hk
      have h2 := Pg.same (b := (dropB st.m.frames s).m) (la := s.log) (lb := (dropB st.m.frames s).log) hg h.good h.vi h.ti rfl rfl rfl rfl rfl rfl ⟨[.dropped], rfl⟩
      exact ⟨h.trans h2, fun Z x deps _ _ => .inr (Seen.post ⟨[.dropped], rfl, .inr (by simp)⟩ h.log), hk, rfl⟩
    have loop : ∀ s : BS V X R, Bs g s → Sm g [] [] st.m st.log s.m s.log →
        Pr.All (fun t st => Bs g st ∧ Pre t st) (Post g) (Post g .flush st) ((perform .round s).bind (fun s =>
          if s.err.isSome then .done (dropB st.m.frames s) else perform .flush s)) := by
      intro s hs h
      simp only [all_bind, all_perform]
      refine ⟨⟨hs, trivial⟩, fun s1 ⟨q1, q2, q3⟩ => ?_⟩
      have pg := h.pg.trans q1
      split
      · exact drop s1 pg (q2.trans h.stk)
      · rename_i he
        have he : s1.err = none := by simpa using he
        obtain ⟨q4, q5⟩ := q3 he
        refine ⟨⟨Bs.of hs q1 (fun x hx => by rw [sk_e q2] at hx; exact hx) he, trivial⟩, fun s2 h2 => ?_⟩
        exact Sm.trans ⟨pg, fun Z => (h.held Z).trans (q5 Z) h.pg.log q1.log, q2.trans h.stk, q4.trans h.frames⟩ h2
    split
    · exact qt _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨[], by simp [BS.up]⟩
    split
    · have h1 : Sm g [] [] st.m st.log ((tick st).emit .exceeded).m ((tick st).emit .exceeded).log :=
        qt _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨[.round, .exceeded], by simp [tick, BS.emit]⟩
      split
      · exact drop _ h1.pg h1.stk
      · simp only [all_bind, all_perform]
        refine ⟨⟨h1.bs hb hb.err, trivial⟩, fun s h2 => ?_⟩
        have h2 := h1.trans h2
        split
        · exact drop s h2.pg h2.stk
        · rename_i he; exact loop s (h2.bs hb (by simpa using he)) h2
    · have h1 : Sm g [] [] st.m st.log (tick st).m (tick st).log := qt _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨[.round], rfl⟩
      exact loop _ (h1.bs hb hb.err) h1
  | tasks =>
    rw [step_tasks]; split
    · exact r0
    · rename_i b x ts _
      have b1 : Bs g { st with tasks := ts } := ⟨hb.good, hb.vi, hb.ti, hb.stk, hb.err⟩
      have again : ∀ (s : BS V X R), Bs g s → Sm g [] [] st.m st.log s.m s.log → Pr.All (fun t st => Bs g st ∧ Pre t st) (Post g) (Post g .tasks st) (perform .tasks s) :=
        fun s hs h => ⟨⟨hs, trivial⟩, fun s' h' => h.trans h'⟩
      dsimp only
      split
      · exact again _ b1 r0
      · split
        · exact again _ b1 r0
        · rename_i r hr _
          have failed : ∀ s : BS V X R, Bs g s → Sm g [] [] st.m st.log s.m s.log →
              Pr.All (fun t st => Bs g st ∧ Pre t st) (Post g) (Post g .tasks st) (match (g.handler r.t).failed with
                | none => perform .tasks s
                | some t =>
                  if !s.m.live b || s.dying b then perform .tasks s else
                  Pr.bind (perform (.spawn (some b) t) s) (fun s => match s.err with
                    | none => perform .tasks s
                    | some y => Pr.seqE (perform (.invoke y (parentOf s.m b)) (s.throwing none)) (perform .tasks))) := by
            intro s hs h
            split
            · exact again s hs h
            · split
              · exact again s hs h
              · rename_i hl
                simp only [all_bind, all_perform]
                refine ⟨⟨hs, live_isSome (by simp at hl; exact hl.1)⟩, fun s1 h1 => ?_⟩
                have h1 := h.trans h1
                split
                · rename_i he; exact again s1 (h1.bs hb he) h1
                · simp only [all_seqE, all_perform]
                  refine ⟨⟨h1.bs (s := s1.throwing none) hb rfl, trivial⟩, fun s2 h2 => ?_⟩
                  have h2 := h1.trans h2
                  exact ⟨fun _ => h2, fun he => again s2 (h2.bs hb he) h2⟩
          split
          · exact failed _ b1 r0
          · rename_i f _
            have h1 := hb.em hg (wrList_em hg hb.good (f x).1) (wrList_sk _ _) [.onerror b x]
            have b2 : Bs g ((({ st with tasks := ts } : BS V X R).emit (.onerror b x)).up (wrList g.mg (f x).1)) := h1.bs (s := (({ st with tasks := ts } : BS V X R).emit (.onerror b x)).up (wrList g.mg (f x).1)) hb hb.err
            split
            · exact failed _ b2 h1
            · simp only [all_seqE, all_perform]
              refine ⟨⟨b2, trivial⟩, fun s h2 => ?_⟩
              have h2 := h1.trans h2
              exact ⟨fun _ => h2, fun he => failed s (h2.bs hb he) h2⟩
  | sync =>
    rw [step_sync]; simp only [all_seqE, all_perform]
    refine ⟨⟨hb, trivial⟩, fun s h => ⟨fun _ => h, fun he => ?_⟩⟩
    have h : Sm g [] [] st.m st.log s.m s.log := h
    have b1 := h.bs hb he
    split
    · exact h
    · have hsb : Sm g [] [] s.m s.log (startBatch s).m (startBatch s).log ∧ (startBatch s).err = none := by
        unfold startBatch; split
        · exact ⟨b1.log hg [.batch], he⟩
        · exact ⟨b1.refl hg, he⟩
      simp only [all_bind, all_perform, all_seqE, all_done]
      refine ⟨⟨hsb.1.bs b1 hsb.2, trivial⟩, fun s2 h2 => ?_⟩
      have h3 := (h.trans hsb.1).trans h2
      have h4 : Sm g [] [] st.m st.log (endBatch s2).m (endBatch s2).log := by
        unfold endBatch; split
        · refine h3.trans ⟨Pg.same (a := s2.m) hg h3.pg.good h3.pg.vi h3.pg.ti rfl rfl rfl rfl rfl rfl ⟨[], by simp [BS.up]⟩,
            fun Z x deps _ hh => .inl (heldX_same (a := s2.m) rfl rfl id id hh), rfl, rfl⟩
        · exact h3
      exact ⟨fun _ => h4, fun he4 => ⟨⟨h4.bs hb he4, trivial⟩, fun s5 h5 => h4.trans h5⟩⟩

/-- `step_ok` for evaluations. -/
theorem task_ok {t : T V X} {st s : BS V X R} (h : run g t st = some s) (hb : Bs g st) (hp : Pre t st) : Post g t st s :=
  hoare g (J := fun t st => Bs g st ∧ Pre t st) (K := Post g) (fun t st => step_ok hg t st) h ⟨hb, hp⟩

end SvelteReactivity.Pkg07Reactivity04
