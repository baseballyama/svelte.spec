/-
  Annex D.1, package 07-reactivity-07: the requirement on the eager re-run of block effects
  ([[ref:reactivity.effect.eager-block]]).

  Clause references: sec-runeagerblocks, sec-runusereffects, sec-teardown-view, sec-processbatch.
-/
import SvelteReactivity.Pkg07Reactivity07Ran

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### The block effect re-runs right after the user effect -/

theorem isDirty_other (e : Nat) (s : St V X) {v : Nat} (h : v ≠ e) : ((isDirty g e s).2).effs v = s.effs v := by
  unfold isDirty
  split
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · rw [up_other _ h]

theorem isDirty_sver (hg : g.Acyclic) (e : Nat) {s : St V X} (hi : Inv g s.ds) : (isDirty g e s).2.ds.sver = s.ds.sver := by
  have hd := checkDeps_ds (g := g) hg (s.effs e).deps hi
  unfold isDirty
  split
  · rfl
  · rfl
  · dsimp only
    split
    · exact hd.2.2.1
    · exact hd.2.2.1

theorem ancs_congr {s t : St V X} (h : t.effs = s.effs) : ∀ (v : Nat), ancs t v = ancs s v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [ancs, ancs, h]
    split
    · rfl
    · split
      · rename_i hp; rw [ih _ hp]
      · rfl

theorem skipped_congr {s t : St V X} (h : t.effs = s.effs) (h' : t.acts = s.acts) {v : Nat} : skipped t v = skipped s v := by
  unfold skipped
  rw [ancs_congr h]
  congr 1
  funext x
  unfold isSkip; rw [h, h']

/-- What the turn of a block effect in RunEagerBlocks adds to the log. -/
def elog (g : XGraph V X Unit) (b : Nat) (s : St V X) : List (Ev V) := (eagerRun g s b).log.drop s.log.length

theorem cturns_log (hg : g.Acyclic) : ∀ (l : List Nat) (s : St V X), WF s → (∀ c ∈ l, c < s.next) →
    (l.foldl (eagerRun g) s).log = s.log ++ (cturns g l s).flatMap (fun p => elog g p.1 p.2)
  | [], _, _, _ => (List.append_nil _).symm
  | c :: l, s, w, hl => by
    have g1 := eagerRun_go hg w (hl c List.mem_cons_self)
    obtain ⟨x, hx, _⟩ := g1.1.log
    rw [List.foldl_cons, cturns_log hg l _ g1.2 (fun d hd => Nat.lt_of_lt_of_le (hl d (List.mem_cons_of_mem _ hd)) g1.1.next)]
    have h1 : elog g c s = x := by unfold elog; rw [hx, List.drop_left]
    show _ = s.log ++ (elog g c s ++ _)
    rw [h1, hx, List.append_assoc]; rfl

theorem elog_skip {b : Nat} {s : St V X} (h : ((s.effs b).dead || skipped s b) = true) : elog g b s = [] := by
  unfold elog eagerRun; rw [ite_eq_left h, List.drop_length]

theorem eturn_log (hg : g.Acyclic) {s : St V X} (w : WF s) (hb : Ebk s) :
    (estep g s).log = s.log ++ (eturn g s).flatMap (fun p => elog g p.1 p.2) := by
  unfold estep eturn
  cases hs : s.eag with
  | none => exact (List.append_nil _).symm
  | some p =>
    obtain ⟨l, d⟩ := p
    cases l with
    | nil => exact (List.append_nil _).symm
    | cons b0 t =>
      dsimp only
      split
      · rename_i h
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        show s.log = s.log ++ elog g b0 _
        have hsk : skipped ({ s with eag := some (t, b0 :: d) } : St V X) b0 = skipped s b0 := by refine skipped_congr ?_ ?_ <;> rfl
        rw [elog_skip (s := { s with eag := some (t, b0 :: d) }) (by
          show ((s.effs b0).dead || skipped ({ s with eag := some (t, b0 :: d) } : St V X) b0) = true
          rw [hsk]; exact h), List.append_nil]
      · refine cturns_log hg _ _ (w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) (fun c hc => ?_)
        show c < s.next
        rcases List.mem_append.mp hc with hc | hc
        · rw [List.mem_reverse, List.mem_filter] at hc
          have := hc.2
          rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
          exact (hb _ _ hs c (this.imp (List.mem_cons_of_mem _) id)).1
        · rw [List.mem_singleton] at hc; subst hc; exact (hb _ _ hs c (Or.inl List.mem_cons_self)).1

theorem eagerLoop_log (hg : g.Acyclic) : ∀ (n : Nat) (s : St V X), WF s → Ebk s →
    (eagerLoop g n s).log = s.log ++ (eturns g n s).flatMap (fun p => elog g p.1 p.2)
  | 0, _, _, _ => (List.append_nil _).symm
  | n + 1, s, w, hb => by
    unfold eagerLoop eturns
    cases hs : s.eag with
    | none => exact (List.append_nil _).symm
    | some p =>
      obtain ⟨l, d⟩ := p
      cases l with
      | nil => exact (List.append_nil _).symm
      | cons b t =>
        dsimp only
        have hn : s.eag ≠ none := by rw [hs]; exact fun h => nomatch h
        obtain ⟨g1, g2, _⟩ := estep_go hg (P := fun _ => False) w hb hn (fun _ h => h.elim)
        rw [eagerLoop_log hg n _ g1.2.ofnz g2, eturn_log hg w hb, List.flatMap_append, List.append_assoc]

/-- **The turn of a user effect in the log** ([[ref:reactivity.effect.eager-block]]): its own run, then the runs of the block effects
  of EagerBlocks, in the order of `eturns`; the turn of the next user effect comes after that (`uturns_log`). -/
theorem turn_log (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hr : URuns g e s) :
    (userVisit g n s e).log = (urun g e s).log ++ (eturns g n (estart g e s)).flatMap (fun p => elog g p.1 p.2) ∧ RunIn e s (urun g e s) := by
  obtain ⟨w, b⟩ := estart_ok hg i he hr.1
  constructor
  · have h := eagerLoop_log hg n _ w b
    rw [userVisit_run hr]
    unfold estart at h ⊢
    exact h
  · obtain ⟨h1, _, h3, _⟩ := urun_spec hg i he hr.1
    obtain ⟨l0, l1, a, _, _⟩ := rerun_log hg h3 (h1.live ⟨he, hr.1⟩)
    refine ⟨l0 ++ Ev.run e :: l1, Eq.trans a ?_, List.mem_append_right _ List.mem_cons_self⟩
    show (isDirty g e s).2.log ++ _ = _
    rw [(isDirty_same (g := g) e s).2.1]

/-- **A block effect re-runs right after the user effect that writes a source on which it depends**
  ([[ref:reactivity.effect.eager-block]]). The user effect `e` runs in its turn, and MarkReactions reaches the block effect `b`
  (`write_reaches`, `Fr.got`: a write to a source on which `b` depends, directly or through deriveds; not if `b` was `dirty` already, then
  it waits for the next batch: step 1.a of sec-markreactions).
  Then `b` has a turn in RunEagerBlocks, so within the turn of `e` (`turn_log`) and before the next user effect, and its function is
  called there, unless `b` is destroyed or is in a branch that is not selected any more by then. -/
theorem eager_turn_any (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hr : URuns g e s)
    (hst : (userVisit g n s e).stuck = false) {b : Nat} (hk : ((urun g e s).effs b).kind = .block) (hG : Got (urun g e s) b) :
    ((urun g e s).effs b).dead = true ∨ ∃ sb, (b, sb) ∈ eturns g n (estart g e s) ∧ WF sb ∧ sb.dfr = some s.early ∧ (RA s → RA sb) ∧
      ((sb.effs b).dead = true ∨ skipped sb b = true ∨ (Live sb b ∧ eagerRun g sb b = rerun g b sb ∧ Ev.run b ∈ elog g b sb)) := by
  obtain ⟨h0, h1, w1, h2, l, hl⟩ := urun_spec hg i he hr.1
  cases hdu : ((urun g e s).effs b).dead with
  | true => exact Or.inl rfl
  | false =>
    right
    obtain ⟨we, be⟩ := estart_ok hg i he hr.1
    -- `b` waits after the run of `e`
    have hin : b ∈ l := by
      unfold Got at hG
      have hu : (urun g e s).upds = none := by
        obtain ⟨l1, x1⟩ := h0.1.upds
        obtain ⟨l2, x2⟩ := h1.1.upds
        rw [show ({ (isDirty g e s).2 with eag := some ([], []) } : St V X).upds = (isDirty g e s).2.upds from rfl, x1, i.upds] at x2
        exact x2
      have hcm : (urun g e s).comm = true := h1.1.comm.trans (h0.1.comm.trans i.comm)
      rw [hu] at hG; dsimp only at hG; rw [ite_eq_left hcm] at hG
      rcases hG.2 hk l [] hl with h | h
      · exact h
      · exact nomatch h
    have hst' : (eagerLoop g n (estart g e s)).stuck = false := by
      rw [userVisit_run hr] at hst
      unfold estart
      exact hst
    have heag : (estart g e s).eag = some (l, []) := by unfold estart; exact hl
    obtain ⟨sb, hsb⟩ := ((eagerLoop_go hg (P := fun _ => False) n _ we be (by rw [heag]; exact fun h => nomatch h) (fun _ h => h.elim)).2.2 hst').2 l [] heag b hin
    have hP := (eturns_ind hg (P := fun x => x.dfr = some s.early ∧ (RA s → RA x)) (fun x c w hc _ h =>
        ⟨(eagerRun_go hg w hc).1.dfr.trans h.1, fun a => (eagerRun_rk hg w hc).ra (h.2 a)⟩)
      (fun _ _ h => ⟨h.1, fun a => (h.2 a).eff rfl rfl⟩) (fun _ _ h => ⟨h.1, fun a => (h.2 a).eff rfl rfl⟩) n _ we be
      ⟨by unfold estart; rfl, fun a => by
        have := (urun_rk hg i he hr.1).ra a
        unfold estart
        generalize urun g e s = u at this ⊢
        exact this.eff rfl rfl⟩).2 b sb hsb
    refine ⟨sb, hsb, hP.2.1, hP.1.1, hP.1.2, ?_⟩
    cases hd : (sb.effs b).dead with
    | true => exact Or.inl rfl
    | false =>
      cases hsk : skipped sb b with
      | true => exact Or.inr (Or.inl rfl)
      | false =>
        have hlv : Live sb b := ⟨hP.2.2.1, hd⟩
        have hE : eagerRun g sb b = rerun g b sb := by
          unfold eagerRun; rw [ite_eq_right (by rw [hd, hsk]; decide)]
        refine Or.inr (Or.inr ⟨hlv, hE, ?_⟩)
        obtain ⟨l0, l1, a, _⟩ := rerun_log hg hP.2.1 hlv
        unfold elog
        rw [hE, a, List.drop_left]
        exact List.mem_append_right _ List.mem_cons_self

/-- `eager_turn_any` for a write of `e` to a source `j` on which `b` depended directly in its last run, when `b` was not `dirty` already. -/
theorem eager_turn (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hr : URuns g e s)
    (hst : (userVisit g n s e).stuck = false) {b : Nat} (hb : b < s.next) (hk : (s.effs b).kind = .block) (hne : b ≠ e)
    (hnd : (s.effs b).status ≠ .dirty) {p : Dep (Except X V)} (hp : p ∈ (s.effs b).deps) {j : Nat} (hs : p.sig = .src j)
    (hw : (urun g e s).ds.sver j ≠ s.ds.sver j) :
    ((urun g e s).effs b).dead = true ∨ ∃ sb, (b, sb) ∈ eturns g n (estart g e s) ∧ WF sb ∧ sb.dfr = some s.early ∧ (RA s → RA sb) ∧
      ((sb.effs b).dead = true ∨ skipped sb b = true ∨ (Live sb b ∧ eagerRun g sb b = rerun g b sb ∧ Ev.run b ∈ elog g b sb)) := by
  obtain ⟨h0, h1, _⟩ := urun_spec hg i he hr.1
  cases hdu : ((urun g e s).effs b).dead with
  | true => exact Or.inl rfl
  | false =>
    have e1 : ({ (isDirty g e s).2 with eag := some ([], []) } : St V X).effs b = s.effs b := isDirty_other e s hne
    have hi1 : Inv g ({ (isDirty g e s).2 with eag := some ([], []) } : St V X).ds := (h0.1.ds i.ds).1
    have hkb : ((urun g e s).effs b).kind = .block := (h1.1.stat b (Nat.lt_of_lt_of_le hb h0.1.next)).kind.trans (by rw [e1]; exact hk)
    have hc := (h1.1.chg hi1 b (Nat.lt_of_lt_of_le hb h0.1.next) hne).2 hdu p (by rw [e1]; exact hp) j hs (by
      show _ ≠ (isDirty g e s).2.ds.sver j
      rw [isDirty_sver hg e i.ds]; exact hw)
    have hG := hc.resolve_left (by rw [e1]; exact hnd)
    rw [← hdu]
    exact eager_turn_any hg n i he hr hst hkb hG

/-! ### What the re-run does with the branches -/

/-- The expression of a block only reads; then the block selects. -/
theorem bfn_exec (content : Nat → Fn V X) : ∀ (f : BFn V X) (e : Nat) (r : Run V X) (s : St V X),
    ∃ ks d r', exec g (f.toFn content) e r s = exec g (.pick ks content) e r' { s with ds := d }
  | .keys ks, _, r, s => ⟨ks, s.ds, r, rfl⟩
  | .read sg k, e, r, s => by
    obtain ⟨ks, d, r', h⟩ := bfn_exec content (k (XM.get g sg s.ds).2) e
      (if (s.effs e).kind = .branch then r else { r with acc := recordX r.acc sg ((XM.get g sg s.ds).1.curVer sg) (XM.get g sg s.ds).2 })
      { s with ds := (XM.get g sg s.ds).1 }
    exact ⟨ks, d, r', h⟩

theorem bfn_quiet (content : Nat → Fn V X) (n : Nat) : ∀ (f : BFn V X), (f.toFn content).Quiet n
  | .keys _ => trivial
  | .read _ k => fun r => bfn_quiet content n (k r)

/-- The effects below `N` are neither destroyed nor put in place or taken away. -/
def Kp (N : Nat) (s t : St V X) : Prop := ∀ v < N, (t.effs v).dead = (s.effs v).dead ∧ (t.effs v).shown = (s.effs v).shown

theorem Kp.trans {N : Nat} {a b c : St V X} (h1 : Kp N a b) (h2 : Kp N b c) : Kp N a c :=
  fun v hv => ⟨(h2 v hv).1.trans (h1 v hv).1, (h2 v hv).2.trans (h1 v hv).2⟩

/-- Creating an effect does not touch the existing ones. -/
theorem child_kp (hg : g.Acyclic) {body : Fn V X} {kd : Kd} {nm e k : Nat} {s : St V X} (hu : kd ≠ .user) (w : WF s) (he : Live s e)
    (hk : ∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) (hc : (s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) :
    Kp s.next s (child g kd nm body e k s).1 ∧ RK s (child g kd nm body e k s).1 := by
  have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
  have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
    refine ⟨Nat.lt_succ_self _, ?_⟩
    rw [begin_self]; exact (create_live he.1).2
  have h2 := exec_rk hg body s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
  have h3 := exec_go hg body s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
  have g3 := (soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create kd nm body e k s))
    (begin s.next (create kd nm body e k s))).2 rfl (h3.live hl).1).go h3.2
  have g4 := h3.seq h1.2 g3 hl
  have h4 := finish_rk g s.next (exec g body s.next (Run.new (create kd nm body e k s)) (begin s.next (create kd nm body e k s))).2 (h3.live hl).1
  have old : ∀ v < s.next, ((begin s.next (create kd nm body e k s)).effs v).dead = (s.effs v).dead ∧
      ((begin s.next (create kd nm body e k s)).effs v).shown = (s.effs v).shown ∧ ((begin s.next (create kd nm body e k s)).effs v).kind = (s.effs v).kind ∧
      ((begin s.next (create kd nm body e k s)).effs v).ran = (s.effs v).ran := by
    intro v hv
    rw [begin_other _ (by omega)]
    by_cases hve : v = e
    · subst hve; rw [create_par]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [create_old hve (by omega)]; exact ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · intro v hv
    obtain ⟨o1, o2, _⟩ := old v hv
    have hv' : v < (begin s.next (create kd nm body e k s)).next := Nat.lt_succ_of_lt hv
    constructor
    · refine Eq.trans ?_ o1
      show ((finish s.next _ _).effs v).dead = _
      cases hd : ((begin s.next (create kd nm body e k s)).effs v).dead with
      | true => exact g4.1.dead v hv' hd
      | false =>
        refine Bool.eq_false_iff.mpr (fun h => ?_)
        obtain ⟨x, hx, hlt⟩ := g4.1.die v hv' hd h
        have hx : x = s.next := hx
        omega
    · refine Eq.trans ?_ o2
      refine g4.1.shn v hv' (by show ¬ v = s.next; omega) (fun p hp hpe => ?_)
      have := (h1.2.par v hv' p hp).1
      have hpe : p = s.next := hpe
      omega
  · refine ⟨Nat.le_trans h1.1.next (Nat.le_trans h2.1 h4.1), fun v hv h => ?_⟩
    by_cases hvn : v = s.next
    · right; subst hvn
      show ((finish s.next _ _).effs s.next).ran = true
      rw [finish_ran, ite_eq_left rfl]
    · refine (h2.trans h4).2 v hv ?_
      by_cases hvb : v < s.next
      · right
        have h := h.resolve_left (by omega)
        unfold Rk
        rw [(old v hvb).2.2.1, (old v hvb).2.2.2]; exact h
      · left
        show s.next + 1 ≤ v
        omega

theorem picks_kp (hg : g.Acyclic) (content : Nat → Fn V X) {e N : Nat} : ∀ (l : List Nat) (s : St V X), WF s → Live s e → (s.effs e).kind = .block → N ≤ s.next →
    Kp N s (l.foldl (pickStep g content e) s) ∧ RK s (l.foldl (pickStep g content e) s)
  | [], s, _, _, _, _ => ⟨fun _ _ => ⟨rfl, rfl⟩, RK.refl s⟩
  | k :: l, s, w, he, hk, hN => by
    rw [List.foldl_cons]
    have h1 : Go g (· = e) s (pickStep g content e s k) := picks_go (fun k => exec_go hg (content k)) [k] w he hk
    obtain ⟨a, b⟩ := picks_kp hg content l _ h1.2 (h1.live he) ((h1.1.stat e he.1).kind.trans hk) (Nat.le_trans hN h1.1.next)
    have h2 : Kp N s (pickStep g content e s k) ∧ RK s (pickStep g content e s k) := by
      unfold pickStep
      split
      · exact ⟨fun _ _ => ⟨rfl, rfl⟩, RK.refl s⟩
      · rename_i hh
        obtain ⟨x, y⟩ := child_kp (g := g) (body := content k) (nm := 0) (kd := .branch) hg (by decide) w he (hasKey_false (by simpa using hh)) (fun h => absurd hk h)
        exact ⟨fun v hv => x v (Nat.lt_of_lt_of_le hv hN), y⟩
    exact ⟨h2.1.trans a, h2.2.trans b⟩

/-- The selection of an eager re-run only records the keys. -/
theorem select_eager {e : Nat} (ks : List Nat) {s : St V X} {ov : Nat → Option V} (hr : (s.effs e).ran = true) (hd : s.dfr = some ov) :
    (select g e ks s).effs = s.effs ∧ (⟨e, ks, ov⟩ : Act V) ∈ (select g e ks s).acts ∧ ∀ a ∈ (select g e ks s).acts, a.block = e → a = ⟨e, ks, ov⟩ := by
  unfold select
  dsimp only
  generalize hs : (if ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)).isEmpty then s
      else revalid ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)) s) = s0
  have h2 : s0.effs = s.effs ∧ s0.dfr = s.dfr := by
    rw [← hs]; split
    · exact ⟨rfl, rfl⟩
    · exact ⟨(revalid_effs _ _).1, (revalid_effs _ _).2.2.2⟩
  rw [h2.1, hr, ite_eq_left rfl, h2.2, hd]
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · split
    · rename_i ho
      obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp ho
      exact List.mem_map.mpr ⟨a, ha, by rw [ite_eq_left (by simpa using hb)]⟩
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  · intro a ha hb
    split at ha
    · obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
      split at hx
      · exact hx.symm
      · rename_i hn; subst hx; exact absurd hb hn
    · rename_i ho
      rcases List.mem_append.mp ha with ha | ha
      · exact absurd (List.any_eq_true.mpr ⟨a, ha, by simpa using hb⟩) ho
      · exact List.mem_singleton.mp ha

/-- **What an eager re-run does** ([[ref:reactivity.effect.eager-block]]). `b` is a block effect with an expression `test`, as `compile`
  makes it, that has run before and re-runs while a user effect has its turn (`dfr`). It selects keys `ks` and records them, with
  the values `ov` for the teardowns, for the commit of the batch that holds the write. The branches of `b` with another key are
  deselected (skipped); but no effect is destroyed, no branch is put in place or taken away, and the texts of the elements of
  all branches stay: a deselected branch keeps its DOM. -/
theorem eager_select (hg : g.Acyclic) {s : St V X} (w : WF s) {b : Nat} (hb : Live s b) (hk : (s.effs b).kind = .block) (hr : (s.effs b).ran = true)
    {ov : Nat → Option V} (hd : s.dfr = some ov) {test : BFn V X} {content : Nat → Fn V X} (hf : (s.effs b).fn = test.toFn content) :
    ∃ ks, (⟨b, ks, ov⟩ : Act V) ∈ (rerun g b s).acts ∧
      (∀ c < s.next, (s.effs c).parent = some b → (s.effs c).kind = .branch → (isSkip (rerun g b s) c = true ↔ (s.effs c).key ∉ ks)) ∧
      (∀ v < s.next, ((rerun g b s).effs v).dead = (s.effs v).dead ∧ ((s.effs v).kind = .branch → ((rerun g b s).effs v).shown = (s.effs v).shown)) ∧
      ∀ o < s.next, (s.effs o).kind = .branch → ∀ m, txt (rerun g b s) o m = txt s o m := by
  have hrr := rerun_go (g := g) hg b w hb
  have h1 := prep_go (g := g) b w hb
  have h2 := (soft_begin (g := g) (E := (· = b)) (prep g b s) b rfl).go h1.2
  have hl := h2.live (h1.live hb)
  have h12 := h1.seq w h2 hb
  obtain ⟨ks, d, r', hx⟩ := bfn_exec (g := g) content test b (Run.new (prep g b s)) (begin b (prep g b s))
  have hkb : ((begin b (prep g b s)).effs b).kind = .block := (h12.1.stat b hb.1).kind.trans hk
  -- the state before and after the new branches are created
  generalize hs1 : ({ begin b (prep g b s) with ds := d } : St V X) = s1 at hx
  have e1 : s1.effs = (begin b (prep g b s)).effs := by rw [← hs1]
  have w1 : WF s1 := by rw [← hs1]; exact h2.2.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have n1 : s1.next = s.next := by rw [← hs1]; exact (prep_same b s).2
  have l1 : Live s1 b := by unfold Live; rw [e1, n1]; exact ⟨hb.1, hl.2⟩
  have k1 : (s1.effs b).kind = .block := by rw [e1]; exact hkb
  have g1 := picks_go (fun k => exec_go hg (content k)) (sortKeys ks) w1 l1 k1
  obtain ⟨p1, p2⟩ := picks_kp hg content (N := s.next) (sortKeys ks) s1 w1 l1 k1 (by rw [n1]; exact Nat.le_refl _)
  have r1 : (s1.effs b).ran = true := by rw [e1, begin_self]; exact (prep_ran b s b).trans hr
  have d1 : s1.dfr = some ov := by rw [← hs1]; exact h12.1.dfr.trans hd
  rw [exec_pick, ite_eq_left k1] at hx
  generalize hs2 : (sortKeys ks).foldl (pickStep g content b) s1 = s2 at g1 p1 p2 hx
  have r2 : (s2.effs b).ran = true := by
    have := p2.2 b (Nat.lt_of_lt_of_le l1.1 g1.1.next) (Or.inr (Or.inr r1))
    exact this.resolve_left (fun h => by rw [(g1.1.stat b l1.1).kind, k1] at h; exact nomatch h)
  obtain ⟨q1, q2, q3⟩ := select_eager (g := g) (e := b) ks r2 (g1.1.dfr.trans d1)
  have g2 := select_go (g := g) b ks g1.2 (g1.live l1)
  have e2 : rerun g b s = finish b r' (select g b ks s2) := by rw [rerun_eq, hf, hx]
  have sf := soft_finish (g := g) (E := (· = b)) (select g b ks s2) b r' rfl (g2.live (g1.live l1)).1
  have start : ∀ v < s.next, (s1.effs v).dead = (s.effs v).dead ∧ (v ≠ b → (s1.effs v).shown = (s.effs v).shown) := by
    intro v _
    rw [e1]
    have hp : ∀ v, ((prep g b s).effs v).dead = (s.effs v).dead ∧ (v ≠ b → ((prep g b s).effs v).shown = (s.effs v).shown) := by
      intro v
      unfold prep
      dsimp only
      rw [ite_eq_left hk]
      by_cases hv : v = b
      · subst hv; rw [up_self]; exact ⟨rfl, fun h => absurd rfl h⟩
      · rw [up_other _ hv]; exact ⟨rfl, fun _ => rfl⟩
    by_cases hv : v = b
    · subst hv; rw [begin_self]; exact ⟨(hp v).1, fun h => absurd rfl h⟩
    · rw [begin_other _ hv]; exact hp v
  refine ⟨ks, by rw [e2, sf.acts]; exact q2, ?_, ?_, ?_⟩
  · intro c hc hpc hkc
    have sc := hrr.1.stat c hc
    rw [isSkip_iff, sc.kind, sc.parent, sc.key]
    constructor
    · rintro ⟨_, a, ha, hab, hak⟩
      rw [e2, sf.acts] at ha
      have := q3 a ha (Option.some.inj (hab.symm.trans hpc))
      rw [this] at hak; exact hak
    · exact fun h => ⟨hkc, ⟨b, ks, ov⟩, by rw [e2, sf.acts]; exact q2, hpc, h⟩
  · intro v hv
    constructor
    · rw [e2, (sf.same v).dead, q1, (p1 v hv).1, (start v hv).1]
    · intro hkv
      have hvb : v ≠ b := fun h => by subst h; rw [hk] at hkv; exact nomatch hkv
      have hvl : v < (select g b ks s2).next := by
        refine Nat.lt_of_lt_of_le hv ?_
        rw [← n1]; exact Nat.le_trans g1.1.next g2.1.next
      rw [e2, sf.shn v hvl hvb, q1, (p1 v hv).2, (start v hv).2 hvb]
  · intro o ho hko m
    refine rerun_txt hg w hb ho (fun h => ?_) (fun _ => by rw [hf]; exact bfn_quiet content m test)
    subst h; rw [hk] at hko; exact nomatch hko

/-- **No effect inside a deselected branch runs** ([[ref:reactivity.effect.eager-block]]): when a user effect has its turn (or a block
  effect its turn in RunEagerBlocks) while a branch around it is skipped, nothing happens. `commit_dead` says what follows: an
  effect in a branch that is still skipped when the next batch commits is destroyed then, before the user effects of that
  batch. -/
theorem deselected_not_run (n : Nat) {s : St V X} {u : Nat} (h : skipped s u = true) : userVisit g n s u = s ∧ eagerRun g s u = s := by
  unfold userVisit eagerRun
  rw [h, Bool.or_true, ite_eq_left rfl, ite_eq_left rfl]
  exact ⟨rfl, rfl⟩

/-- A destroyed effect does not run. -/
theorem dead_not_run (n : Nat) {s : St V X} {u : Nat} (h : (s.effs u).dead = true) : userVisit g n s u = s ∧ eagerRun g s u = s ∧ ¬ Runs g u s := by
  refine ⟨?_, ?_, fun hh => ?_⟩
  · unfold userVisit; rw [h, Bool.true_or, ite_eq_left rfl]
  · unfold eagerRun; rw [h, Bool.true_or, ite_eq_left rfl]
  · have := hh.1; rw [h] at this; exact nomatch this

/-! ### What the teardowns of a deselected branch see -/

theorem acts_ds : ∀ (l : List (Act V)) (t : St V X), (l.foldl (applyAct g) t).ds = t.ds
  | [], _ => rfl
  | a :: l, t => by
    rw [List.foldl_cons, acts_ds l]
    unfold applyAct; split <;> rfl

theorem acts_view : ∀ (l : List (Act V)) (t : St V X), (l.foldl (applyAct g) t).view = t.view
  | [], _ => rfl
  | a :: l, t => by
    rw [List.foldl_cons, acts_view l]
    unfold applyAct; split <;> rfl

theorem round_view (n : Nat) (s : St V X) : (round g n s).view = (rtrav g n s).2.view ∧ (round g n s).prev = (rtrav g n s).2.prev := by
  rw [round_eq]; split <;> exact ⟨rfl, rfl⟩

/-- What `rounds_views` keeps: TeardownView is that of the batch, and [[Previous]] holds the values `v0`. -/
def Vw (v0 : Nat → V) (s : St V X) : Prop := VP s ∧ VI v0 s

theorem rounds_views (hg : g.Acyclic) (n : Nat) {v0 : Nat → V} : ∀ (m : Nat) (s : St V X), RJ g s → Vw v0 s → Vw v0 (rounds g n m s)
  | 0, s, _, h => by unfold rounds; exact h
  | m + 1, s, i, h => by
    unfold rounds; split
    · exact h
    · refine rounds_views hg n m _ (round_rj hg n i) ?_
      obtain ⟨_, gg⟩ := rtrav_go hg n i
      have h1 : Vw v0 (resolve s) := by rw [resolve_eq i]; exact h
      have hi : Inv g (resolve s).ds := by rw [resolve_eq i]; exact i.ds
      have h2 : Vw v0 (rtrav g n s).2 := ⟨gg.1.vp h1.1, (gg.1.ds hi).2.2.2 v0 h1.2⟩
      have re := round_view (g := g) n s
      have rd := (round_effs (g := g) n s).2.2.2.1
      unfold Vw VP VI at h2 ⊢
      rw [re.1, re.2, rd]; exact h2

theorem round_vw (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → s.view.isSome = true → (rounds g n m s).view.isSome = true
  | 0, s, _, h => by unfold rounds; exact h
  | m + 1, s, i, h => by
    unfold rounds; split
    · exact h
    · refine round_vw hg n m _ (round_rj hg n i) ?_
      obtain ⟨_, gg⟩ := rtrav_go hg n i
      rw [(round_view n s).1]
      exact gg.1.vw (by rw [resolve_eq i]; exact h)

/-- **TeardownView after a batch**: that of the next batch, in which [[Previous]] holds the values that the sources had when the
  user effects of this batch started to run, that is before the first write of the next batch. -/
theorem process_view (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (h : s.view.isSome = true) :
    Vw (commitB g (afterTrav g n s)).ds.sval (process g n s) := by
  obtain ⟨rj, ui, lt, _⟩ := process_spec hg n i
  have h1 : (afterTrav g n s).view.isSome = true := round_vw hg n n _ (openB_rj i).1 h
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have g1 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
  have g2 := (users_go hg n _ _ ui lt).2.1
  have hds : (commitB g (afterTrav g n s)).ds = (closeB (afterTrav g n s)).ds := acts_ds _ _
  have v1 : VI (commitB g (afterTrav g n s)).ds.sval (closeB (afterTrav g n s)) := by
    intro j
    refine ⟨fun _ => by rw [hds], fun p hp => ?_⟩
    have hp : (none : Option (V × Nat)) = some p := hp
    exact nomatch hp
  have v2 : VI (commitB g (afterTrav g n s)).ds.sval (commitB g (afterTrav g n s)) := (g1.1.ds rj.ds).2.2.2 _ v1
  have v3 : VI (commitB g (afterTrav g n s)).ds.sval (afterUsers g n s) := (g2.1.ds ui.ds).2.2.2 _ v2
  have h2 : (afterUsers g n s).view.isSome = true := g2.1.vw (g1.1.vw h1)
  rw [process_eq]
  generalize afterUsers g n s = u at v3 h2
  obtain ⟨wv, hwv⟩ := Option.isSome_iff_exists.mp h2
  constructor
  · unfold VP pruneV
    rw [hwv]
    refine congrArg some (funext fun j => ?_)
    cases hp : u.prev j with
    | none => dsimp only; split <;> simp_all
    | some p => dsimp only; rw [((v3 j).2 p hp).2 wv hwv, hp]; exact ite_eq_left rfl
  · intro j
    refine ⟨(v3 j).1, fun p hp => ⟨((v3 j).2 p hp).1, fun w' hw' => ?_⟩⟩
    have hp : u.prev j = some p := hp
    unfold pruneV at hw'
    rw [hwv] at hw'
    have hw' := (Option.some.inj hw').symm
    rw [hw']
    dsimp only
    rw [((v3 j).2 p hp).2 wv hwv, hp]; exact ite_eq_left rfl

theorem batch_view (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Batch g f vals n s) : s.view.isSome = true := by
  induction h with
  | first _ _ => rfl
  | next hb _ ih =>
    have : (process g n _).view = _ := (process_view hg n (batch_pi hg hb) ih).1
    rw [this]; rfl

/-- **The values that the teardowns of a deselected branch see** ([[ref:reactivity.effect.eager-block]]). `s` is a state in which a
  batch starts, and the next batch holds the writes of its user effects. When that batch commits, the action `a` that an
  eager re-run recorded destroys the branches that it deselected. The teardowns see of a source `j`:
  * if the batch wrote `j` (it is in [[Previous]]): the value `a.ov j` that a user effect wrote before the one that caused the
    re-run (`early_spec`), if there is one; otherwise the value from before the writes of the batch, when the user effects of
    the batch before it started to run;
  * otherwise its value, which has been the same since. -/
theorem commit_view (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (h : s.view.isSome = true) {l1 l2 : List (Act V)} {a : Act V}
    (_ha : (afterTrav g n (process g n s)).acts = l1 ++ a :: l2) (j : Nat) :
    let v0 := (commitB g (afterTrav g n s)).ds.sval j
    let T := afterTrav g n (process g n s)
    viewSrc { l1.foldl (applyAct g) (closeB T) with ov := a.ov } j = (if (T.prev j).isSome then (a.ov j).getD v0 else v0) ∧
      (T.prev j = none → T.ds.sval j = v0) := by
  have pi := (process_spec hg n i).2.2.2.2.1
  have hv : Vw (commitB g (afterTrav g n s)).ds.sval (afterTrav g n (process g n s)) :=
    rounds_views hg n n _ (openB_rj pi).1 (process_view hg n i h)
  dsimp only
  generalize (commitB g (afterTrav g n s)).ds.sval = v0 at hv ⊢
  generalize afterTrav g n (process g n s) = T at hv ⊢
  obtain ⟨h1, h2⟩ := hv
  refine ⟨?_, (h2 j).1⟩
  have e1 : (l1.foldl (applyAct g) (closeB T)).view = some T.prev := (acts_view _ _).trans h1
  have e2 : (l1.foldl (applyAct g) (closeB T)).ds = T.ds := acts_ds _ _
  unfold viewSrc
  dsimp only
  rw [e1, e2]
  dsimp only
  cases hp : T.prev j with
  | none => exact (h2 j).1 hp
  | some p => dsimp only; rw [((h2 j).2 p hp).1]; rfl

theorem flatMap_ext {α β : Type} {f f' : α → List β} (h : ∀ x, f x = f' x) (l : List α) : l.flatMap f = l.flatMap f' := by
  rw [funext h]

/-- The destruction of a branch: its teardowns and those of the effects below it log what they do with the values of
  `viewSrc`. -/
theorem commit_teardowns (s : St V X) (a : Act V) (hd : (s.effs a.block).dead = false) : ∃ l : List Nat,
    (applyAct g s a).log = s.log ++ l.flatMap (fun v => ((s.effs v).td.outs g (DS.init (viewSrc { s with ov := a.ov }))).map (.say v)) := by
  unfold applyAct
  rw [hd, ite_eq_right (by decide)]
  refine ⟨_, congrArg (s.log ++ ·) (flatMap_ext (fun v => ?_) _)⟩
  unfold tdLog
  dsimp only
  have : ∀ (x : ER V X), x.td = (s.effs v).td → (x.td.outs g (DS.init (viewSrc { s with ov := a.ov }))).map (Ev.say (V := V) v) =
      ((s.effs v).td.outs g (DS.init (viewSrc { s with ov := a.ov }))).map (Ev.say v) := fun x hx => by rw [hx]
  refine this _ ?_
  split
  · rename_i hh; rw [hh]
  · split <;> rfl

/-- **The values recorded for the teardowns** ([[ref:reactivity.effect.eager-block]]): in the turn of the user effect `e`, they are the
  current values of the sources that the user effects before it have changed. -/
theorem early_spec (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) {e : Nat} {se : St V X}
    (h : (e, se) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s))) (j : Nat) :
    se.early j = if se.ds.sver j = (commitB g (afterTrav g n s)).ds.sver j then none else some (se.ds.sval j) := by
  obtain ⟨rj, ui, lt, _⟩ := process_spec hg n i
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have g1 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
  obtain ⟨_, _, l1, l2, h1, h2, _⟩ := uturn_at hg n ui lt h
  have h0 : (commitB g (afterTrav g n s)).early j = none := by rw [g1.1.early]; rfl
  have lt1 : ∀ x ∈ l1, x < (commitB g (afterTrav g n s)).next := fun x hx => lt x (by rw [h1]; exact List.mem_append_left _ hx)
  rw [h2]
  generalize hC : commitB g (afterTrav g n s) = C at ui h0 lt1 ⊢
  -- from any state `D` of the user phase
  have : ∀ (l : List Nat) (D : St V X), UI g D → (∀ x ∈ l, x < D.next) → C.ds.sver j ≤ D.ds.sver j →
      D.early j = (if D.ds.sver j = C.ds.sver j then none else some (D.ds.sval j)) →
      (l.foldl (userVisit g n) D).early j = if (l.foldl (userVisit g n) D).ds.sver j = C.ds.sver j then none else some ((l.foldl (userVisit g n) D).ds.sval j) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ h => h
    | cons a l ih =>
      intro D uD hl hle hD
      rw [List.foldl_cons]
      have haD := hl a List.mem_cons_self
      obtain ⟨u1, u2, _⟩ := userVisit_go hg n uD haD
      have mono : D.ds.sver j ≤ (userVisit g n D a).ds.sver j := (u2.1.ds uD.ds).2.2.1 j
      have svl : (userVisit g n D a).ds.sver j = D.ds.sver j → (userVisit g n D a).ds.sval j = D.ds.sval j := u2.1.svl uD.ds j
      refine ih _ u1 (fun x hx => Nat.lt_of_lt_of_le (hl x (List.mem_cons_of_mem _ hx)) u2.1.next) (Nat.le_trans hle mono) ?_
      have key : (userVisit g n D a).early j = if (userVisit g n D a).ds.sver j ≠ D.ds.sver j then some ((userVisit g n D a).ds.sval j) else D.early j := by
        by_cases hr : URuns g a D
        · rw [userVisit_run hr]
        · have hsame : (userVisit g n D a).early = D.early ∧ (userVisit g n D a).ds.sver = D.ds.sver := by
            unfold userVisit
            split
            · exact ⟨rfl, rfl⟩
            · rename_i hd
              have hd' : (D.effs a).dead = false ∧ skipped D a = false := by simpa using hd
              dsimp only
              rw [ite_eq_right (fun h => hr ⟨hd'.1, hd'.2, h⟩)]
              exact ⟨(isDirty_soft hg a D).early, isDirty_sver hg a uD.ds⟩
          rw [hsame.1, hsame.2, ite_eq_right (fun h => h rfl)]
      rw [key]
      by_cases hq : (userVisit g n D a).ds.sver j = D.ds.sver j
      · rw [ite_eq_right (fun h => h hq), hD, hq, svl hq]
      · rw [ite_eq_left hq, ite_eq_right (by omega)]
  exact this l1 C ui lt1 (Nat.le_refl _) (by rw [h0, ite_eq_left rfl])

end SvelteReactivity.Pkg07Reactivity07
