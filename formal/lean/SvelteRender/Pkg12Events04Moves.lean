/-
  Annex D.6 (SvelteRender), work package 12-events-04: the states of a run, and what holds in all of them.

  * `Move P s s'`: a part of an operation: an evaluation (`Ev`), the creation of an element or of an effect, a
    run of an effect, `addEventListener`. `Moves` is its closure. `reach_moves`, `later_moves`: every operation
    is a sequence of moves, so what holds after every sequence of moves holds also in the middle of an
    operation, for example when an event is dispatched by an effect of a flush.
  * `Top`: between operations no reaction runs (`reach_top`).
-/
import SvelteRender.Pkg12Events04Steps

namespace SvelteRender.Pkg12Events04

open SvelteRender.Pkg12Events02 (eventAttributeTarget isDelegatedEventType)
open SvelteRender.Unify.Spread (evKey ElS)

variable {P : Pr}

/-! ## The attributes of an element with a merged object -/

theorem evalEnt_le (n : Nat) (a : Ent) (s : St) : Le P s (evalEnt P n a s).1 := by
  cases a with
  | const v => exact Le.refl s
  | ex e => exact go_le _ _ _
  | memo m => exact go_le _ _ _

theorem evalEnts_le (n : Nat) : ∀ (as : List (String × Ent)) (s : St), Le P s (evalEnts P n as s).1
  | [], s => Le.refl s
  | (k, a) :: as, s => by
    unfold evalEnts
    dsimp only
    split
    · exact evalEnt_le n a s
    · have := (evalEnt_le n a s).trans (evalEnts_le n as (evalEnt P n a s).1)
      split <;> exact this

theorem evalEnt_nice {n : Nat} {a : Ent} {s : St} (h : SInv P s) (ho : (evalEnt P n a s).1.oof = false) :
    Nice P s (evalEnt P n a s).1 := by
  cases a with
  | const v => exact Nice.refl h
  | ex e => exact go_spec n _ s h ho
  | memo m => exact (go_spec n (.get (.d (.memo m))) s h ho).1

theorem evalEnts_nice (n : Nat) : ∀ (as : List (String × Ent)) (s : St), SInv P s →
    (evalEnts P n as s).1.oof = false → Nice P s (evalEnts P n as s).1
  | [], s, h, _ => Nice.refl h
  | (k, a) :: as, s, h, ho => by
    unfold evalEnts at ho ⊢
    dsimp only at ho ⊢
    split
    · rename_i x hx; simp only [hx] at ho; exact evalEnt_nice h ho
    · rename_i v hv
      have ho2 : (evalEnts P n as (evalEnt P n a s).1).1.oof = false := by
        simp only [hv] at ho; split at ho <;> exact ho
      have h1 := evalEnt_nice h ((evalEnts_le n as _).oof ho2)
      have := h1.trans (evalEnt_le n a s) (evalEnts_le n as _) (evalEnts_nice n as _ h1.inv ho2)
      split <;> exact this

theorem evalEnts_some (n : Nat) : ∀ (as : List (String × Ent)) (s : St), (∀ d ∈ s.acc, d.val ≠ none) → ∀ {vs},
    (evalEnts P n as s).2 = .ok vs → ∀ d ∈ (evalEnts P n as s).1.acc, d.val ≠ none
  | [], s, h, _, _ => h
  | (k, a) :: as, s, h, vs, hv => by
    unfold evalEnts at hv ⊢
    dsimp only at hv ⊢
    split at hv
    · cases hv
    · rename_i v ha
      have h1 : ∀ d ∈ (evalEnt P n a s).1.acc, d.val ≠ none := by
        cases a with
        | const w => exact h
        | ex e => exact go_some n (.ex .undef e) s h _ ha
        | memo m => exact go_some n (.get (.d (.memo m))) s h _ ha
      split at hv
      · cases hv
      · rename_i us hu
        have := evalEnts_some n as _ h1 hu
        exact this

theorem evalEnt_un {B : Nat → Prop} {Ow : Nat → String → Prop} (n : Nat) (_k : String) (a : Ent) (s : St)
    (hl : LOK B Ow s) (ha : ∀ m, a = Ent.memo m → ¬ B m) (h : Un B s) : Kept B Ow s (evalEnt P n a s).1 := by
  cases a with
  | const v => exact .inr h
  | ex e => exact go_un n (.ex .undef e) s hl trivial h
  | memo m => exact go_un n (.get (.d (.memo m))) s hl (fun m' hb e => by cases e; exact ha m rfl hb) h

theorem evalEnts_un {B : Nat → Prop} {Ow : Nat → String → Prop} (n : Nat) : ∀ (as : List (String × Ent))
    (s : St), LOK B Ow s → (∀ k m, (k, Ent.memo m) ∈ as → ¬ B m) → Un B s → Kept B Ow s (evalEnts P n as s).1
  | [], s, _, _, h => .inr h
  | (k, a) :: as, s, hl, ha, h => by
    have h1 : Kept B Ow s (evalEnt P n a s).1 := by
      cases a with
      | const v => exact .inr h
      | ex e => exact go_un n (.ex .undef e) s hl trivial h
      | memo m => exact go_un n (.get (.d (.memo m))) s hl (fun m' hb e => by
          cases e; exact ha k m (List.mem_cons_self ..) hb) h
    have l1 := evalEnt_le (P := P) n a s
    unfold evalEnts
    dsimp only
    split
    · exact h1
    · have := h1.trans l1.toCore (evalEnts_le n as (evalEnt P n a s).1).toCore fun h =>
        evalEnts_un n as _ (hl.core l1.toCore) (fun k m hm => ha k m (List.mem_cons_of_mem _ hm)) h
      split <;> exact this

/-! ## Runs of effects -/

/-- The state in which the effect `f` runs. -/
def St.enterE (s : St) (f : Nat) : St := { s with act := some ⟨.eff f, []⟩, aeff := true }

/-- The state after a run of the effect `f` that ends in the state `s2`, with the elements `els`. -/
def St.leaveE (s s2 : St) (f : Nat) (els : Nat → Option El) (ok : Bool) : St :=
  let r : ERec := { (s.effs f) with deps := s2.acc, ran := true, ok }
  { s2 with act := s.act, aeff := s.aeff, els := els, effs := upd s.effs f r }

/-- A run of an effect: an evaluation, after which the attributes of an element are applied, if that is what
    the effect does. -/
theorem runEff_spec (n f : Nat) (s : St) (ho : (runEff P n f s).1.oof = false) :
    ∃ s2 els', Le P (s.enterE f) s2 ∧ s2.oof = false ∧ (SInv P s → Nice P (s.enterE f) s2) ∧
      (∀ B Ow, LOK B Ow s → Un B s →
        (∀ x el, (s.effs f).job = .attrs x → s.els x = some el → ∀ k m, (k, Ent.memo m) ∈ el.ents → ¬ B m) →
        Kept B Ow (s.enterE f) s2) ∧
      (runEff P n f s).1 = s.leaveE s2 f els' (isOk (runEff P n f s).2) ∧
      ((els' = s.els ∧ ((runEff P n f s).2 = .ok () → ∀ x el, (s.effs f).job = .attrs x → s.els x ≠ some el)) ∨
        ∃ x el vs, (s.effs f).job = .attrs x ∧ s.els x = some el ∧
        els' = upd s.els x (some (el.applySpread vs)) ∧ evalEnts P n el.ents (s.enterE f) = (s2, .ok vs) ∧
        (runEff P n f s).2 = .ok ()) := by
  have hi : SInv P s → SInv P (s.enterE f) := fun h =>
    h.congr rfl rfl rfl rfl rfl (by simp [St.acc, St.enterE])
  have hu : ∀ B, Un B s → Un B (s.enterE f) := fun B h => h.ctx rfl rfl (by simp [St.acc, St.enterE])
  have ex : ∀ e, (go P n (.ex .undef e) (s.enterE f)).1.oof = false →
      Le P (s.enterE f) (go P n (.ex .undef e) (s.enterE f)).1 ∧
      (SInv P s → Nice P (s.enterE f) (go P n (.ex .undef e) (s.enterE f)).1) ∧
      ∀ B Ow, LOK B Ow s → Un B s → Kept B Ow (s.enterE f) (go P n (.ex .undef e) (s.enterE f)).1 :=
    fun e ho => ⟨go_le _ _ _, fun h => go_spec n (.ex .undef e) _ (hi h) ho,
      fun B Ow hl h => go_un n (.ex .undef e) _ hl trivial (hu B h)⟩
  have hE : ({ s with act := some ⟨.eff f, []⟩, aeff := true } : St) = s.enterE f := rfl
  unfold runEff at ho ⊢
  dsimp only at ho ⊢
  rw [hE] at ho ⊢
  generalize hj : (s.effs f).job = j at ho ⊢
  cases j with
  | user e =>
    simp only [runJob] at ho ⊢
    obtain ⟨h1, h2, h3⟩ := ex e ho
    exact ⟨_, s.els, h1, ho, h2, fun B Ow hl h _ => h3 B Ow hl h, by simp only [h1.effs, h1.els, St.leaveE, hj]; rfl,
      .inl ⟨rfl, fun _ x el h => by cases h⟩⟩
  | text e =>
    simp only [runJob] at ho ⊢
    obtain ⟨h1, h2, h3⟩ := ex e ho
    exact ⟨_, s.els, h1, ho, h2, fun B Ow hl h _ => h3 B Ow hl h, by simp only [h1.effs, h1.els, St.leaveE, hj]; rfl,
      .inl ⟨rfl, fun _ x el h => by cases h⟩⟩
  | attrs x =>
    simp only [runJob] at ho ⊢
    have hels : (s.enterE f).els x = s.els x := rfl
    rw [hels] at ho ⊢
    cases he : s.els x with
    | none =>
      simp only [he] at ho ⊢
      exact ⟨s.enterE f, s.els, Le.refl _, ho, fun h => Nice.refl (hi h), fun B Ow _ h _ => .inr (hu B h),
        by simp only [St.leaveE, hj]; rfl,
        .inl ⟨rfl, fun _ y el h => by cases h; rw [he]; simp⟩⟩
    | some el =>
      simp only [he] at ho ⊢
      have h1 := evalEnts_le (P := P) n el.ents (s.enterE f)
      have ho1 : (evalEnts P n el.ents (s.enterE f)).1.oof = false := by split at ho <;> exact ho
      have h2 : SInv P s → Nice P (s.enterE f) (evalEnts P n el.ents (s.enterE f)).1 :=
        fun h => evalEnts_nice n _ _ (hi h) ho1
      have h3 : ∀ B Ow, LOK B Ow s → Un B s → (∀ y el, Job.attrs x = .attrs y → s.els y = some el →
          ∀ k m, (k, Ent.memo m) ∈ el.ents → ¬ B m) → Kept B Ow (s.enterE f) (evalEnts P n el.ents (s.enterE f)).1 :=
        fun B Ow hl h hb => evalEnts_un n el.ents _ hl (hb x el rfl he) (hu B h)
      have h4 : (evalEnts P n el.ents (s.enterE f)).1.effs = s.effs := h1.effs
      have h5 : (evalEnts P n el.ents (s.enterE f)).1.els = s.els := h1.els
      generalize hr : evalEnts P n el.ents (s.enterE f) = r at ho ho1 h1 h2 h3 h4 h5 ⊢
      obtain ⟨s2, res⟩ := r
      dsimp only at h4 h5
      cases res with
      | error y =>
        exact ⟨s2, s.els, h1, ho1, h2, h3, by simp only [h4, h5, St.leaveE, hj],
          .inl ⟨rfl, fun h => by cases h⟩⟩
      | ok vs =>
        exact ⟨s2, upd s.els x (some (el.applySpread vs)), h1, ho1, h2, h3,
          by simp only [h4, h5, St.leaveE, hj]; rfl, .inr ⟨x, el, vs, rfl, he, rfl, hr, rfl⟩⟩

/-! ## Operations as sequences of moves -/

/-- The listener that `addEventListener` adds. -/
def natLis (t : String) (c : Bool) (lb : String) : Lis := ⟨"", t, c, true, .native lb⟩

/-- A part of an operation (see `Op`). -/
inductive Move (P : Pr) : St → St → Prop
  | eval {s s' : St} (h : Ev P s s') (ho : s'.oof = false) : Move P s s'
  | regular {s : St} (d : Decl) (hm : d.merges = false) (hn : (d.events.map (·.1)).Nodup) (ho : s.oof = false) :
      Move P s ((attachAll P s.ne d.events s).1.addEl
        ⟨d.par s, false, [], (attachAll P s.ne d.events s).2, [], ElS.init⟩)
  | merged {s : St} (d : Decl) (hm : d.merges = true) (ho : s.oof = false) :
      Move P s (((mkEnts P d.entries s).1.addEl ⟨d.par s, true, (mkEnts P d.entries s).2, [], [], ElS.init⟩).addEff
        (.attrs s.ne))
  | effect {s : St} (j : Job) (hj : ∀ x, j ≠ .attrs x) (ho : s.oof = false) : Move P s (s.addEff j)
  | job {s : St} (n f : Nat) (hf : f < s.nf) (ho : (runEff P n f s).1.oof = false) : Move P s (runEff P n f s).1
  | listen {s : St} {x : Nat} {el : El} (h : s.els x = some el) (t : String) (c : Bool) (lb : String)
      (ho : s.oof = false) :
      Move P s { s with els := upd s.els x (some { el with lis := el.lis ++ [natLis t c lb] }) }

/-- A sequence of moves. -/
inductive Moves (P : Pr) (s : St) : St → Prop
  | refl : Moves P s s
  | tail {a b : St} (h : Moves P s a) (m : Move P a b) : Moves P s b

theorem Moves.trans {a b c : St} (h : Moves P a b) (h' : Moves P b c) : Moves P a c := by
  induction h' with
  | refl => exact h
  | tail _ m ih => exact .tail ih m

theorem Moves.one {a b : St} (m : Move P a b) : Moves P a b := .tail .refl m

theorem Moves.ev {a b : St} (h : Ev P a b) (ho : b.oof = false) : Moves P a b := .one (.eval h ho)

theorem runEff_core_oof (n f : Nat) (s : St) (ho : (runEff P n f s).1.oof = false) : s.oof = false := by
  obtain ⟨s2, _, h1, h2, _⟩ := runEff_spec n f s ho
  exact h1.oof h2

theorem move_oof {a b : St} (m : Move P a b) : a.oof = false := by
  cases m with
  | eval h ho => exact h.core.oof ho
  | regular _ _ _ ho => exact ho
  | merged _ _ ho => exact ho
  | effect _ _ ho => exact ho
  | job _ _ _ ho => exact runEff_core_oof _ _ _ ho
  | listen _ _ _ _ ho => exact ho

theorem moves_oof {a b : St} (m : Moves P a b) (h : b.oof = false) : a.oof = false := by
  induction m with
  | refl => exact h
  | tail _ m ih => exact ih (move_oof m)

theorem reportU_moves {s : St} {r : St × Except Val Unit} (h : r.1.oof = false → Moves P s r.1)
    (ho : (reportU r).oof = false) : Moves P s (reportU r) := by
  unfold reportU at ho ⊢
  split
  · rename_i hr; simp only [hr] at ho; exact h ho
  · rename_i x hr
    simp only [hr] at ho
    exact (h ho).trans (.ev (ev_errs _ _) ho)

theorem scan_oof (n : Nat) : ∀ (fs : List Nat) (s : St) (b : Bool), (scan P n fs s b).1.oof = false →
    s.oof = false
  | [], s, b, h => h
  | f :: fs, s, b, ho => by
    unfold scan at ho
    dsimp only at ho
    have hc : (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))).1.oof
        = false → s.oof = false := fun h => by
      split at h
      · exact oof_before h
      · exact h
    generalize (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))) = c
      at ho hc
    split at ho
    · exact hc (scan_oof n fs _ b ho)
    · split at ho
      · exact hc (runEff_core_oof n f _ (scan_oof n fs _ true ho))
      · exact hc (runEff_core_oof n f _ ho)

theorem scan_moves (n : Nat) : ∀ (fs : List Nat) (s : St) (b : Bool), (∀ f ∈ fs, f < s.nf) →
    (scan P n fs s b).1.oof = false → s.oof = false ∧ Moves P s (scan P n fs s b).1 ∧ (scan P n fs s b).1.nf = s.nf
  | [], s, b, _, ho => ⟨ho, .refl, rfl⟩
  | f :: fs, s, b, hf, ho => by
    unfold scan at ho ⊢
    dsimp only at ho ⊢
    generalize hc : (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))) = c
      at ho ⊢
    have hc1 : c.1.oof = false → s.oof = false ∧ Moves P s c.1 ∧ c.1.nf = s.nf := fun h => by
      rw [← hc] at h ⊢
      split at h <;> rename_i hr
      · rw [ite_eq_left hr]
        exact ⟨oof_before h, .ev (ev_task h (fun _ h => by cases h) fun _ _ _ hu => hu.eff f) h, (go_le _ _ _).nf⟩
      · rw [ite_eq_right hr]; exact ⟨h, .refl, rfl⟩
    split
    · rename_i hcl
      rw [ite_eq_left hcl] at ho
      have hnf : c.1.nf = s.nf := by rw [← hc]; split <;> first | rfl | exact (go_le _ _ _).nf
      obtain ⟨h1, h2, h3⟩ := scan_moves n fs c.1 b (fun g hg => by rw [hnf]; exact hf g (List.mem_cons_of_mem _ hg)) ho
      obtain ⟨h4, h5, h6⟩ := hc1 h1
      exact ⟨h4, h5.trans h2, h3.trans h6⟩
    · rename_i hcl
      rw [ite_eq_right hcl] at ho
      have hnf : c.1.nf = s.nf := by rw [← hc]; split <;> first | rfl | exact (go_le _ _ _).nf
      have hj : ∀ (h : (runEff P n f c.1).1.oof = false),
          s.oof = false ∧ Moves P s (runEff P n f c.1).1 ∧ (runEff P n f c.1).1.nf = s.nf := fun h => by
        obtain ⟨s2, els', l1, h2, _, _, h3, _⟩ := runEff_spec n f c.1 h
        obtain ⟨h4, h5, h6⟩ := hc1 (l1.oof h2)
        refine ⟨h4, h5.tail (.job n f (by rw [h6]; exact hf f (List.mem_cons_self ..)) h), ?_⟩
        rw [h3]; exact l1.nf.trans h6
      split
      · rename_i u hu
        simp only [hu] at ho
        have hnf2 : (runEff P n f c.1).1.oof = false → ∀ g ∈ fs, g < (runEff P n f c.1).1.nf := fun h g hg => by
          rw [(hj h).2.2]; exact hf g (List.mem_cons_of_mem _ hg)
        by_cases ho2 : (runEff P n f c.1).1.oof = false
        · obtain ⟨_, h2, h3⟩ := scan_moves n fs _ true (hnf2 ho2) ho
          obtain ⟨h4, h5, h6⟩ := hj ho2
          exact ⟨h4, h5.trans h2, h3.trans h6⟩
        · exact absurd (scan_oof n fs _ true ho) ho2
      · rename_i x hx
        simp only [hx] at ho
        exact hj ho

theorem mem_order {s : St} {f : Nat} : f ∈ order s ↔ f < s.nf := by
  unfold order
  simp only [List.mem_append, List.mem_filter, List.mem_range]
  cases isUser s f <;> simp

theorem flush_moves (n : Nat) : ∀ (k : Nat) (s : St), (flush P n k s).1.oof = false →
    Moves P s (flush P n k s).1
  | 0, s, h => by simp [flush] at h
  | k + 1, s, h => by
    have hs := scan_moves (P := P) n (order s) s false (fun f hf => mem_order.mp hf)
    unfold flush at h ⊢
    dsimp only at h ⊢
    split
    · rename_i x hx
      simp only [hx] at h
      exact (hs h).2.1.trans (.ev (ev_errs _ _) h)
    · rename_i u hu
      simp only [hu] at h
      split
      · rename_i hc
        rw [ite_eq_left hc] at h
        have h1 := flush_moves n k _ h
        by_cases ho : (scan P n (order s) s false).1.oof = false
        · exact (hs ho).2.1.trans h1
        · exact absurd (moves_oof h1 h) ho
      · rename_i hc
        rw [ite_eq_right hc] at h
        exact (hs h).2.1

/-- Every operation is a sequence of moves. -/
theorem step_moves (n : Nat) (s : St) (o : Op) (ho : (step P n s o).oof = false) : Moves P s (step P n s o) := by
  cases o with
  | create d =>
    simp only [step, create] at ho ⊢
    split
    · rename_i hm
      rw [ite_eq_left hm] at ho
      have he := (mkEnts_ok (P := P) d.entries s).1.eq
      have key : ∀ {r : St}, r = ((mkEnts P d.entries s).1.addEl
          ⟨d.par s, true, (mkEnts P d.entries s).2, [], [], ElS.init⟩).addEff (.attrs s.ne) →
          (runEff P n s.nf r).1.oof = false → s.nf < r.nf ∧ s.oof = false := fun {r} e h => by
        have h1 := runEff_core_oof n s.nf r h
        rw [e, he] at h1
        rw [e, he]
        exact ⟨Nat.lt_succ_self _, h1⟩
      refine reportU_moves (fun h => ?_) ho
      obtain ⟨h1, h2⟩ := key rfl h
      exact (Moves.one (.merged d hm h2)).tail (.job n _ h1 h)
    · rename_i hm
      rw [ite_eq_right hm] at ho
      split
      · rename_i hn
        rw [ite_eq_left hn] at ho
        have he := (attachAll_alloc (P := P) s.ne d.events s).eq
        have ho' : s.oof = false := by
          have : (attachAll P s.ne d.events s).1.oof = false := ho
          rw [he] at this; exact this
        exact .one (.regular d (by simpa using hm) hn ho')
      · exact .refl
  | effect e => exact .one (.effect _ (fun x h => by cases h) ho)
  | text e =>
    refine reportU_moves (fun h => ?_) ho
    exact (Moves.one (.effect (s := s) (.text e) (fun x h => by cases h)
      (runEff_core_oof n s.nf (s.addEff (.text e)) h))).tail
      (.job n s.nf (Nat.lt_succ_self _) h)
  | run e =>
    have ho' : (go P n (.ex .undef e) s).1.oof = false := by
      unfold step report at ho; dsimp only at ho; split at ho <;> exact ho
    exact .ev (ev_report (ev_ex ho')) ho
  | listen x t c lb =>
    simp only [step] at ho ⊢
    split
    · rename_i el he; simp only [he] at ho; exact .one (.listen he t c lb ho)
    · exact .refl
  | flush => exact flush_moves n n s ho

theorem later_moves {s s' : St} (h : Later P s s') : Moves P s s' := by
  induction h with
  | refl => exact .refl
  | step n o _ ho ih => exact ih.trans (step_moves n _ o ho)

theorem reach_moves {s : St} (h : Reach P s) : Moves P P.init s := by
  induction h with
  | init => exact .refl
  | step n o _ ho ih => exact ih.trans (step_moves n _ o ho)

/-! ## ActiveReaction between operations -/

/-- No reaction runs, and no derived is being evaluated. -/
def Top (s : St) : Prop := s.act = none ∧ s.aeff = false ∧ s.busy = []

theorem Top.le {s s' : St} (h : Top s) (l : Le P s s') : Top s' := by
  refine ⟨?_, l.aeff.trans h.2.1, l.busy.trans h.2.2⟩
  have := l.act; rw [h.1] at this; exact this

theorem Top.runEff {s : St} (h : Top s) (n f : Nat) (ho : (runEff P n f s).1.oof = false) :
    Top (runEff P n f s).1 := by
  obtain ⟨s2, els', l, _, _, _, e, _⟩ := runEff_spec n f s ho
  rw [e]; exact ⟨h.1, h.2.1, l.busy.trans h.2.2⟩

theorem Top.scan (n : Nat) : ∀ (fs : List Nat) (s : St) (b : Bool), Top s → (scan P n fs s b).1.oof = false →
    Top (scan P n fs s b).1
  | [], s, b, h, _ => h
  | f :: fs, s, b, h, ho => by
    unfold SvelteRender.Pkg12Events04.scan at ho ⊢
    dsimp only at ho ⊢
    have hc : Top (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s
        else (s, .ok (.bool true))).1 := by
      split
      · exact h.le (go_le _ _ _)
      · exact h
    generalize (if (s.effs f).ran = true then go P n (.chk (s.effs f).deps) s else (s, .ok (.bool true))) = c
      at ho hc ⊢
    split
    · rename_i hcl; rw [ite_eq_left hcl] at ho; exact Top.scan n fs _ _ hc ho
    · rename_i hcl
      rw [ite_eq_right hcl] at ho
      split
      · rename_i u hu; simp only [hu] at ho
        exact Top.scan n fs _ _ (hc.runEff n f (scan_oof n fs _ _ ho)) ho
      · rename_i u hu; simp only [hu] at ho; exact hc.runEff n f ho

theorem Top.flush (n : Nat) : ∀ (k : Nat) (s : St), Top s → (flush P n k s).1.oof = false →
    Top (flush P n k s).1
  | 0, s, h, _ => h
  | k + 1, s, h, ho => by
    have hs := Top.scan (P := P) n (order s) s false h
    unfold SvelteRender.Pkg12Events04.flush at ho ⊢
    dsimp only at ho ⊢
    split
    · rename_i x hx; simp only [hx] at ho; exact hs ho
    · rename_i u hu
      simp only [hu] at ho
      split
      · rename_i hc
        rw [ite_eq_left hc] at ho
        exact Top.flush n k _ (hs (moves_oof (flush_moves n k _ ho) ho)) ho
      · rename_i hc; rw [ite_eq_right hc] at ho; exact hs ho

theorem Top.reportU {r : St × Except Val Unit} (h : Top r.1) : Top (reportU r) := by
  unfold SvelteRender.Pkg12Events04.reportU; split <;> exact h

/-- **Between operations no reaction runs** (sec-reactivity-agent-state). -/
theorem reach_top {s : St} (h : Reach P s) : Top s := by
  induction h with
  | init => exact ⟨rfl, rfl, rfl⟩
  | @step s n o _ ho ih =>
    have oofU : ∀ {r : St × Except Val Unit}, (SvelteRender.Pkg12Events04.reportU r).oof = false →
        r.1.oof = false := fun {r} h => by
      unfold SvelteRender.Pkg12Events04.reportU at h; split at h <;> exact h
    cases o with
    | create d =>
      simp only [SvelteRender.Pkg12Events04.step, create] at ho ⊢
      split
      · rename_i hm
        rw [ite_eq_left hm] at ho
        refine Top.reportU (Top.runEff ?_ n _ (oofU ho))
        rw [(mkEnts_ok (P := P) d.entries s).1.eq]; exact ih
      · split
        · rw [(attachAll_alloc (P := P) s.ne d.events s).eq]; exact ih
        · exact ih
    | effect e => exact ih
    | text e => exact Top.reportU (Top.runEff (s := s.addEff (.text e)) ih n _ (oofU ho))
    | run e => exact ih.le (le_report s _ (go_le _ _ _))
    | listen x t c lb => simp only [SvelteRender.Pkg12Events04.step]; split <;> exact ih
    | flush => exact Top.flush n n s ih ho

end SvelteRender.Pkg12Events04
