/-
  Annex D.1, package 07-reactivity-07: every effect that is not a user effect has completed a run (`batch_ran`), because it
  runs when it is created (steps 4 and 5 of sec-createeffect). An eager re-run (sec-runeagerblocks) is that of a block
  effect that has run before.

  Clause references: sec-createeffect, sec-updatereaction.
-/
import SvelteReactivity.Pkg07Reactivity07Order4

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type}

/-- `v` is a user effect or has completed a run. -/
def Rk (s : St V X) (v : Nat) : Prop := (s.effs v).kind = .user ∨ (s.effs v).ran = true

/-- `Rk` for all effects. -/
def RA (s : St V X) : Prop := ∀ v < s.next, Rk s v

/-- A step keeps `Rk`, and has it for the new effects. -/
def RK (s t : St V X) : Prop := s.next ≤ t.next ∧ ∀ v < t.next, (s.next ≤ v ∨ Rk s v) → Rk t v

theorem RK.refl (s : St V X) : RK s s := ⟨Nat.le_refl _, fun _ hv h => h.elim (fun h => absurd hv (by omega)) id⟩
theorem RK.trans {a b c : St V X} (h1 : RK a b) (h2 : RK b c) : RK a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun v hv h => h2.2 v hv (by
    by_cases hb : v < b.next
    · exact Or.inr (h1.2 v hb h)
    · exact Or.inl (by omega))⟩
theorem RK.ra {s t : St V X} (h : RK s t) (a : RA s) : RA t := fun v hv => h.2 v hv (by
  by_cases hb : v < s.next
  · exact Or.inr (a v hb)
  · exact Or.inl (by omega))
theorem RK.of {s t : St V X} (hn : t.next = s.next) (hk : ∀ v < s.next, (t.effs v).kind = (s.effs v).kind) (hr : ∀ v, (t.effs v).ran = (s.effs v).ran) :
    RK s t := ⟨by omega, fun v hv h => h.elim (fun h => absurd hv (by omega)) (fun h => by
  unfold Rk; rw [hk v (by omega), hr v]; exact h)⟩

variable [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

theorem mark_ran (act : Option Nat) (i : Nat) (s : St V X) (v : Nat) : ((mark act i s).effs v).ran = (s.effs v).ran := by
  have h : ∀ (l : List Nat) (f : ER V X → Status), ((setSt l f s).effs v).ran = (s.effs v).ran := by
    intro l f; rw [setSt_effs]; split <;> rfl
  unfold mark
  dsimp only
  split
  · exact h _ _
  · split
    · split
      · rfl
      · exact h _ _
    · exact h (marked act i s) (fun x => if outside act s then .maybeDirty else markOf i x)

theorem write_ran (act : Option Nat) (i : Nat) (x : V) (s : St V X) (v : Nat) : ((write g act i x s).effs v).ran = (s.effs v).ran := by
  cases hq : g.srcEquals i x (s.ds.sval i) with
  | true => unfold write; rw [hq]; rfl
  | false => rw [write_eq hq]; exact mark_ran act i _ v

theorem finish_ran (e : Nat) (r : Run V X) (s : St V X) (v : Nat) : ((finish e r s).effs v).ran = if v = e then true else (s.effs v).ran := by
  have h0 : ∀ (t : St V X) (x : Status), ((schedSelf e x t).effs v).ran = (t.effs v).ran := by
    intro t x
    show (fset t.effs e _ v).ran = _
    rw [fset_apply]; split
    · rename_i h; subst h; rfl
    · rfl
  unfold finish
  dsimp only
  generalize (if (s.effs e).kind = .branch then ({ r with acc := [] } : Run V X) else r) = r'
  have h1 : ∀ t : St V X, ((recheck e t).effs v).ran = (t.effs v).ran := by
    intro t; unfold recheck; dsimp only; split
    · exact h0 _ _
    · rfl
  have h2 : ∀ t : St V X, ((selfInval e r' t).effs v).ran = (t.effs v).ran := by
    intro t; unfold selfInval; dsimp only
    repeat' split
    all_goals first | rfl | exact h0 _ _
  have h3 : ∀ t : St V X, ((weaken e r' t).effs v).ran = (t.effs v).ran := by
    intro t; unfold weaken; split
    · rfl
    · show (fset t.effs e _ v).ran = _
      rw [fset_apply]; split
      · rename_i h; subst h; rfl
      · rfl
  rw [h1, h2, h3]
  show (fset s.effs e _ v).ran = _
  rw [fset_apply]; split <;> rfl

theorem finish_rk (g : XGraph V X Unit) (e : Nat) (r : Run V X) {s : St V X} (he : e < s.next) : RK s (finish e r s) := by
  have hs := soft_finish (g := g) (E := (· = e)) s e r rfl he
  refine ⟨by rw [hs.next]; exact Nat.le_refl _, fun v hv h => ?_⟩
  rw [hs.next] at hv
  have h := h.resolve_left (by omega)
  unfold Rk
  rw [(hs.same v).kind, finish_ran]
  refine h.imp id (fun h => ?_)
  split
  · rfl
  · exact h

theorem applySel_ran (e : Nat) (ks : List Nat) (s : St V X) (v : Nat) : ((applySel g e ks s).effs v).ran = (s.effs v).ran := by
  unfold applySel destroyAll
  dsimp only
  split <;> split <;> (try split) <;> rfl

theorem revalid_effs (cs : List Nat) (s : St V X) : (revalid cs s).effs = s.effs ∧ (revalid cs s).next = s.next ∧ (revalid cs s).acts = s.acts ∧
    (revalid cs s).dfr = s.dfr := by
  unfold revalid; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem select_rk (e : Nat) (ks : List Nat) {s : St V X} (w : WF s) (he : Live s e) : RK s (select g e ks s) := by
  have hf := select_go (g := g) e ks w he
  have aux : ∀ s0 : St V X, s0.effs = s.effs → s0.next = s.next → ∀ x : St V X, (x = { s0 with acts := x.acts } ∨ ∃ a, x = applySel g e ks { s0 with acts := a }) →
      x.next = s.next ∧ ∀ v, (x.effs v).ran = (s.effs v).ran := by
    intro s0 h1 h2 x hx
    rcases hx with hx | ⟨a, hx⟩
    · rw [hx]; exact ⟨h2, fun v => by rw [h1]⟩
    · rw [hx]; exact ⟨h2, fun v => (applySel_ran _ _ _ _).trans (by rw [h1])⟩
  have key : (select g e ks s).next = s.next ∧ ∀ v, ((select g e ks s).effs v).ran = (s.effs v).ran := by
    unfold select
    dsimp only
    generalize hs : (if ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)).isEmpty then s
        else revalid ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)) s) = s0
    have h2 : s0.effs = s.effs ∧ s0.next = s.next := by
      rw [← hs]; split
      · exact ⟨rfl, rfl⟩
      · exact ⟨(revalid_effs _ _).1, (revalid_effs _ _).2.1⟩
    refine aux s0 h2.1 h2.2 _ ?_
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  exact RK.of key.1 (fun v hv => (hf.1.stat v hv).kind) key.2

theorem exec_rk (hg : g.Acyclic) : ∀ (f : Fn V X) (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → RK s (exec g f e r s).1 := by
  have ch : ∀ {body : Fn V X} {kd : Kd} {nm e k : Nat} {s : St V X}, (∀ (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e →
      RK s (exec g body e r s).1) → kd ≠ .user → WF s → Live s e →
      (∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) → ((s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) → RK s (child g kd nm body e k s).1 := by
    intro body kd nm e k s ih hu w he hk hc
    have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
    have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [begin_self]; exact (create_live he.1).2
    have h2 := ih s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
    have h3 := exec_go hg body s.next (Run.new (create kd nm body e k s)) _ h1.2 hl
    have hf := soft_finish (g := g) (E := (· = s.next)) _ s.next (exec g body s.next (Run.new (create kd nm body e k s))
      (begin s.next (create kd nm body e k s))).2 rfl (h3.live hl).1
    have h4 := finish_rk g s.next (exec g body s.next (Run.new (create kd nm body e k s)) (begin s.next (create kd nm body e k s))).2 (h3.live hl).1
    refine ⟨Nat.le_trans h1.1.next (Nat.le_trans h2.1 h4.1), fun v hv h => ?_⟩
    by_cases hvn : v = s.next
    · right; subst hvn
      show ((finish s.next _ _).effs s.next).ran = true
      rw [finish_ran, ite_eq_left rfl]
    · refine (h2.trans h4).2 v hv ?_
      by_cases hvb : v < s.next
      · right
        have h := h.resolve_left (by omega)
        unfold Rk
        rw [begin_other _ hvn]
        by_cases hve : v = e
        · subst hve; rw [create_par]; exact h
        · rw [create_old hve hvn]; exact h
      · left
        show s.next + 1 ≤ v
        omega
  intro f
  induction f with
  | ret td =>
    intro e r s _ _
    have : ∀ v, ((s.up e (fun x => { x with td := td })).effs v).kind = (s.effs v).kind ∧ ((s.up e (fun x => { x with td := td })).effs v).ran = (s.effs v).ran := by
      intro v
      by_cases hv : v = e
      · subst hv; rw [up_self]; exact ⟨rfl, rfl⟩
      · rw [up_other _ hv]; exact ⟨rfl, rfl⟩
    exact RK.of rfl (fun v _ => (this v).1) (fun v => (this v).2)
  | read sg k ih =>
    intro e r s w he
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    exact (RK.of rfl (fun _ _ => rfl) (fun _ => rfl)).trans (ih _ e _ _ h1.2 (h1.live he))
  | readU sg k ih =>
    intro e r s w he
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    exact (RK.of rfl (fun _ _ => rfl) (fun _ => rfl)).trans (ih _ e _ _ h1.2 (h1.live he))
  | write i v next ih =>
    intro e r s w he
    have h0 := soft_write (g := g) (E := (· = e)) (some e) i v s w (fun a h => (Option.some.inj h).symm)
    have h1 := h0.go w
    exact (RK.of h0.next (fun v _ => (h0.same v).kind) (write_ran _ _ _ _)).trans (ih e _ _ h1.2 (h1.live he))
  | say l0 next ih =>
    intro e r s w he
    have h1 := (soft_say (g := g) (E := (· = e)) s e [l0]).go w
    exact (RK.of rfl (fun _ _ => rfl) (fun _ => rfl)).trans (ih e _ _ h1.2 (h1.live he))
  | look m k ih => intro e r s w he; exact ih _ e r s w he
  | elem m v next ih =>
    intro e r s w he
    have h1 := (soft_els (g := g) (E := (· = e)) s (s.els ++ [⟨e, m, v⟩])).go w
    exact (RK.of rfl (fun _ _ => rfl) (fun _ => rfl)).trans (ih e _ _ h1.2 (h1.live he))
  | text m v next ih =>
    intro e r s w he
    have h1 := (soft_els (g := g) (E := (· = e)) s
      (s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = m then { x with txt := v } else x))).go w
    exact (RK.of rfl (fun _ _ => rfl) (fun _ => rfl)).trans (ih e _ _ h1.2 (h1.live he))
  | spawn kd nm body next ihb ihn =>
    intro e r s w he
    rw [exec_spawn]
    split
    · exact ihn e r s w he
    · rename_i hk
      split
      · rename_i hu; subst hu
        have h1 := enlist_go (g := g) (nm := nm) (body := body) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        refine RK.trans ⟨h1.1.next, fun v hv h => ?_⟩ (ihn e _ _ h1.2 (h1.live he))
        have e1 : (enlist s.next (create .user nm body e (s.effs e).cnt s)).effs = (create .user nm body e (s.effs e).cnt s).effs ∧
            (enlist s.next (create .user nm body e (s.effs e).cnt s)).next = s.next + 1 := by
          unfold enlist; split
          · exact ⟨rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl⟩
        unfold Rk
        rw [e1.1]
        rw [e1.2] at hv
        by_cases hvn : v = s.next
        · left; subst hvn; rw [create_new he.1]
        · have h := h.resolve_left (by omega)
          by_cases hve : v = e
          · subst hve; rw [create_par]; exact h
          · rw [create_old hve hvn]; exact h
      · rename_i hu
        have h1 := child_go (kd := kd) (nm := nm) (exec_go hg body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        exact (ch (kd := kd) (nm := nm) ihb hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)).trans (ihn e _ _ h1.2 (h1.live he))
  | pick ks content ih =>
    intro e r s w he
    rw [exec_pick]
    split
    · rename_i hk
      have : ∀ (l : List Nat) (s : St V X), WF s → Live s e → (s.effs e).kind = .block → RK s (l.foldl (pickStep g content e) s) := by
        intro l
        induction l with
        | nil => exact fun s _ _ _ => RK.refl s
        | cons k l ihl =>
          intro s w he hk
          rw [List.foldl_cons]
          have h1 : Go g (· = e) s (pickStep g content e s k) := picks_go (fun k => exec_go hg (content k)) [k] w he hk
          refine RK.trans ?_ (ihl _ h1.2 (h1.live he) ((h1.1.stat e he.1).kind.trans hk))
          unfold pickStep
          split
          · exact RK.refl s
          · rename_i hh
            exact ch (ih k) (by decide) w he (hasKey_false (by simpa using hh)) (fun h => absurd hk h)
      have g1 := picks_go (fun k => exec_go hg (content k)) (sortKeys ks) w he hk
      exact (this (sortKeys ks) s w he hk).trans (select_rk e ks g1.2 (g1.live he))
    · exact RK.refl s

theorem prep_ran (e : Nat) (s : St V X) (v : Nat) : ((prep g e s).effs v).ran = (s.effs v).ran := by
  unfold prep
  dsimp only
  have h1 : ((if (s.effs e).kind = .block then s else destroyAll g (s.effs e).kids (s.up e (fun x => { x with kids := [] }))).effs v).ran
      = (s.effs v).ran := by
    split
    · rfl
    · have : ((s.up e (fun x => { x with kids := [] })).effs v).ran = (s.effs v).ran := by
        by_cases hv : v = e
        · subst hv; rw [up_self]
        · rw [up_other _ hv]
      refine Eq.trans ?_ this
      unfold destroyAll; dsimp only; split <;> rfl
  refine Eq.trans ?_ h1
  generalize (if (s.effs e).kind = .block then s else destroyAll g (s.effs e).kids (s.up e (fun x => { x with kids := [] }))) = x
  by_cases hv : v = e
  · subst hv; rw [up_self]; rfl
  · rw [up_other _ hv]; rfl

theorem rerun_rk (hg : g.Acyclic) {e : Nat} {s : St V X} (w : WF s) (he : Live s e) : RK s (rerun g e s) := by
  rw [rerun_eq]
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  have hl := h2.live (h1.live he)
  have h3 := exec_go hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 hl
  have a : RK s (begin e (prep g e s)) := RK.of (show (prep g e s).next = s.next from (prep_same e s).2)
    (fun v hv => ((h2.1.stat v (Nat.lt_of_lt_of_le hv h1.1.next)).kind.trans (h1.1.stat v hv).kind)) (fun v => by
      by_cases hv : v = e
      · subst hv; rw [begin_self]; exact prep_ran _ s _
      · rw [begin_other _ hv]; exact prep_ran _ s _)
  exact (a.trans (exec_rk hg _ e _ _ h2.2 hl)).trans (finish_rk g e _ (h3.live hl).1)

theorem isDirty_rk (hg : g.Acyclic) (e : Nat) (s : St V X) : RK s (isDirty g e s).2 := by
  have h := isDirty_soft hg e s
  refine RK.of h.next (fun v _ => (h.same v).kind) (fun v => ?_)
  unfold isDirty
  split
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · by_cases hv : v = e
      · subst hv; rw [up_self]
      · rw [up_other _ hv]

theorem isDirty_ran (e : Nat) (s : St V X) (v : Nat) : (((isDirty g e s).2).effs v).ran = (s.effs v).ran := by
  unfold isDirty
  split
  · rfl
  · rfl
  · dsimp only
    split
    · rfl
    · by_cases hv : v = e
      · subst hv; rw [up_self]
      · rw [up_other _ hv]

theorem resolve_ran (s : St V X) (v : Nat) : ((resolve s).effs v).ran = (s.effs v).ran := by
  have h0 : ∀ (a : Nat) (t : St V X), ((markUp t a).effs v).ran = (t.effs v).ran := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro t
      rw [markUp_eq]
      split
      · rfl
      · rename_i p _
        split
        · rename_i hpa
          split
          · split
            · rw [ih p hpa]
              by_cases hv : v = p
              · subst hv; rw [up_self]
              · rw [up_other _ hv]
            · rfl
          · exact ih p hpa t
        · rfl
  have : ∀ (l : List Nat) (t : St V X), ((l.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e) t).effs v).ran = (t.effs v).ran := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro t
      rw [List.foldl_cons, ih]
      split
      · rfl
      · exact h0 a t
  exact this _ _

theorem trav_rk (hg : g.Acyclic) : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s → RK s (trav g n (w, s)).2
  | 0, _, s, _ => RK.refl s
  | _ + 1, [], s, _ => RK.refl s
  | n + 1, e :: w, s, i => by
    have he := i.lt e List.mem_cons_self
    obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf he
    rw [trav_cons, heq]
    refine RK.trans ?_ (trav_rk hg n _ _ (h.ti i))
    by_cases hr : Runs g e s
    · rw [h.run hr]
      have w1 := (isDirty_soft hg e s).go i.wf
      exact (isDirty_rk hg e s).trans (rerun_rk hg w1.2 (w1.live ⟨he, hr.1⟩))
    · refine RK.of (h.norun hr).1 (fun v hv => (h.go.1.stat v hv).kind) (fun v => ?_)
      have ht : t = (tstep g (e :: w, s)).2 := by rw [heq]
      rw [ht]
      unfold tstep
      dsimp only
      split
      · rfl
      · rename_i hd
        split
        · split
          · rfl
          · by_cases hv : v = e
            · subst hv; rw [up_self]
            · rw [up_other _ hv]
        · rfl
        · rename_i h1 h2
          have hnd : ¬ (isDirty g e s).1 = true := fun h => hr ⟨by simpa using hd, h1, h2, h⟩
          rw [ite_eq_right hnd]
          have k := isDirty_ran (g := g) e s v
          exact k

theorem round_rk (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RJ g s) : RK s (round g n s) := by
  have m := resolve_mk i
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have re := round_effs (g := g) n s
  have h1 : RK s (resolve s) := RK.of m.next (fun v _ => (m.same v).kind) (resolve_ran s)
  exact (h1.trans (trav_rk hg n [0] _ ti)).trans (RK.of re.2.2.1 (fun v _ => by rw [re.1]; rfl) (fun v => by rw [re.1]; rfl))

theorem rounds_rk (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → RK s (rounds g n m s)
  | 0, s, _ => by unfold rounds; exact RK.of rfl (fun _ _ => rfl) (fun _ => rfl)
  | m + 1, s, i => by
    unfold rounds; split
    · exact RK.refl s
    · exact (round_rk hg n i).trans (rounds_rk hg n m _ (round_rj hg n i))

theorem commitB_ran (s : St V X) (v : Nat) : ((commitB g s).effs v).ran = (s.effs v).ran := by
  have : ∀ (l : List (Act V)) (t : St V X), ((l.foldl (applyAct g) t).effs v).ran = (t.effs v).ran := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro t
      rw [List.foldl_cons, ih]
      unfold applyAct
      split
      · rfl
      · exact applySel_ran (g := g) _ _ { t with ov := a.ov } v
  exact this _ _

theorem eagerRun_rk (hg : g.Acyclic) {s : St V X} (w : WF s) {c : Nat} (hc : c < s.next) : RK s (eagerRun g s c) := by
  unfold eagerRun
  split
  · exact RK.refl s
  · rename_i hh
    refine rerun_rk hg w ⟨hc, ?_⟩
    cases hd : (s.effs c).dead with
    | false => rfl
    | true => rw [hd] at hh; exact absurd rfl hh

/-- What the turns of the block effects in RunEagerBlocks have in common. -/
theorem cturns_ind (hg : g.Acyclic) {P : St V X → Prop} (h1 : ∀ s c, WF s → c < s.next → (s.effs c).kind = .block → P s → P (eagerRun g s c)) :
    ∀ (l : List Nat) (s : St V X), WF s → (∀ c ∈ l, c < s.next ∧ (s.effs c).kind = .block) → P s → P (l.foldl (eagerRun g) s) ∧
      ∀ b sb, (b, sb) ∈ cturns g l s → P sb ∧ WF sb ∧ b < sb.next ∧ (sb.effs b).kind = .block
  | [], _, _, _, h => ⟨h, fun _ _ h => nomatch h⟩
  | c :: l, s, w, hl, h => by
    have hc := hl c List.mem_cons_self
    have g1 := eagerRun_go hg w hc.1
    obtain ⟨a, b⟩ := cturns_ind hg h1 l _ g1.2 (fun d hd => by
      have := hl d (List.mem_cons_of_mem _ hd)
      exact ⟨Nat.lt_of_lt_of_le this.1 g1.1.next, (g1.1.stat d this.1).kind.trans this.2⟩) (h1 s c w hc.1 hc.2 h)
    refine ⟨a, fun d sd hd => ?_⟩
    rcases List.mem_cons.mp hd with hd | hd
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hd
      exact ⟨h, w, hc⟩
    · exact b d sd hd

theorem eturn_ind (hg : g.Acyclic) {P : St V X → Prop} (h1 : ∀ s c, WF s → c < s.next → (s.effs c).kind = .block → P s → P (eagerRun g s c))
    (h2 : ∀ (s : St V X) x, P s → P { s with eag := x }) {s : St V X} (w : WF s) (hb : Ebk s) (h : P s) :
    P (estep g s) ∧ ∀ b sb, (b, sb) ∈ eturn g s → P sb ∧ WF sb ∧ b < sb.next ∧ (sb.effs b).kind = .block := by
  unfold estep eturn
  cases hs : s.eag with
  | none => exact ⟨h, fun _ _ h => nomatch h⟩
  | some p =>
    obtain ⟨l, d⟩ := p
    cases l with
    | nil => exact ⟨h, fun _ _ h => nomatch h⟩
    | cons b0 t =>
      dsimp only
      have wn : ∀ x, WF { s with eag := x } := fun x => w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
      have hb0 := hb _ _ hs b0 (Or.inl List.mem_cons_self)
      split
      · refine ⟨h2 s _ h, fun b sb hm => ?_⟩
        rw [List.mem_singleton] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        exact ⟨h2 s _ h, wn _, hb0⟩
      · refine cturns_ind hg h1 _ _ (wn _) (fun c hc => ?_) (h2 s _ h)
        show c < s.next ∧ (s.effs c).kind = .block
        rcases List.mem_append.mp hc with hc | hc
        · rw [List.mem_reverse, List.mem_filter] at hc
          have := hc.2
          rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
          exact hb _ _ hs c (this.imp (List.mem_cons_of_mem _) id)
        · rw [List.mem_singleton] at hc; subst hc; exact hb0

/-- A property that the runs of block effects keep holds at every turn in RunEagerBlocks. -/
theorem eturns_ind (hg : g.Acyclic) {P : St V X → Prop} (h1 : ∀ s c, WF s → c < s.next → (s.effs c).kind = .block → P s → P (eagerRun g s c))
    (h2 : ∀ (s : St V X) x, P s → P { s with eag := x }) (h3 : ∀ (s : St V X) x, P s → P { s with stuck := x }) : ∀ (n : Nat) (s : St V X), WF s → Ebk s → P s →
    P (eagerLoop g n s) ∧ ∀ b sb, (b, sb) ∈ eturns g n s → P sb ∧ WF sb ∧ b < sb.next ∧ (sb.effs b).kind = .block
  | 0, s, _, _, h => ⟨h3 s _ h, fun _ _ h => nomatch h⟩
  | n + 1, s, w, hb, h => by
    unfold eagerLoop eturns
    cases hs : s.eag with
    | none => exact ⟨h, fun _ _ h => nomatch h⟩
    | some p =>
      obtain ⟨l, d⟩ := p
      cases l with
      | nil => exact ⟨h, fun _ _ h => nomatch h⟩
      | cons b t =>
        dsimp only
        have hn : s.eag ≠ none := by rw [hs]; exact fun h => nomatch h
        obtain ⟨g1, g2, _⟩ := estep_go hg (P := fun _ => False) w hb hn (fun _ h => h.elim)
        obtain ⟨a, b⟩ := eturn_ind hg h1 h2 w hb h
        obtain ⟨c, d⟩ := eturns_ind hg h1 h2 h3 n _ g1.2.ofnz g2 a
        exact ⟨c, fun x sx hx => (List.mem_append.mp hx).elim (b x sx) (d x sx)⟩

/-- The state in which RunEagerBlocks starts after the run of the user effect `e` in the state `s`. -/
def estart (g : XGraph V X Unit) (e : Nat) (s : St V X) : St V X := { urun g e s with dfr := some s.early }

theorem dfr_ok {u : St V X} (w : WF u) (b : Ebk u) (x : Option (Nat → Option V)) : WF { u with dfr := x } ∧ Ebk { u with dfr := x } :=
  ⟨w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), b⟩

theorem RA.eff {s t : St V X} (h : RA s) (h1 : t.effs = s.effs) (h2 : t.next = s.next) : RA t := by
  intro v hv; unfold Rk; rw [h1]; exact h v (h2 ▸ hv)

theorem estart_ok (hg : g.Acyclic) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hd : (s.effs e).dead = false) :
    WF (estart g e s) ∧ Ebk (estart g e s) := by
  obtain ⟨_, h1, _, h2, _⟩ := urun_spec hg i he hd
  unfold estart; exact dfr_ok h1.2 h2 _

theorem urun_rk (hg : g.Acyclic) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hd : (s.effs e).dead = false) : RK s (urun g e s) := by
  obtain ⟨h0, _, w1, _⟩ := urun_spec hg i he hd
  refine (isDirty_rk hg e s).trans (RK.trans (b := { (isDirty g e s).2 with eag := some ([], []) }) (RK.of rfl (fun _ _ => rfl) (fun _ => rfl)) ?_)
  exact rerun_rk hg w1 (h0.live ⟨he, hd⟩)

theorem userVisit_ra (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (h : RA s) : RA (userVisit g n s e) := by
  by_cases hr : URuns g e s
  · rw [userVisit_run hr]
    dsimp only
    obtain ⟨w, b⟩ := estart_ok hg i he hr.1
    have h1 : RA (estart g e s) := by
      have := (urun_rk hg i he hr.1).ra h
      unfold estart
      generalize urun g e s = u at this ⊢
      exact this.eff rfl rfl
    have h2 := (eturns_ind hg (P := RA) (fun s c w hc _ h => (eagerRun_rk hg w hc).ra h) (fun _ _ h => h.eff rfl rfl) (fun _ _ h => h.eff rfl rfl) n _ w b h1).1
    unfold estart at h2
    generalize eagerLoop g n _ = t at h2 ⊢
    exact h2.eff rfl rfl
  · unfold userVisit
    split
    · exact h
    · rename_i hd
      have hd' : (s.effs e).dead = false ∧ skipped s e = false := by simpa using hd
      dsimp only
      rw [ite_eq_right (fun h => hr ⟨hd'.1, hd'.2, h⟩)]
      exact (isDirty_rk hg e s).ra h

theorem users_ra (hg : g.Acyclic) (n : Nat) : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next) → RA s →
    RA (l.foldl (userVisit g n) s) ∧ ∀ e se, (e, se) ∈ uturns g n l s → RA se
  | [], _, _, _, h => ⟨h, fun _ _ h => nomatch h⟩
  | a :: l, s, i, hl, h => by
    have ha := hl a List.mem_cons_self
    obtain ⟨h1, h2, _⟩ := userVisit_go hg n i ha
    obtain ⟨x, y⟩ := users_ra hg n l _ h1 (fun d hd => Nat.lt_of_lt_of_le (hl d (List.mem_cons_of_mem _ hd)) h2.1.next) (userVisit_ra hg n i ha h)
    refine ⟨x, fun e se he => ?_⟩
    rcases List.mem_cons.mp he with he | he
    · rw [(Prod.mk.inj he).2]; exact h
    · exact y e se he

theorem process_ra (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (h : RA s) :
    RA (commitB g (afterTrav g n s)) ∧ RA (process g n s) := by
  obtain ⟨rj, u, lt, _⟩ := process_spec hg n i
  have h1 : RA (openB s) := (RK.of (s := s) (t := openB s) rfl (fun v _ => (openB_same s v).1.kind) (fun v => by
    unfold openB; dsimp only; split
    · rfl
    · split <;> rfl)).ra h
  have h2 : RA (afterTrav g n s) := (rounds_rk hg n n _ (openB_rj i).1).ra h1
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have g1 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
  have h3 : RA (commitB g (afterTrav g n s)) :=
    (RK.of (s := afterTrav g n s) (t := commitB g (afterTrav g n s)) (acts_next _ _) (fun v hv => (g1.1.stat v hv).kind) (fun v => commitB_ran _ v)).ra h2
  exact ⟨h3, (users_ra hg n _ _ u lt h3).1⟩

theorem batches_ra (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), PI g s → RA s → RA (batches g n m s)
  | 0, _, _, h => h
  | m + 1, s, i, h => by
    unfold batches
    split
    · exact batches_ra hg n m _ (process_spec hg n i).2.2.2.2.1 (process_ra hg n i h).2
    · exact h

theorem reach_ra (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Reach g f vals n s) : RA s := by
  induction h with
  | mount =>
    have e0 : (root0 f vals).effs 0 = ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩ :=
      fset_same (St.init (X := X) vals).effs 0 _
    obtain ⟨w, _⟩ := mount_go (g := g) hg f vals
    have h1 := (soft_begin (g := g) (E := (· = 0)) (root0 f vals) 0 rfl).go w
    have hl : Live (begin 0 (root0 f vals)) 0 := h1.live ⟨Nat.one_pos, by rw [e0]⟩
    have a := exec_rk hg f 0 (Run.new (root0 f vals)) _ h1.2 hl
    have h2 := exec_go hg f 0 (Run.new (root0 f vals)) _ h1.2 hl
    rw [mount_eq]
    have hb : (begin 0 (root0 f vals)).next = 1 := rfl
    generalize begin 0 (root0 f vals) = s0 at a h2 hl hb ⊢
    generalize exec g f 0 (Run.new (root0 f vals)) s0 = y at a h2 ⊢
    have b := a.trans (finish_rk g 0 y.2 (h2.live hl).1)
    intro v hv
    unfold Rk
    by_cases h0 : v = 0
    · right; subst h0; rw [up_self]
      show ((finish 0 _ _).effs 0).ran = true
      rw [finish_ran, ite_eq_left rfl]
    · rw [up_other _ h0]
      exact b.2 v hv (Or.inl (by rw [hb]; exact Nat.one_le_iff_ne_zero.mpr h0))
  | step op hr ih =>
    obtain ⟨i, _⟩ := reach_pi hg hr
    cases op with
    | set j v =>
      have hs := soft_write (g := g) (E := fun _ => False) none j v _ i.wf (fun _ h => nomatch h)
      exact (RK.of hs.next (fun v _ => (hs.same v).kind) (write_ran _ _ _ _)).ra ih
    | flush =>
      show RA (flush g n _)
      unfold flush
      split
      · rename_i s _ _
        exact batches_ra hg n n { s with view := some s.prev } ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos,
          i.ds, i.cl, i.lst, i.ust, i.opn, i.acl, i.coll, i.upds, i.dfr, i.eag⟩ ih
      · exact ih

theorem batch_ran (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Batch g f vals n s) : RA s := by
  induction h with
  | first h _ => exact (reach_ra hg h).eff rfl rfl
  | next hb _ ih => exact (process_ra hg n (batch_pi hg hb) ih).2

end SvelteReactivity.Pkg07Reactivity07
