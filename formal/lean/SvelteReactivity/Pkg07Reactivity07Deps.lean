/-
  Annex D.1, package 07-reactivity-07: a recorded version of a source is never greater than the version of the source
  (`exec_dk`, `rerun_dk`), so an effect whose source changes is found dirty by IsDirty (`isDirty_stale`).

  Clause references: sec-updatereaction, sec-commitdependencies, sec-isdirty.
-/
import SvelteReactivity.Pkg07Reactivity07Process

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-- The versions of sources in `l` are not greater than the current ones. -/
def Dk (l : List (Dep (Except X V))) (d : DS V X Unit) : Prop := ∀ p ∈ l, ∀ i, p.sig = .src i → p.ver ≤ d.sver i

/-- All recorded versions of sources are not greater than the current ones. -/
def DK (s : St V X) : Prop := ∀ v < s.next, Dk (s.effs v).deps s.ds

theorem Dk.mono {l : List (Dep (Except X V))} {d d' : DS V X Unit} (h : Dk l d) (hs : ∀ i, d.sver i ≤ d'.sver i) : Dk l d' :=
  fun p hp i hi => Nat.le_trans (h p hp i hi) (hs i)

theorem Dk.nil {d : DS V X Unit} : Dk [] d := fun _ h => nomatch h

theorem DK.of {s t : St V X} (h : DK s) (hn : t.next = s.next) (hd : ∀ v, (t.effs v).deps = (s.effs v).deps)
    (hs : ∀ i, s.ds.sver i ≤ t.ds.sver i) : DK t := by
  intro v hv
  rw [hd v]; exact (h v (hn ▸ hv)).mono hs

theorem mark_deps (act : Option Nat) (i : Nat) (s : St V X) (v : Nat) : ((mark act i s).effs v).deps = (s.effs v).deps := by
  have h : ∀ (l : List Nat) (f : ER V X → Status), ((setSt l f s).effs v).deps = (s.effs v).deps := by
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

theorem write_dk {act : Option Nat} {i : Nat} {v : V} {s : St V X} (hi : Inv g s.ds) (h : DK s) (w : WF s) :
    DK (write g act i v s) := by
  have hf := soft_write (g := g) (E := fun a => act = some a) act i v s w (fun _ h => h)
  refine h.of hf.next (fun x => ?_) (hf.ds hi).2.2.1
  cases hq : g.srcEquals i v (s.ds.sval i) with
  | true => unfold write; rw [hq]; rfl
  | false => rw [write_eq hq]; exact mark_deps act i _ x

theorem schedSelf_deps (e : Nat) (x : Status) (s : St V X) (v : Nat) : ((schedSelf e x s).effs v).deps = (s.effs v).deps := by
  show (fset s.effs e _ v).deps = _
  rw [fset_apply]; split
  · rename_i h; subst h; rfl
  · rfl

theorem finish_deps (e : Nat) (r : Run V X) (s : St V X) (v : Nat) : ((finish e r s).effs v).deps =
    if v = e then (if (s.effs e).kind = .branch then [] else r.acc) else (s.effs v).deps := by
  unfold finish
  dsimp only
  generalize hr : (if (s.effs e).kind = .branch then ({ r with acc := [] } : Run V X) else r) = r'
  have ha : r'.acc = if (s.effs e).kind = .branch then [] else r.acc := by rw [← hr]; split <;> rfl
  have h1 : ∀ t : St V X, ((recheck e t).effs v).deps = (t.effs v).deps := by
    intro t; unfold recheck; dsimp only; split
    · exact schedSelf_deps _ _ _ _
    · rfl
  have h2 : ∀ t : St V X, ((selfInval e r' t).effs v).deps = (t.effs v).deps := by
    intro t; unfold selfInval; dsimp only
    repeat' split
    all_goals first | rfl | exact schedSelf_deps _ _ _ _
  have h3 : ∀ t : St V X, ((weaken e r' t).effs v).deps = (t.effs v).deps := by
    intro t; unfold weaken; split
    · rfl
    · show (fset t.effs e _ v).deps = _
      rw [fset_apply]; split
      · rename_i h; subst h; rfl
      · rfl
  rw [h1, h2, h3, ← ha]
  show (fset s.effs e _ v).deps = _
  rw [fset_apply]; split <;> rfl

theorem finish_ds (e : Nat) (r : Run V X) (s : St V X) : (finish e r s).ds = s.ds ∧ (finish e r s).next = s.next := by
  have h1 : ∀ t : St V X, (recheck e t).ds = t.ds ∧ (recheck e t).next = t.next := by
    intro t; unfold recheck; dsimp only; split <;> exact ⟨rfl, rfl⟩
  have h2 : ∀ (r' : Run V X) (t : St V X), (selfInval e r' t).ds = t.ds ∧ (selfInval e r' t).next = t.next := by
    intro r' t; unfold selfInval; dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have h3 : ∀ (r' : Run V X) (t : St V X), (weaken e r' t).ds = t.ds ∧ (weaken e r' t).next = t.next := by
    intro r' t; unfold weaken; split <;> exact ⟨rfl, rfl⟩
  unfold finish
  dsimp only
  exact ⟨((h1 _).1.trans (h2 _ _).1).trans (h3 _ _).1, ((h1 _).2.trans (h2 _ _).2).trans (h3 _ _).2⟩

theorem finish_dk {e : Nat} {r : Run V X} {s : St V X} (h : DK s) (ha : Dk r.acc s.ds) : DK (finish e r s) := by
  intro v hv
  rw [(finish_ds e r s).2] at hv
  rw [(finish_ds e r s).1, finish_deps]
  split
  · split
    · exact Dk.nil
    · exact ha
  · exact h v hv

theorem applySel_deps (e : Nat) (ks : List Nat) (s : St V X) (v : Nat) : ((applySel g e ks s).effs v).deps = (s.effs v).deps := by
  unfold applySel destroyAll
  dsimp only
  split <;> split <;> (try split) <;> rfl

theorem select_same (e : Nat) (ks : List Nat) (s : St V X) (v : Nat) : ((select g e ks s).effs v).deps = (s.effs v).deps := by
  have h0 : ∀ cs : List Nat, (revalid cs s).effs = s.effs := by
    intro cs; unfold revalid; dsimp only; split <;> rfl
  have h1 : ∀ s0 : St V X, s0 = (if ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)).isEmpty then s
      else revalid ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)) s) → s0.effs = s.effs := by
    intro s0 h; rw [h]; split
    · rfl
    · exact h0 _
  unfold select
  dsimp only
  generalize hs : (if ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)).isEmpty then s
      else revalid ((s.effs e).kids.filter (fun c => isSkip s c && ks.contains (s.effs c).key)) s) = s0
  have h2 := h1 s0 hs.symm
  split
  · exact congrArg (fun f => (f v).deps) h2
  · exact (applySel_deps _ _ _ _).trans (congrArg (fun f => (f v).deps) h2)

theorem create_dk {kd : Kd} {nm : Nat} {f : Fn V X} {e k : Nat} {s : St V X} (he : e < s.next) (h : DK s) :
    DK (create kd nm f e k s) := by
  intro v hv
  have hv : v < s.next + 1 := hv
  show Dk _ s.ds
  by_cases h1 : v = s.next
  · subst h1; rw [create_new he]; exact Dk.nil
  · by_cases h2 : v = e
    · subst h2; rw [create_par]; exact h v he
    · rw [create_old h2 h1]; exact h v (by omega)

theorem begin_dk {e : Nat} {s : St V X} (h : DK s) : DK (begin e s) := by
  refine h.of rfl (fun v => ?_) (fun _ => Nat.le_refl _)
  by_cases hv : v = e
  · subst hv; rw [begin_self]
  · rw [begin_other _ hv]

/-- The functions of effects keep `DK`, and what they record satisfies it. -/
theorem exec_dk (hg : g.Acyclic) : ∀ (f : Fn V X) (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → Inv g s.ds → DK s → Dk r.acc s.ds →
    DK (exec g f e r s).1 ∧ Dk (exec g f e r s).2.acc (exec g f e r s).1.ds := by
  have ch : ∀ {body : Fn V X} {kd : Kd} {nm e k : Nat} {s : St V X}, (∀ (e : Nat) (r : Run V X) (s : St V X), WF s → Live s e → Inv g s.ds → DK s →
      Dk r.acc s.ds → DK (exec g body e r s).1 ∧ Dk (exec g body e r s).2.acc (exec g body e r s).1.ds) → kd ≠ .user → WF s → Live s e →
      (∀ c ∈ (s.effs e).kids, (s.effs c).key ≠ k) → ((s.effs e).kind ≠ .block → (s.effs e).cnt ≤ k) → Inv g s.ds → DK s →
      DK (child g kd nm body e k s).1 := by
    intro body kd nm e k s ih hu w he hk hc hi h
    have h1 := start_go (g := g) (kd := kd) (nm := nm) (body := body) hu w he hk hc
    have hl : Live (begin s.next (create kd nm body e k s)) s.next := by
      refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [begin_self]; exact (create_live he.1).2
    obtain ⟨a, b⟩ := ih s.next (Run.new (create kd nm body e k s)) _ h1.2 hl (h1.1.ds hi).1 (begin_dk (create_dk he.1 h)) Dk.nil
    exact finish_dk a b
  intro f
  induction f with
  | ret td =>
    intro e r s _ _ _ h ha
    refine ⟨h.of rfl (fun v => ?_) (fun _ => Nat.le_refl _), ha⟩
    show ((s.up e (fun x => { x with td := td })).effs v).deps = _
    by_cases hv : v = e
    · subst hv; rw [up_self]
    · rw [up_other _ hv]
  | read sg k ih =>
    intro e r s w he hi h ha
    have hd := get_ds hg sg hi
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    have mono : ∀ i, s.ds.sver i ≤ (XM.get g sg s.ds).1.sver i := fun i => by rw [hd.2.2.1]; exact Nat.le_refl _
    refine ih _ e _ _ h1.2 (h1.live he) hd.1 (h.of rfl (fun _ => rfl) mono) ?_
    split
    · exact ha.mono mono
    · intro p hp i hpi
      dsimp only at hp
      unfold recordX at hp
      split at hp
      · exact ha.mono mono p hp i hpi
      · rcases List.mem_append.mp hp with hp | hp
        · exact ha.mono mono p hp i hpi
        · rw [List.mem_singleton] at hp; subst hp
          dsimp only at hpi ⊢; subst hpi; exact Nat.le_refl _
  | readU sg k ih =>
    intro e r s w he hi h ha
    have hd := get_ds hg sg hi
    have h1 := (soft_get hg (E := (· = e)) s sg).go w
    have mono : ∀ i, s.ds.sver i ≤ (XM.get g sg s.ds).1.sver i := fun i => by rw [hd.2.2.1]; exact Nat.le_refl _
    exact ih _ e _ _ h1.2 (h1.live he) hd.1 (h.of rfl (fun _ => rfl) mono) (ha.mono mono)
  | write i v next ih =>
    intro e r s w he hi h ha
    have h1 := (soft_write (g := g) (E := (· = e)) (some e) i v s w (fun a h => (Option.some.inj h).symm)).go w
    have hd := h1.1.ds hi
    refine ih e _ _ h1.2 (h1.live he) hd.1 (write_dk hi h w) ?_
    split <;> exact ha.mono hd.2.2.1
  | say l next ih =>
    intro e r s w he hi h ha
    have h1 := (soft_say (g := g) (E := (· = e)) s e [l]).go w
    exact ih e _ _ h1.2 (h1.live he) hi h ha
  | look n k ih => intro e r s w he hi h ha; exact ih _ e r s w he hi h ha
  | elem n v next ih =>
    intro e r s w he hi h ha
    have h1 := (soft_els (g := g) (E := (· = e)) s (s.els ++ [⟨e, n, v⟩])).go w
    exact ih e _ _ h1.2 (h1.live he) hi h ha
  | text n v next ih =>
    intro e r s w he hi h ha
    have h1 := (soft_els (g := g) (E := (· = e)) s
      (s.els.map (fun x => if some x.own = (s.effs e).parent ∧ x.lab = n then { x with txt := v } else x))).go w
    exact ih e _ _ h1.2 (h1.live he) hi h ha
  | spawn kd nm body next ihb ihn =>
    intro e r s w he hi h ha
    rw [exec_spawn]
    split
    · exact ihn e r s w he hi h ha
    · rename_i hk
      split
      · rename_i hu; subst hu
        have h1 := enlist_go (g := g) (nm := nm) (body := body) w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have e1 : (enlist s.next (create .user nm body e (s.effs e).cnt s)).ds = s.ds ∧
            (enlist s.next (create .user nm body e (s.effs e).cnt s)).effs = (create .user nm body e (s.effs e).cnt s).effs ∧
            (enlist s.next (create .user nm body e (s.effs e).cnt s)).next = (create .user nm body e (s.effs e).cnt s).next := by
          unfold enlist; split
          · exact ⟨rfl, rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl, rfl⟩
        refine ihn e _ _ h1.2 (h1.live he) (by rw [e1.1]; exact hi) ?_ (by rw [e1.1]; exact ha)
        exact (create_dk he.1 h).of e1.2.2 (fun v => by rw [e1.2.1]) (fun i => by rw [e1.1]; exact Nat.le_refl _)
      · rename_i hu
        have h1 := child_go (kd := kd) (nm := nm) (exec_go hg body) hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _)
        have h2 := ch (kd := kd) (nm := nm) ihb hu w he (cnt_new w he hk) (fun _ => Nat.le_refl _) hi h
        have hd := h1.1.ds hi
        refine ihn e _ _ h1.2 (h1.live he) hd.1 h2 ?_
        split <;> exact ha.mono hd.2.2.1
  | pick ks content ih =>
    intro e r s w he hi h ha
    rw [exec_pick]
    split
    · rename_i hk
      have : ∀ (l : List Nat) (s : St V X), WF s → Live s e → (s.effs e).kind = .block → Inv g s.ds → DK s → DK (l.foldl (pickStep g content e) s) := by
        intro l
        induction l with
        | nil => exact fun s _ _ _ _ h => h
        | cons k l ihl =>
          intro s w he hk hi h
          rw [List.foldl_cons]
          have h1 : Go g (· = e) s (pickStep g content e s k) := picks_go (fun k => exec_go hg (content k)) [k] w he hk
          refine ihl _ h1.2 (h1.live he) ((h1.1.stat e he.1).kind.trans hk) (h1.1.ds hi).1 ?_
          unfold pickStep
          split
          · exact h
          · rename_i hh
            exact ch (ih k) (by decide) w he (hasKey_false (by simpa using hh)) (fun h => absurd hk h) hi h
      have g1 := picks_go (fun k => exec_go hg (content k)) (sortKeys ks) w he hk
      have g2 := select_go (g := g) e ks g1.2 (g1.live he)
      have d1 := this (sortKeys ks) s w he hk hi h
      have hds : (select g e ks ((sortKeys ks).foldl (pickStep g content e) s)).next = ((sortKeys ks).foldl (pickStep g content e) s).next := by
        generalize ((sortKeys ks).foldl (pickStep g content e) s) = x
        have h0 : ∀ cs : List Nat, (revalid cs x).next = x.next := by
          intro cs; unfold revalid; dsimp only; split <;> rfl
        unfold select
        dsimp only
        split
        · split
          · rfl
          · exact h0 _
        · split
          · rfl
          · exact h0 _
      refine ⟨d1.of hds (select_same e ks _) (g2.1.ds (g1.1.ds hi).1).2.2.1, ?_⟩
      exact ha.mono ((g1.seq w g2 he).1.ds hi).2.2.1
    · exact ⟨h, ha⟩

theorem prep_dk {e : Nat} {s : St V X} (w : WF s) (he : Live s e) (hi : Inv g s.ds) (h : DK s) : DK (prep g e s) := by
  have hg := prep_go (g := g) e w he
  have hd : ∀ v, ((prep g e s).effs v).deps = (s.effs v).deps := by
    intro v
    unfold prep
    dsimp only
    have h1 : ((if (s.effs e).kind = .block then s else destroyAll g (s.effs e).kids (s.up e (fun x => { x with kids := [] }))).effs v).deps
        = (s.effs v).deps := by
      split
      · rfl
      · have : ((s.up e (fun x => { x with kids := [] })).effs v).deps = (s.effs v).deps := by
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
  have hn : (prep g e s).next = s.next := by
    unfold prep; dsimp only
    split <;> rfl
  exact h.of hn hd (hg.1.ds hi).2.2.1

theorem rerun_dk (hg : g.Acyclic) {e : Nat} {s : St V X} (w : WF s) (he : Live s e) (hi : Inv g s.ds) (h : DK s) : DK (rerun g e s) := by
  rw [rerun_eq]
  have h1 := prep_go (g := g) e w he
  have h2 := (soft_begin (g := g) (E := (· = e)) (prep g e s) e rfl).go h1.2
  obtain ⟨a, b⟩ := exec_dk hg (s.effs e).fn e (Run.new (prep g e s)) _ h2.2 (h2.live (h1.live he)) (h2.1.ds (h1.1.ds hi).1).1
    (begin_dk (prep_dk w he hi h)) Dk.nil
  exact finish_dk a b

theorem isDirty_deps (e : Nat) (s : St V X) (v : Nat) : (((isDirty g e s).2).effs v).deps = (s.effs v).deps := by
  unfold isDirty
  split
  · rfl
  · rfl
  · dsimp only; split
    · rfl
    · by_cases hv : v = e
      · subst hv; rw [up_self]
      · rw [up_other _ hv]

theorem isDirty_dk (hg : g.Acyclic) {e : Nat} {s : St V X} (hi : Inv g s.ds) (h : DK s) : DK (isDirty g e s).2 :=
  h.of (isDirty_same e s).1 (isDirty_deps e s) ((isDirty_soft hg e s).ds hi).2.2.1

/-- **IsDirty finds an effect whose source has changed**: the effect is not `clean`, and a source that it read has
  another version than the one that it recorded (sec-isdirty). -/
theorem isDirty_stale (hg : g.Acyclic) {e : Nat} {s : St V X} (hi : Inv g s.ds) (hc : (s.effs e).status ≠ .clean)
    {p : Dep (Except X V)} (hp : p ∈ (s.effs e).deps) {i : Nat} (hs : p.sig = .src i) (hv : s.ds.sver i ≠ p.ver) :
    (isDirty g e s).1 = true := by
  have key : ∀ (l : List (Dep (Except X V))) (d : DS V X Unit), Inv g d → p ∈ l → d.sver i ≠ p.ver → (checkDeps g l d).1 = true := by
    intro l
    induction l with
    | nil => exact fun _ _ h => nomatch h
    | cons q l ih =>
      intro d hd hq hne
      have h1 := get_ds hg q.sig hd
      unfold checkDeps
      dsimp only
      split
      · rename_i h
        rcases List.mem_cons.mp hq with hq | hq
        · subst hq
          rw [hs] at h h1
          exact absurd h (by show (XM.get g (.src i) d).1.sver i ≠ _; rw [h1.2.2.1]; exact hne)
        · exact ih _ h1.1 hq (by rw [h1.2.2.1]; exact hne)
      · rfl
  unfold isDirty
  split
  · rename_i h; exact absurd h hc
  · rfl
  · dsimp only
    rw [key _ _ hi hp hv]; rfl

/-! ### Batches keep the bound -/

theorem tstep_dk (hg : g.Acyclic) {e : Nat} {ks : List Nat} {s t : St V X} (h : Vis g e s ks t) (w : WF s) (he : e < s.next)
    (hi : Inv g s.ds) (hd : DK s) (heq : ∃ w, tstep g (e :: w, s) = (ks ++ w, t)) : DK t := by
  by_cases hr : Runs g e s
  · rw [h.run hr]
    have h0 := (isDirty_soft hg e s).go w
    exact rerun_dk hg h0.2 (h0.live ⟨he, hr.1⟩) (h0.1.ds hi).1 (isDirty_dk hg hi hd)
  · obtain ⟨w', heq⟩ := heq
    have : ∀ v, (t.effs v).deps = (s.effs v).deps := by
      have : t = (tstep g (e :: w', s)).2 := by rw [heq]
      rw [this]
      intro v
      unfold tstep
      dsimp only
      split
      · rfl
      · rename_i h0
        split
        · split
          · rfl
          · by_cases hv : v = e
            · subst hv; rw [up_self]
            · rw [up_other _ hv]
        · rfl
        · rename_i h2 h3
          have : ¬ (isDirty g e s).1 = true := fun h => hr ⟨by simpa using h0, h2, h3, h⟩
          rw [ite_eq_right this]; exact isDirty_deps e s v
    exact hd.of (h.norun hr).1 this (h.go.1.ds hi).2.2.1

theorem trav_dk (hg : g.Acyclic) (n : Nat) (w : List Nat) (s : St V X) (i : TI w s) (hi : Inv g s.ds) (hd : DK s) :
    DK (trav g n (w, s)).2 ∧ ∀ e sv, (e, sv) ∈ trace g n (w, s) → DK sv ∧ Inv g sv.ds := by
  induction n generalizing w s with
  | zero => exact ⟨hd, fun _ _ h => nomatch h⟩
  | succ n ih =>
    cases w with
    | nil => exact ⟨hd, fun _ _ h => nomatch h⟩
    | cons e w =>
      have he := i.lt e List.mem_cons_self
      obtain ⟨ks, t, heq, h⟩ := tstep_vis hg (w := w) i.wf he
      rw [trav_cons, trace_cons, heq]
      obtain ⟨a, b⟩ := ih (ks ++ w) t (h.ti i) (h.go.1.ds hi).1 (tstep_dk hg h i.wf he hi hd ⟨w, heq⟩)
      refine ⟨a, fun e' sv hm => ?_⟩
      rcases List.mem_cons.mp hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm; exact ⟨hd, hi⟩
      · exact b e' sv hm

theorem round_dk (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RJ g s) (hd : DK s) : DK (resolve s) ∧ DK (round g n s) := by
  have m := resolve_mk i
  have h1 : DK (resolve s) := DK.of (s := s) hd (by rw [m.next]) (fun v => m.deps v) (fun _ => by rw [resolve_eq i]; exact Nat.le_refl _)
  obtain ⟨ti, _⟩ := rtrav_go hg n i
  have h2 := (trav_dk hg n [0] _ ti (by rw [resolve_eq i]; exact i.ds) h1).1
  refine ⟨h1, ?_⟩
  rw [round_eq]; split <;> exact h2

theorem rounds_dk (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → DK s → DK (rounds g n m s) ∧ ∀ r ∈ starts g n m s, DK r
  | 0, s, _, h => by unfold rounds; exact ⟨h, fun _ h => nomatch h⟩
  | m + 1, s, i, h => by
    unfold rounds starts
    split
    · exact ⟨h, fun _ h => nomatch h⟩
    · obtain ⟨a, b⟩ := rounds_dk hg n m _ (round_rj hg n i) (round_dk hg n i h).2
      refine ⟨a, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with hr | hr
      · subst hr; exact h
      · exact b r hr

theorem commitB_dk {s : St V X} (h : DK s) (hf : Go g (fun v => ∃ a ∈ s.acts, v = a.block) (closeB s) (commitB g s)) (hi : Inv g s.ds) :
    DK (commitB g s) := by
  have hd : ∀ (l : List (Act V)) (t : St V X) (v : Nat), ((l.foldl (applyAct g) t).effs v).deps = (t.effs v).deps ∧
      (l.foldl (applyAct g) t).next = t.next := by
    intro l
    induction l with
    | nil => exact fun _ _ => ⟨rfl, rfl⟩
    | cons a l ih =>
      intro t v
      rw [List.foldl_cons]
      refine ⟨(ih _ v).1.trans ?_, (ih _ v).2.trans ?_⟩
      · unfold applyAct; split
        · rfl
        · exact applySel_deps (g := g) _ _ _ v
      · unfold applyAct; split <;> rfl
  exact DK.of (s := closeB s) h (hd s.acts _ 0).2 (fun v => (hd s.acts _ v).1) (hf.1.ds hi).2.2.1

theorem eagerRun_dk (hg : g.Acyclic) {s : St V X} (w : WF s) {c : Nat} (hc : c < s.next) (hi : Inv g s.ds) (h : DK s) : DK (eagerRun g s c) := by
  unfold eagerRun
  split
  · exact h
  · rename_i hh
    refine rerun_dk hg w ⟨hc, ?_⟩ hi h
    cases hd : (s.effs c).dead with
    | false => rfl
    | true => rw [hd] at hh; exact absurd rfl hh

theorem chain_dk (hg : g.Acyclic) : ∀ (l : List Nat) (s : St V X), WF s → (∀ c ∈ l, c < s.next) → Inv g s.ds → DK s →
    DK (l.foldl (eagerRun g) s)
  | [], _, _, _, _, h => h
  | c :: l, s, w, hl, hi, h => by
    rw [List.foldl_cons]
    have hc := hl c List.mem_cons_self
    have h1 := eagerRun_go hg w hc
    exact chain_dk hg l _ h1.2 (fun d hd => Nat.lt_of_lt_of_le (hl d (List.mem_cons_of_mem _ hd)) h1.1.next) (h1.1.ds hi).1
      (eagerRun_dk hg w hc hi h)

theorem estep_dk (hg : g.Acyclic) {s : St V X} (w : WF s) (hb : Ebk s) (hi : Inv g s.ds) (h : DK s) : DK (estep g s) := by
  unfold estep
  split
  · rename_i b t d hs
    dsimp only
    split
    · exact h
    · refine chain_dk hg _ _ (w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) (fun c hc => ?_) hi h
      show c < s.next
      rcases List.mem_append.mp hc with hc | hc
      · rw [List.mem_reverse, List.mem_filter] at hc
        have := hc.2
        rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
        exact (hb _ _ hs c (this.imp (List.mem_cons_of_mem _) id)).1
      · rw [List.mem_singleton] at hc; subst hc; exact (hb _ _ hs c (Or.inl List.mem_cons_self)).1
  · exact h

theorem eagerLoop_dk (hg : g.Acyclic) : ∀ (n : Nat) (s : St V X), WF s → Ebk s → Inv g s.ds → DK s → DK (eagerLoop g n s)
  | 0, _, _, _, _, h => h
  | n + 1, s, w, hb, hi, h => by
    unfold eagerLoop
    split
    · rename_i b t d hs
      have hn : s.eag ≠ none := by rw [hs]; exact fun h => nomatch h
      obtain ⟨g1, g2, _⟩ := estep_go hg (P := fun _ => False) w hb hn (fun _ h => h.elim)
      exact eagerLoop_dk hg n _ g1.2.ofnz g2 (g1.1.ds hi).1 (estep_dk hg w hb hi h)
    · exact h

/-- What holds when the eager re-runs that follow the run of user effect `e` start. -/
theorem urun_spec (hg : g.Acyclic) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (hd : (s.effs e).dead = false) :
    Go g (· = e) s (isDirty g e s).2 ∧
    Go g (· = e) { (isDirty g e s).2 with eag := some ([], []) } (urun g e s) ∧
    WF ({ (isDirty g e s).2 with eag := some ([], []) } : St V X) ∧
    Ebk (urun g e s) ∧ (∃ l, (urun g e s).eag = some (l, [])) := by
  have h0 := (isDirty_soft hg e s).go i.wf
  have hl0 := h0.live ⟨he, hd⟩
  have w1 : WF ({ (isDirty g e s).2 with eag := some ([], []) } : St V X) :=
    h0.2.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have h1 : Go g (· = e) { (isDirty g e s).2 with eag := some ([], []) } (urun g e s) := rerun_go (g := g) hg e w1 hl0
  refine ⟨h0, h1, w1, ?_, ?_⟩
  · refine Ebk.grow (g := g) (s := { (isDirty g e s).2 with eag := some ([], []) }) ?_ h1.1 (fun h => nomatch h)
    intro a d he b hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact hb.elim (fun h => nomatch h) (fun h => nomatch h)
  · obtain ⟨l, h, _⟩ := h1.1.eag.2 [] [] rfl
    exact ⟨_, h⟩

theorem userVisit_dk (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) (h : DK s) :
    DK (userVisit g n s e) := by
  by_cases hd : ((s.effs e).dead || skipped s e) = true
  · unfold userVisit; rw [ite_eq_left hd]; exact h
  · have hd' : (s.effs e).dead = false ∧ skipped s e = false := by simpa using hd
    by_cases hi : (isDirty g e s).1 = true
    · obtain ⟨h0, h1, w1, h2, l, h3⟩ := urun_spec hg i he hd'.1
      have d1 : DK (urun g e s) := rerun_dk hg w1 (h0.live ⟨he, hd'.1⟩) (h0.1.ds i.ds).1 (isDirty_dk hg i.ds h)
      have i1 := (h1.1.ds (h0.1.ds i.ds).1).1
      have w2 := h1.2
      rw [userVisit_run ⟨hd'.1, hd'.2, hi⟩]
      dsimp only
      generalize urun g e s = u at h2 h3 d1 i1 w2 ⊢
      have := eagerLoop_dk hg n { u with dfr := some s.early } (w2.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) h2 i1 d1
      exact this
    · unfold userVisit; rw [ite_eq_right hd, ite_eq_right hi]; exact isDirty_dk hg i.ds h

theorem users_dk (hg : g.Acyclic) (n : Nat) : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next) → DK s →
    DK (l.foldl (userVisit g n) s) ∧ ∀ e se, (e, se) ∈ uturns g n l s → DK se
  | [], _, _, _, h => ⟨h, fun _ _ h => nomatch h⟩
  | a :: l, s, i, hl, h => by
    have ha := hl a List.mem_cons_self
    obtain ⟨h1, h2, _⟩ := userVisit_go hg n i ha
    obtain ⟨x, y⟩ := users_dk hg n l _ h1 (fun d hd => Nat.lt_of_lt_of_le (hl d (List.mem_cons_of_mem _ hd)) h2.1.next)
      (userVisit_dk hg n i ha h)
    refine ⟨x, fun e se hm => ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm; exact h
    · exact y e se hm

theorem process_dk (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (h : DK s) :
    DK (openB s) ∧ DK (afterTrav g n s) ∧ DK (commitB g (afterTrav g n s)) ∧ DK (process g n s) := by
  have h1 : DK (openB s) := h.of rfl (fun v => (openB_same s v).2) (fun _ => Nat.le_refl _)
  have j := (openB_rj i).1
  have h2 := (rounds_dk hg n n _ j h1).1
  have rj := rounds_rj hg n n _ j
  obtain ⟨_, u, lt, _⟩ := process_spec hg n i
  have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  have h3 := commitB_dk h2 (acts_foldl (g := g) _ _ w rj.acl).1 rj.ds
  exact ⟨h1, h2, h3, (users_dk hg n _ _ u lt h3).1⟩

theorem batches_dk (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), PI g s → DK s → DK (batches g n m s)
  | 0, _, _, h => h
  | m + 1, s, i, h => by
    unfold batches
    split
    · exact batches_dk hg n m _ (process_spec hg n i).2.2.2.2.1 (process_dk hg n i h).2.2.2
    · exact h

theorem reach_dk (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Reach g f vals n s) : DK s := by
  induction h with
  | mount =>
    have e0 : (root0 f vals).effs 0 = ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩ :=
      fset_same (St.init (X := X) vals).effs 0 _
    obtain ⟨w, _⟩ := mount_go (g := g) hg f vals
    have h1 := (soft_begin (g := g) (E := (· = 0)) (root0 f vals) 0 rfl).go w
    have hl : Live (begin 0 (root0 f vals)) 0 := h1.live ⟨Nat.one_pos, by rw [e0]⟩
    have h0 : DK (root0 f vals) := fun v hv => by
      have hv : v < 1 := hv
      have : v = 0 := by omega
      subst this; rw [e0]; exact Dk.nil
    obtain ⟨a, b⟩ := exec_dk hg f 0 (Run.new (root0 f vals)) _ h1.2 hl (init_inv g vals) (begin_dk h0) Dk.nil
    have hf := finish_dk (e := 0) a b
    rw [mount_eq]
    generalize finish 0 _ _ = u at hf ⊢
    refine hf.of rfl (fun v => ?_) (fun _ => Nat.le_refl _)
    by_cases hv : v = 0
    · subst hv; rw [up_self]
    · rw [up_other _ hv]
  | step op hr ih =>
    obtain ⟨i, _⟩ := reach_pi hg hr
    cases op with
    | set j v => exact write_dk i.ds ih i.wf
    | flush =>
      show DK (flush g n _)
      unfold flush
      split
      · rename_i s _ _
        exact batches_dk hg n n { s with view := some s.prev } ⟨i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), i.pos,
          i.ds, i.cl, i.lst, i.ust, i.opn, i.acl, i.coll, i.upds, i.dfr, i.eag⟩ ih
      · exact ih

theorem batch_dk (hg : g.Acyclic) {f : Fn V X} {vals : Nat → V} {n : Nat} {s : St V X} (h : Batch g f vals n s) : DK s := by
  induction h with
  | first h _ => exact (reach_dk hg h).of rfl (fun _ => rfl) (fun _ => Nat.le_refl _)
  | next hb _ ih => exact (process_dk hg n (batch_pi hg hb) ih).2.2.2

end SvelteReactivity.Pkg07Reactivity07
