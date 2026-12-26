/-
  Annex D.1, package 07-reactivity-07: a branch that an eager re-run deselects stays deselected
  ([[ref:reactivity.effect.eager-block]]): from the re-run to the commit of the next batch, no effect in it runs and it keeps
  its place in the document, unless its block runs again; the commit destroys it (`deselected_stays`).

  Clause references: sec-runeagerblocks, sec-runusereffects, sec-traverseeffecttree, sec-processbatch.
-/
import SvelteReactivity.Pkg07Reactivity07Eager

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### What is kept -/

/-- The fields of a record that no check and no list of the batch changes. -/
structure Sm (a b : ER V X) : Prop where
  kind : b.kind = a.kind
  parent : b.parent = a.parent
  key : b.key = a.key
  shown : b.shown = a.shown
  dead : b.dead = a.dead

theorem Sm.refl (a : ER V X) : Sm a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The branch `c` of the block effect `b` is deselected in `s` and has the place that it had in `T`, and the function of the
  effect `u` below it has not been called since (`l` is the log since `T`). -/
structure Dsl (T : St V X) (b c u : Nat) (s : St V X) (l : List (Ev V)) : Prop where
  bl : b < s.next
  ul : u < s.next
  kb : (s.effs b).kind = .block
  kc : (s.effs c).kind = .branch
  pc : (s.effs c).parent = some b
  sk : isSkip s c = true
  anc : Anc s c u
  shn : (s.effs c).shown = (T.effs c).shown
  dd : (s.effs c).dead = true → (T.effs c).dead = true ∨ (s.effs b).dead = true
  nru : Ev.run u ∉ l

/-- `Dsl` holds since `T`, unless the function of `b` has been called since. -/
def Ds (T : St V X) (b c u : Nat) (s : St V X) : Prop := ∃ l, s.log = T.log ++ l ∧ (Ev.run b ∉ l → Dsl T b c u s l)

theorem Anc.par {s t : St V X} (h : ∀ v, (t.effs v).parent = (s.effs v).parent) {a v : Nat} (ha : Anc s a v) : Anc t a v := by
  induction ha with
  | refl => exact .refl
  | step hp _ ih => exact .step ((h _).trans hp) ih

/-- A step that runs nothing and changes no action. -/
theorem Ds.still {T s t : St V X} {b c u : Nat} (h : Ds T b c u s) (h1 : t.log = s.log) (h2 : t.next = s.next) (h3 : t.acts = s.acts)
    (h4 : ∀ v, Sm (s.effs v) (t.effs v)) : Ds T b c u t := by
  obtain ⟨l, a, d⟩ := h
  refine ⟨l, h1.trans a, fun hn => ?_⟩
  have d := d hn
  refine ⟨h2 ▸ d.bl, h2 ▸ d.ul, (h4 b).kind.trans d.kb, (h4 c).kind.trans d.kc, (h4 c).parent.trans d.pc, ?_, d.anc.par (fun v => (h4 v).parent),
    (h4 c).shown.trans d.shn, fun hd => ?_, d.nru⟩
  · rw [isSkip_congr h3 (h4 c).kind (h4 c).parent (h4 c).key]; exact d.sk
  · rw [(h4 b).dead]; exact d.dd ((h4 c).dead.symm.trans hd)

/-- A step in which `b` runs, or in which neither `b` nor the branch `c` nor `u` runs. -/
theorem Ds.step {E : Nat → Prop} {T s t : St V X} {b c u : Nat} (h : Ds T b c u s) (w : WF s) (gg : Go g E s t)
    (hE : RunIn b s t ∨ ((s.effs b).kind = .block → (s.effs c).kind = .branch → isSkip s c = true → Anc s c u → ¬ E b ∧ ¬ E c ∧ ¬ E u)) : Ds T b c u t := by
  obtain ⟨l, a, d⟩ := h
  obtain ⟨l', x, y, _⟩ := gg.1.log
  refine ⟨l ++ l', by rw [x, a, List.append_assoc], fun hn => ?_⟩
  have hn1 : Ev.run b ∉ l := fun h => hn (List.mem_append_left _ h)
  have hn2 : Ev.run b ∉ l' := fun h => hn (List.mem_append_right _ h)
  have d := d hn1
  have hE := hE.resolve_left (fun ⟨l2, z, z'⟩ => hn2 (by
    have := List.append_cancel_left (x.symm.trans z)
    rw [this]; exact z'))
  obtain ⟨eb, ec, eu⟩ := hE d.kb d.kc d.sk d.anc
  have cl : c < s.next := Nat.lt_of_le_of_lt (d.anc.le w d.ul) d.ul
  have st := gg.1.stat c cl
  refine ⟨Nat.lt_of_lt_of_le d.bl gg.1.next, Nat.lt_of_lt_of_le d.ul gg.1.next, (gg.1.stat b d.bl).kind.trans d.kb, st.kind.trans d.kc,
    st.parent.trans d.pc, ?_, (Anc.congr w (fun v hv => (gg.1.stat v hv).parent) d.ul).mpr d.anc, ?_, fun hd => ?_, fun hu => ?_⟩
  · rw [gg.1.acts c cl (fun p hp he => eb (Option.some.inj (d.pc.symm.trans hp) ▸ he))]; exact d.sk
  · exact (gg.1.shn c cl ec (fun p hp he => eb (Option.some.inj (d.pc.symm.trans hp) ▸ he))).trans d.shn
  · cases hb : (t.effs b).dead with
    | true => exact Or.inr rfl
    | false =>
      cases hc : (s.effs c).dead with
      | true =>
        rcases d.dd hc with h | h
        · exact Or.inl h
        · exact absurd ((gg.1.dead b d.bl h).symm.trans hb) (by decide)
      | false =>
        have hmem := ((w.par c cl b d.pc).2.2 hc).2
        rw [← gg.1.kids b d.bl eb hb] at hmem
        exact absurd (hd.symm.trans ((gg.2.kid b (Nat.lt_of_lt_of_le d.bl gg.1.next) c hmem).2.2 hb)) (by decide)
  · rcases List.mem_append.mp hu with hu | hu
    · exact d.nru hu
    · rcases y u hu with h | ⟨h, _⟩
      · exact eu h
      · exact absurd d.ul (Nat.not_lt.mpr h)

/-! ### The turns of the user effects -/

theorem isDirty_sm (e : Nat) (s : St V X) (v : Nat) : Sm (s.effs v) ((isDirty g e s).2.effs v) := by
  unfold isDirty
  split
  · exact Sm.refl _
  · exact Sm.refl _
  · dsimp only
    split
    · exact Sm.refl _
    · by_cases h : v = e
      · subst h; rw [up_self]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [up_other _ h]; exact Sm.refl _

theorem Ds.dirty (hg : g.Acyclic) {T s : St V X} {b c u : Nat} (h : Ds T b c u s) (e : Nat) : Ds T b c u (isDirty g e s).2 :=
  h.still (isDirty_same (g := g) e s).2.1 (isDirty_same (g := g) e s).1 (isDirty_soft hg e s).acts (isDirty_sm e s)

theorem Ds.eager (hg : g.Acyclic) {T : St V X} {b c u : Nat} (s : St V X) (x : Nat) (w : WF s) (hx : x < s.next) (hk : (s.effs x).kind = .block)
    (h : Ds T b c u s) : Ds T b c u (eagerRun g s x) := by
  by_cases hd : ((s.effs x).dead || skipped s x) = true
  · unfold eagerRun; rw [ite_eq_left hd]; exact h
  · have hd' : (s.effs x).dead = false ∧ skipped s x = false := by simpa using hd
    refine h.step w (eagerRun_go hg w hx) ?_
    by_cases hb : b = x
    · subst hb
      left
      obtain ⟨l0, l1, a, _⟩ := rerun_log hg w ⟨hx, hd'.1⟩
      unfold eagerRun; rw [ite_eq_right hd]
      exact ⟨_, a, List.mem_append_right _ List.mem_cons_self⟩
    · right
      refine fun _ hc hs ha => ⟨hb, fun h => ?_, fun h => ?_⟩
      · subst h; rw [hk] at hc; exact nomatch hc
      · subst h
        rw [(skipped_iff w hx).mpr ⟨c, ha, hs⟩] at hd'
        exact absurd hd'.2 (by decide)

/-- What holds after a turn in RunEagerBlocks and is kept by the later ones holds at the end. -/
theorem cturns_from (hg : g.Acyclic) {P : St V X → Prop} (h1 : ∀ s c, WF s → c < s.next → (s.effs c).kind = .block → P s → P (eagerRun g s c))
    {b : Nat} {sb : St V X} (h : P (eagerRun g sb b)) : ∀ (l : List Nat) (s : St V X), WF s → (∀ c ∈ l, c < s.next ∧ (s.effs c).kind = .block) →
    (b, sb) ∈ cturns g l s → P (l.foldl (eagerRun g) s)
  | [], _, _, _, hm => nomatch hm
  | c :: l, s, w, hl, hm => by
    have hc := hl c List.mem_cons_self
    have g1 := eagerRun_go hg w hc.1
    have hl' : ∀ d ∈ l, d < (eagerRun g s c).next ∧ ((eagerRun g s c).effs d).kind = .block := fun d hd => by
      have := hl d (List.mem_cons_of_mem _ hd)
      exact ⟨Nat.lt_of_lt_of_le this.1 g1.1.next, (g1.1.stat d this.1).kind.trans this.2⟩
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      exact (cturns_ind hg h1 l _ g1.2 hl' h).1
    · exact cturns_from hg h1 h l _ g1.2 hl' hm

theorem eturn_from (hg : g.Acyclic) {P : St V X → Prop} (h1 : ∀ s c, WF s → c < s.next → (s.effs c).kind = .block → P s → P (eagerRun g s c))
    {b : Nat} {sb : St V X} (h : P (eagerRun g sb b)) {s : St V X} (w : WF s) (hb : Ebk s) (hm : (b, sb) ∈ eturn g s) : P (estep g s) := by
  unfold eturn at hm
  unfold estep
  cases hs : s.eag with
  | none => rw [hs] at hm; exact nomatch hm
  | some p =>
    obtain ⟨l, d⟩ := p
    cases l with
    | nil => rw [hs] at hm; exact nomatch hm
    | cons b0 t =>
      rw [hs] at hm
      dsimp only at hm ⊢
      have wn : ∀ x, WF { s with eag := x } := fun x => w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
      have hb0 := hb _ _ hs b0 (Or.inl List.mem_cons_self)
      split at hm
      · rename_i hd
        rw [ite_eq_left hd]
        rw [List.mem_singleton] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        have hsk : skipped ({ s with eag := some (t, b :: d) } : St V X) b = skipped s b := by refine skipped_congr ?_ ?_ <;> rfl
        have e : eagerRun g { s with eag := some (t, b :: d) } b = { s with eag := some (t, b :: d) } := by
          unfold eagerRun
          rw [ite_eq_left]
          show ((s.effs b).dead || skipped ({ s with eag := some (t, b :: d) } : St V X) b) = true
          rw [hsk]; exact hd
        rw [e] at h; exact h
      · rename_i hd
        rw [ite_eq_right hd]
        refine cturns_from hg h1 h _ _ (wn _) (fun c hc => ?_) hm
        show c < s.next ∧ (s.effs c).kind = .block
        rcases List.mem_append.mp hc with hc | hc
        · rw [List.mem_reverse, List.mem_filter] at hc
          have := hc.2
          rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
          exact hb _ _ hs c (this.imp (List.mem_cons_of_mem _) id)
        · rw [List.mem_singleton] at hc; subst hc; exact hb0

theorem eturns_from (hg : g.Acyclic) {P : St V X → Prop} (h1 : ∀ s c, WF s → c < s.next → (s.effs c).kind = .block → P s → P (eagerRun g s c))
    (h2 : ∀ (s : St V X) x, P s → P { s with eag := x }) (h3 : ∀ (s : St V X) x, P s → P { s with stuck := x })
    {b : Nat} {sb : St V X} (h : P (eagerRun g sb b)) : ∀ (n : Nat) (s : St V X), WF s → Ebk s → (b, sb) ∈ eturns g n s → P (eagerLoop g n s)
  | 0, _, _, _, hm => nomatch hm
  | n + 1, s, w, hb, hm => by
    unfold eturns at hm
    unfold eagerLoop
    cases hs : s.eag with
    | none => rw [hs] at hm; exact nomatch hm
    | some p =>
      obtain ⟨l, d⟩ := p
      cases l with
      | nil => rw [hs] at hm; exact nomatch hm
      | cons b0 t =>
        rw [hs] at hm
        dsimp only at hm ⊢
        have hn : s.eag ≠ none := by rw [hs]; exact fun h => nomatch h
        obtain ⟨g1, g2, _⟩ := estep_go hg (P := fun _ => False) w hb hn (fun _ h => h.elim)
        rcases List.mem_append.mp hm with hm | hm
        · exact (eturns_ind hg h1 h2 h3 n _ g1.2.ofnz g2 (eturn_from hg h1 h w hb hm)).1
        · exact eturns_from hg h1 h2 h3 h n _ g1.2.ofnz g2 hm

/-- The turn of a user effect. -/
theorem Ds.user (hg : g.Acyclic) (n : Nat) {T s : St V X} {b c u : Nat} (h : Ds T b c u s) (i : UI g s) {e : Nat} (he : e < s.next)
    (hk : (s.effs e).kind = .user) : Ds T b c u (userVisit g n s e) := by
  by_cases hr : URuns g e s
  · obtain ⟨h0, g1, w1, _⟩ := urun_spec hg i he hr.1
    have d1 : Ds T b c u { (isDirty g e s).2 with eag := some ([], []) } := (h.dirty hg e).still rfl rfl rfl (fun _ => Sm.refl _)
    have sm := isDirty_sm (g := g) e s
    have d2 : Ds T b c u (urun g e s) := by
      refine d1.step w1 g1 (Or.inr (fun kb kc sk an => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩))
      · have h : b = e := h
        subst h
        have kb : ((isDirty g b s).2.effs b).kind = .block := kb
        rw [(sm b).kind, hk] at kb; exact nomatch kb
      · have h : c = e := h
        subst h
        have kc : ((isDirty g c s).2.effs c).kind = .branch := kc
        rw [(sm c).kind, hk] at kc; exact nomatch kc
      · have h : u = e := h
        subst h
        have sk : isSkip (isDirty g u s).2 c = true := sk
        rw [isSkip_congr (isDirty_soft hg u s).acts (sm c).kind (sm c).parent (sm c).key] at sk
        have an : Anc s c u := by
          refine Anc.par (s := { (isDirty g u s).2 with eag := some ([], []) }) (fun v => ?_) an
          exact (sm v).parent.symm
        have := (skipped_iff i.wf he).mpr ⟨c, an, sk⟩
        rw [hr.2.1] at this; exact nomatch this
    obtain ⟨we, be⟩ := estart_ok hg i he hr.1
    have d3 : Ds T b c u (estart g e s) := by
      unfold estart
      generalize urun g e s = x at d2 ⊢
      exact d2.still rfl rfl rfl (fun _ => Sm.refl _)
    have d4 := (eturns_ind hg (P := Ds T b c u) (fun s x w hx hk h => Ds.eager hg s x w hx hk h) (fun _ _ h => h.still rfl rfl rfl (fun _ => Sm.refl _))
      (fun _ _ h => h.still rfl rfl rfl (fun _ => Sm.refl _)) n _ we be d3).1
    rw [userVisit_run hr]
    unfold estart at d4
    generalize eagerLoop g n _ = x at d4 ⊢
    exact d4.still rfl rfl rfl (fun _ => Sm.refl _)
  · unfold userVisit
    split
    · exact h
    · rename_i hd
      have hd' : (s.effs e).dead = false ∧ skipped s e = false := by simpa using hd
      dsimp only
      rw [ite_eq_right (fun h => hr ⟨hd'.1, hd'.2, h⟩)]
      exact h.dirty hg e

theorem Ds.users (hg : g.Acyclic) (n : Nat) {T : St V X} {b c u : Nat} : ∀ (l : List Nat) (s : St V X), UI g s →
    (∀ e ∈ l, e < s.next ∧ (s.effs e).kind = .user) → Ds T b c u s → Ds T b c u (l.foldl (userVisit g n) s)
  | [], _, _, _, h => h
  | a :: l, s, i, hl, h => by
    have ha := hl a List.mem_cons_self
    obtain ⟨h1, h2, _⟩ := userVisit_go hg n i ha.1
    rw [List.foldl_cons]
    refine Ds.users hg n l _ h1 (fun d hd => ?_) (h.user hg n i ha.1 ha.2)
    have := hl d (List.mem_cons_of_mem _ hd)
    exact ⟨Nat.lt_of_lt_of_le this.1 h2.1.next, (h2.1.stat d this.1).kind.trans this.2⟩

/-! ### The traversals of the next batch -/

/-- A visit that does not run the effect changes only statuses and what the batch has collected. -/
theorem tstep_norun (hg : g.Acyclic) {e : Nat} (w : List Nat) {s : St V X} (h : ¬ Runs g e s) :
    let t := (tstep g (e :: w, s)).2
    t.log = s.log ∧ t.next = s.next ∧ t.acts = s.acts ∧ ∀ v, Sm (s.effs v) (t.effs v) := by
  have same : ∀ {x : St V X}, x = s → x.log = s.log ∧ x.next = s.next ∧ x.acts = s.acts ∧ ∀ v, Sm (s.effs v) (x.effs v) := by
    rintro _ rfl; exact ⟨rfl, rfl, rfl, fun _ => Sm.refl _⟩
  have gen : (s.effs e).dead = false → (s.effs e).kind ≠ .branch → (s.effs e).kind ≠ .user →
      let d := isDirty g e s
      let st' := if d.1 then rerun g e d.2 else d.2
      st'.log = s.log ∧ st'.next = s.next ∧ st'.acts = s.acts ∧ ∀ v, Sm (s.effs v) (st'.effs v) := by
    intro h0 h1 h2
    dsimp only
    rw [ite_eq_right (fun hd => h ⟨h0, h1, h2, hd⟩)]
    exact ⟨(isDirty_same (g := g) e s).2.1, (isDirty_same (g := g) e s).1, (isDirty_soft hg e s).acts, isDirty_sm e s⟩
  dsimp only
  unfold tstep
  dsimp only
  split
  · exact same rfl
  · rename_i hd
    have hd : (s.effs e).dead = false := by simpa using hd
    split
    · split
      · exact same rfl
      · refine ⟨rfl, rfl, rfl, fun v => ?_⟩
        by_cases hv : v = e
        · subst hv; rw [up_self]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [up_other _ hv]; exact Sm.refl _
    · exact ⟨rfl, rfl, rfl, fun _ => Sm.refl _⟩
    · rename_i h1 h2
      exact gen hd h1 h2

/-- What a traversal keeps: `Ds`, and that the list has nothing below the deselected branch. -/
theorem Ds.trav (hg : g.Acyclic) {T : St V X} {b c u : Nat} : ∀ (n : Nat) (w : List Nat) (s : St V X), TI w s → Ds T b c u s →
    (isSkip s c = true → ∀ y ∈ w, ¬ (Anc s c y ∧ c ≠ y)) → Ds T b c u (trav g n (w, s)).2 := by
  intro n
  induction n with
  | zero => exact fun _ _ _ h _ => h
  | succ n ih =>
    intro w s i h hw
    cases w with
    | nil => exact h
    | cons e w =>
      have he := i.lt e List.mem_cons_self
      obtain ⟨ks, t, heq, vis⟩ := tstep_vis hg (w := w) i.wf he
      rw [trav_cons, heq]
      have par : ∀ v < s.next, (t.effs v).parent = (s.effs v).parent := fun v hv => (vis.go.1.stat v hv).parent
      have ht : t = (tstep g (e :: w, s)).2 := by rw [heq]
      by_cases hr : Runs g e s
      · have w1 := (isDirty_soft hg e s).go i.wf
        have hl := w1.live ⟨he, hr.1⟩
        have sm := isDirty_sm (g := g) e s
        have gg := rerun_go (g := g) hg e w1.2 hl
        have d1 := h.dirty hg e
        have back : isSkip (isDirty g e s).2 c = isSkip s c :=
          isSkip_congr (isDirty_soft hg e s).acts (sm c).kind (sm c).parent (sm c).key
        have d2 : Ds T b c u t := by
          rw [vis.run hr]
          refine d1.step w1.2 gg ?_
          by_cases hb : b = e
          · subst hb
            left
            obtain ⟨l0, l1, a, _⟩ := rerun_log hg w1.2 hl
            exact ⟨_, a, List.mem_append_right _ List.mem_cons_self⟩
          · right
            refine fun _ kc sk an => ⟨hb, fun h => ?_, fun h => ?_⟩
            · have h : c = e := h
              subst h; rw [(sm c).kind] at kc; exact hr.2.1 kc
            · have h : u = e := h
              subst h
              have an : Anc s c u := an.par (fun v => (sm v).parent.symm)
              have hne : c ≠ u := fun h => by subst h; rw [(sm c).kind] at kc; exact hr.2.1 kc
              exact hw (back ▸ sk) u List.mem_cons_self ⟨an, hne⟩
        have sk' : isSkip t c = true → b ≠ e → c < s.next → (s.effs c).parent = some b → isSkip s c = true := by
          intro hs hb hc hp
          rw [vis.run hr, gg.1.acts c (by rw [(isDirty_same (g := g) e s).1]; exact hc) (fun p hp' he => ?_), back] at hs
          · exact hs
          · rw [(sm c).parent, hp] at hp'
            exact hb ((Option.some.inj hp').trans he)
        -- the function of `b` has been called, or the list keeps the property
        by_cases hb : b = e
        · subst hb
          -- `Ds` holds for ever, since `b` has run
          obtain ⟨l, a, _⟩ := d1
          obtain ⟨l0, l1, a', _⟩ := rerun_log hg w1.2 hl
          obtain ⟨x, hx, _⟩ := (trav_go hg n _ _ (vis.ti i)).1.log
          refine ⟨l ++ (l0 ++ Ev.run b :: l1) ++ x, ?_, fun hn => absurd ?_ hn⟩
          · rw [hx, vis.run hr, a', a]; simp only [List.append_assoc]
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
        · obtain ⟨l, a, d⟩ := h
          by_cases hn : Ev.run b ∈ l
          · obtain ⟨x, hx, _⟩ := vis.go.1.log
            obtain ⟨y, hy, _⟩ := (trav_go hg n _ _ (vis.ti i)).1.log
            refine ⟨l ++ x ++ y, by rw [hy, hx, a]; simp only [List.append_assoc], fun hn' => absurd ?_ hn'⟩
            exact List.mem_append_left _ (List.mem_append_left _ hn)
          · have d := d hn
            have cl : c < s.next := Nat.lt_of_le_of_lt (d.anc.le i.wf d.ul) d.ul
            refine ih _ t (vis.ti i) d2 (fun hs y hy hh => ?_)
            have hs := sk' hs hb cl d.pc
            have hec : c ≠ e := fun h => hr.2.1 (h ▸ d.kc)
            rcases List.mem_append.mp hy with hy | hy
            · rcases vis.ks with ⟨hks, _⟩ | ⟨hks, _⟩
              · rw [hks] at hy
                obtain ⟨y1, y2, _⟩ := vis.go.2.kid e (Nat.lt_of_lt_of_le he vis.go.1.next) y hy
                have : Anc t c e := by
                  obtain ⟨h1, h2⟩ := hh
                  cases h1 with
                  | refl => exact absurd rfl h2
                  | step hp h1 => rw [y2] at hp; obtain rfl := Option.some.inj hp; exact h1
                exact hw hs e List.mem_cons_self ⟨(Anc.congr i.wf par he).mp this, hec⟩
              · rw [hks] at hy; exact nomatch hy
            · exact hw hs y (List.mem_cons_of_mem _ hy) ⟨(Anc.congr i.wf par (i.lt y (List.mem_cons_of_mem _ hy))).mp hh.1, hh.2⟩
      · obtain ⟨x1, x2, x3, x4⟩ := tstep_norun hg w hr
        rw [← ht] at x1 x2 x3 x4
        have hsk : isSkip t c = isSkip s c := isSkip_congr x3 (x4 c).kind (x4 c).parent (x4 c).key
        refine ih _ t (vis.ti i) (h.still x1 x2 x3 x4) (fun hs y hy hh => ?_)
        have hs := hsk ▸ hs
        rcases List.mem_append.mp hy with hy | hy
        · rcases vis.ks with ⟨hks, _, _, hes, _⟩ | ⟨hks, _⟩
          · rw [hks] at hy
            obtain ⟨y1, y2, _⟩ := vis.go.2.kid e (Nat.lt_of_lt_of_le he vis.go.1.next) y hy
            have : Anc t c e := by
              obtain ⟨h1, h2⟩ := hh
              cases h1 with
              | refl => exact absurd rfl h2
              | step hp h1 => rw [y2] at hp; obtain rfl := Option.some.inj hp; exact h1
            refine hw hs e List.mem_cons_self ⟨(Anc.congr i.wf par he).mp this, fun h => ?_⟩
            subst h; rw [hs] at hes; exact nomatch hes
          · rw [hks] at hy; exact nomatch hy
        · exact hw hs y (List.mem_cons_of_mem _ hy) ⟨(Anc.congr i.wf par (i.lt y (List.mem_cons_of_mem _ hy))).mp hh.1, hh.2⟩

theorem Ds.rounds (hg : g.Acyclic) (n : Nat) {T : St V X} {b c u : Nat} : ∀ (m : Nat) (s : St V X), RJ g s → Ds T b c u s → Ds T b c u (rounds g n m s)
  | 0, s, _, h => by unfold Pkg07Reactivity07.rounds; exact h.still rfl rfl rfl (fun _ => Sm.refl _)
  | m + 1, s, i, h => by
    unfold Pkg07Reactivity07.rounds
    split
    · exact h
    · refine Ds.rounds hg n m _ (round_rj hg n i) ?_
      obtain ⟨ti, _⟩ := rtrav_go hg n i
      have mk := resolve_mk i
      have d1 : Ds T b c u (resolve s) := by
        have sm : ∀ v, ((resolve s).effs v).shown = (s.effs v).shown := by
          intro v
          have : ∀ (a : Nat) (n : Nat) (x : St V X) , ((markUpN n x a).effs v).shown = (x.effs v).shown := by
            intro a n
            induction n generalizing a with
            | zero => exact fun _ => rfl
            | succ n ih =>
              intro x
              unfold markUpN
              split
              · rfl
              · split
                · split
                  · split
                    · refine (ih _ _).trans ?_
                      rename_i p _ _ _ _
                      by_cases hv : v = p
                      · subst hv; rw [up_self]
                      · rw [up_other _ hv]
                    · rfl
                  · exact ih _ _
                · rfl
          have fold : ∀ (l : List Nat) (x : St V X), ((l.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e) x).effs v).shown =
              (x.effs v).shown := by
            intro l
            induction l with
            | nil => exact fun _ => rfl
            | cons a l ih =>
              intro x
              rw [List.foldl_cons, ih]
              split
              · rfl
              · exact this _ _ _
          exact fold _ _
        refine h.still ?_ mk.next ?_ (fun v => ⟨(mk.same v).kind, (mk.same v).parent, (mk.same v).key, sm v, (mk.same v).dead⟩)
        · rw [resolve_eq i]
        · rw [resolve_eq i]
      have d2 := Ds.trav hg n [0] (resolve s) ti d1 (fun _ y hy hh => by
        rw [List.mem_singleton] at hy; subst hy
        exact hh.2 (Nat.le_zero.mp (hh.1.le ti.wf (ti.lt _ List.mem_cons_self))))
      have re := round_effs (g := g) n s
      exact d2.still re.2.2.2.2.1 re.2.2.1 re.2.1 (fun v => by rw [re.1]; exact Sm.refl _)

/-! ### The requirement -/

/-- **User effects inside a branch that an eager re-run deselects do not run again in the flush, and the branch keeps its DOM
  until the batch that holds the write commits, and is then destroyed** ([[ref:reactivity.effect.eager-block]]). `b` re-runs in the
  turn of the user effect `e` (state `T` after the re-run), and deselects its branch `c` (`eager_select`); `u` is any effect in
  that branch. If `b` does not run again before the next batch commits (then its last run decides), then:
  * the function of `u` is not called from the re-run to the end of that commit;
  * before the commit, the branch is where it was, and it is destroyed only if its block is;
  * the commit destroys `u` (and `c`: `u` may be `c`), before the user effects of that batch; a destroyed effect does not run
    (`dead_not_run`) and stays destroyed (`Fr.dead`). -/
theorem deselected_stays (hg : g.Acyclic) (n : Nat) {s : St V X} (i : PI g s) (hs : (process g n s).stuck = false)
    {e : Nat} {se : St V X} (h : (e, se) ∈ uturns g n (collected g n s) (commitB g (afterTrav g n s))) (hr : URuns g e se)
    {b : Nat} {sb : St V X} (hb : (b, sb) ∈ eturns g n (estart g e se)) {c u : Nat} (hbk : ((eagerRun g sb b).effs b).kind = .block)
    (hbl : b < (eagerRun g sb b).next) (hck : ((eagerRun g sb b).effs c).kind = .branch) (hcp : ((eagerRun g sb b).effs c).parent = some b)
    (hsk : isSkip (eagerRun g sb b) c = true) (hu : u < (eagerRun g sb b).next) (ha : Anc (eagerRun g sb b) c u)
    (hnb : NR b (eagerRun g sb b) (afterTrav g n (process g n s))) :
    NR u (eagerRun g sb b) (commitB g (afterTrav g n (process g n s))) ∧
    ((afterTrav g n (process g n s)).effs c).shown = ((eagerRun g sb b).effs c).shown ∧
    (((afterTrav g n (process g n s)).effs c).dead = true → ((eagerRun g sb b).effs c).dead = true ∨ ((afterTrav g n (process g n s)).effs b).dead = true) ∧
    ((commitB g (afterTrav g n (process g n s))).effs u).dead = true := by
  obtain ⟨rj, ui, lt, _, pi, _⟩ := process_spec hg n i
  obtain ⟨uie, hel, l1, l2, e1, e2, gu, e3⟩ := uturn_at hg n ui lt h
  generalize hT : eagerRun g sb b = T at *
  have d0 : Ds T b c u T := ⟨[], (List.append_nil _).symm, fun _ => ⟨hbl, hu, hbk, hck, hcp, hsk, ha, rfl, Or.inl, fun h => nomatch h⟩⟩
  -- the rest of the turn of `e`
  obtain ⟨we, be⟩ := estart_ok hg uie hel hr.1
  have d1 : Ds T b c u (userVisit g n se e) := by
    have := eturns_from hg (P := Ds T b c u) (fun s x w hx hk h => Ds.eager hg s x w hx hk h) (fun _ _ h => h.still rfl rfl rfl (fun _ => Sm.refl _))
      (fun _ _ h => h.still rfl rfl rfl (fun _ => Sm.refl _)) (by rw [hT]; exact d0) n _ we be hb
    rw [userVisit_run hr]
    unfold estart at this
    generalize eagerLoop g n _ = x at this ⊢
    exact this.still rfl rfl rfl (fun _ => Sm.refl _)
  -- the other user effects
  obtain ⟨ui1, g1, _⟩ := userVisit_go hg n uie hel
  have d2 : Ds T b c u (afterUsers g n s) := by
    show Ds T b c u ((collected g n s).foldl (userVisit g n) (commitB g (afterTrav g n s)))
    rw [e3]
    refine Ds.users hg n l2 _ ui1 (fun d hd => ?_) d1
    have hmem : d ∈ collected g n s := by rw [e1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hd)
    have hd0 := lt d hmem
    have hd1 := Nat.lt_of_lt_of_le hd0 gu.1.next
    refine ⟨Nat.lt_of_lt_of_le hd1 g1.1.next, ?_⟩
    have w : WF (closeB (afterTrav g n s)) := rj.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
    have g3 : Go g _ (closeB (afterTrav g n s)) (commitB g (afterTrav g n s)) := (acts_foldl (g := g) _ _ w rj.acl).1
    have hd2 : d < (afterTrav g n s).next := (rj.lst d (Or.inr (Or.inr (Or.inr hmem)))).1
    have ku : ((afterTrav g n s).effs d).kind = .user := by
      obtain ⟨_, _, _, _, _, cu⟩ := batch_log hg n i hs
      exact cu d hmem
    exact (g1.1.stat d hd1).kind.trans ((gu.1.stat d hd0).kind.trans ((g3.1.stat d hd2).kind.trans ku))
  have d3 : Ds T b c u (openB (process g n s)) := by
    refine d2.still rfl rfl rfl (fun v => ?_)
    have h1 : (process g n s).effs = (afterUsers g n s).effs := rfl
    rw [← h1]
    generalize process g n s = x
    unfold openB
    dsimp only
    split
    · exact Sm.refl _
    · split
      · exact Sm.refl _
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have d4 : Ds T b c u (afterTrav g n (process g n s)) := Ds.rounds hg n n _ (openB_rj pi).1 d3
  obtain ⟨l, a, d⟩ := d4
  have d := d (by
    obtain ⟨l', x, y⟩ := hnb
    have := List.append_cancel_left (a.symm.trans x)
    rw [this]; exact y)
  have rj2 := (process_spec hg n pi).1
  refine ⟨?_, d.shn, d.dd, commit_dead hg n pi d.ul (Or.inr ((skipped_iff rj2.wf d.ul).mpr ⟨c, d.anc, d.sk⟩))⟩
  obtain ⟨l', x, y⟩ := commitB_log (g := g) (afterTrav g n (process g n s))
  exact NR.trans ⟨l, a, d.nru⟩ ⟨l', x, y u⟩

end SvelteReactivity.Pkg07Reactivity07
