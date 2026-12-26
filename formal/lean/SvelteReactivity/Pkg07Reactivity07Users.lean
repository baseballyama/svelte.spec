/-
  Annex D.1, package 07-reactivity-07: the commit of a batch and RunUserEffects with RunEagerBlocks: what they can
  change (`commitB_go`, `userVisit_go`), and that each block effect in EagerBlocks has its turn (`eager_all`).

  Clause references: sec-processbatch, sec-runusereffects, sec-runeagerblocks.
-/
import SvelteReactivity.Pkg07Reactivity07Rounds

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V] {g : XGraph V X Unit}

/-! ### Commit actions -/

theorem ov_go {E : Nat → Prop} {s : St V X} (w : WF s) (o : Nat → Option V) : Go g E s { s with ov := o } :=
  ⟨{ (Soft.refl (g := g) E s).fr with }, w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)⟩

theorem applySel_status (e : Nat) (ks : List Nat) (s : St V X) (v : Nat) :
    ((applySel g e ks s).effs v).status = (s.effs v).status := by
  unfold applySel destroyAll
  dsimp only
  split <;> split <;> (try split) <;> rfl

/-- UpdateBranchSlot destroys a branch of the block that is not selected. -/
theorem applySel_dead {e : Nat} {ks : List Nat} {s : St V X} {c : Nat} (hc : c ∈ (s.effs e).kids) (hk : (s.effs c).key ∉ ks) :
    ((applySel g e ks s).effs c).dead = true := by
  unfold applySel destroyAll
  dsimp only
  rw [ite_eq_left]
  rw [List.contains_iff_mem, List.mem_flatMap]
  exact ⟨c, List.mem_filter.mpr ⟨hc, by simpa using hk⟩, desc_self _ _⟩

theorem applyAct_status (s : St V X) (a : Act V) (v : Nat) : ((applyAct g s a).effs v).status = (s.effs v).status := by
  unfold applyAct
  split
  · rfl
  · exact applySel_status (g := g) _ _ _ v

theorem applyAct_go {s : St V X} (w : WF s) {a : Act V} (ha : a.block < s.next) :
    Go g (· = a.block) s (applyAct g s a) := by
  unfold applyAct
  split
  · exact Go.refl w
  · rename_i h
    have hl : Live s a.block := ⟨ha, by simpa using h⟩
    have h1 := ov_go (g := g) (E := (· = a.block)) w a.ov
    have h2 := applySel_go (g := g) a.block a.sel h1.2 (h1.live hl)
    exact h1.seq w (h2.seq h1.2 (ov_go h2.2 _) (h1.live hl)) hl

theorem applyAct_dead {s : St V X} (w : WF s) {a : Act V} {k : Nat} (hk : k < s.next)
    (hp : (s.effs k).parent = some a.block) (hs : (s.effs k).key ∉ a.sel) : ((applyAct g s a).effs k).dead = true := by
  have hb := (w.par k hk _ hp).1
  cases hd : (s.effs k).dead with
  | true => exact (applyAct_go w (by omega)).1.dead k hk hd
  | false =>
    obtain ⟨x, y⟩ := (w.par k hk _ hp).2.2 hd
    unfold applyAct
    rw [ite_eq_right (by rw [x]; decide)]
    exact applySel_dead (g := g) (s := { s with ov := a.ov }) y hs

/-- The commit actions: only the branches that are not selected are destroyed. -/
theorem acts_foldl : ∀ (l : List (Act V)) (s : St V X), WF s → (∀ a ∈ l, a.block < s.next) →
    Go g (fun v => ∃ a ∈ l, v = a.block) s (l.foldl (applyAct g) s) ∧
    (∀ v, ((l.foldl (applyAct g) s).effs v).status = (s.effs v).status) ∧
    ∀ a ∈ l, ∀ k < s.next, (s.effs k).parent = some a.block → (s.effs k).key ∉ a.sel →
      ((l.foldl (applyAct g) s).effs k).dead = true
  | [], _, w, _ => ⟨Go.refl w, fun _ => rfl, fun _ h => nomatch h⟩
  | a :: l, s, w, hl => by
    rw [List.foldl_cons]
    have ha := hl a List.mem_cons_self
    have h1 := applyAct_go (g := g) w ha
    obtain ⟨h2, h3, h4⟩ := acts_foldl l (applyAct g s a) h1.2
      (fun b hb => Nat.lt_of_lt_of_le (hl b (List.mem_cons_of_mem _ hb)) h1.1.next)
    refine ⟨?_, fun v => (h3 v).trans (applyAct_status s a v), fun b hb k hk hp hs => ?_⟩
    · refine (h1.weaken (fun v hv => ⟨a, List.mem_cons_self, hv⟩)).trans w
        (h2.weaken (fun v ⟨b, hb, hv⟩ => ⟨b, List.mem_cons_of_mem _ hb, hv⟩)) (fun _ _ h => h) (fun v hv ⟨b, hb, h⟩ => ?_)
      have := hl b hb; omega
    · have hk' := Nat.lt_of_lt_of_le hk h1.1.next
      rcases List.mem_cons.mp hb with hb | hb
      · subst hb; exact h2.1.dead k hk' (applyAct_dead w hk hp hs)
      · exact h4 b hb k hk' ((h1.1.stat k hk).parent.trans hp) (by rw [(h1.1.stat k hk).key]; exact hs)

/-- What holds while the user effects of a batch run. -/
structure UI (g : XGraph V X Unit) (s : St V X) : Prop where
  wf : WF s
  pos : 0 < s.next
  ds : Inv g s.ds
  cl : s.stuck = false → ∀ b, Live s b → (s.effs b).kind = .branch → (s.effs b).status = .clean
  lst : Lst s
  ust : Ust s
  opn : Opn s
  acl : ∀ a ∈ s.acts, a.block < s.next
  coll : s.coll = none
  upds : s.upds = none
  comm : s.comm = true
  dfr : s.dfr = none
  eag : s.eag = none

theorem closeB_keys (s : St V X) (v : Nat) : v ∈ keys (closeB s).unproc ↔
    v ∈ s.upds.getD [] ∧ (s.effs v).status ≠ .clean := by
  unfold closeB
  dsimp only
  rw [keys_addAll, List.mem_filter]
  simp [keys]

/-- The state after the commit of a batch, given the state after its rounds. -/
theorem commitB_spec {s : St V X} (i : RJ g s) (hj : s.stuck = false → Jh s) :
    UI g (commitB g s) ∧ Go g (fun v => ∃ a ∈ s.acts, v = a.block) (closeB s) (commitB g s) ∧
    (∀ v, ((commitB g s).effs v).status = (s.effs v).status) ∧
    ∀ v < s.next, Hid s v → ((commitB g s).effs v).dead = true := by
  have ha := i.acl
  have w : WF (closeB s) := i.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
  obtain ⟨h1, h2, h3⟩ := acts_foldl (g := g) s.acts (closeB s) w ha
  have hid : ∀ v < s.next, Hid s v → ((commitB g s).effs v).dead = true := by
    intro v hv ⟨k, hk, hc⟩
    obtain ⟨_, a, haa, hp, hs⟩ := isSkip_iff.mp hk
    have hks := Nat.lt_of_le_of_lt (hc.1.le i.wf hv) hv
    have hkd := h3 a haa k hks hp hs
    cases hd : ((commitB g s).effs v).dead with
    | true => rfl
    | false =>
      have hanc : Anc (commitB g s) k v := (Anc.congr i.wf (fun v hv => (h1.1.stat v hv).parent) hv).mpr hc.1
      have := (hanc.live h1.2 ⟨Nat.lt_of_lt_of_le hv h1.1.next, hd⟩).2
      exact absurd (hkd.symm.trans this) (by decide)
  have hop : Opn (closeB s) := by
    intro h
    rcases h with h | h
    · show (!(List.filter _ _).isEmpty) = true
      generalize hl : List.filter _ _ = l
      cases l with
      | nil => exfalso; exact h (by unfold closeB; dsimp only; rw [hl]; rfl)
      | cons a l => rfl
    · exact absurd rfl h
  have hls : Lst (closeB s) := by
    intro v hv
    rcases hv with hv | hv | hv | hv
    · exact nomatch hv
    · exact i.lst v (Or.inr (Or.inr (Or.inl ((closeB_keys s v).mp hv).1)))
    · exact nomatch hv
    · exact nomatch hv
  have hus : Ust (closeB s) := addAll_ne (f := fun _ => .maybeDirty) (fun _ h => nomatch h) _ (fun _ h => nomatch h)
  have hsc : (commitB g s).acts = [] := by
    have : ∀ (l : List (Act V)) (t : St V X), t.acts = [] → (l.foldl (applyAct g) t).acts = [] := by
      intro l
      induction l with
      | nil => exact fun t h => h
      | cons a l ih =>
        intro t h
        rw [List.foldl_cons]
        refine ih _ ?_
        unfold applyAct; split <;> exact h
    exact this s.acts (closeB s) rfl
  refine ⟨⟨h1.2, Nat.lt_of_lt_of_le i.pos h1.1.next, (h1.1.ds i.ds).1, fun hst b hb hk => ?_, h1.1.lst hls, h1.1.ust hus, h1.1.bop.2 hop, ?_, ?_, ?_,
    h1.1.comm, h1.1.dfr.trans i.dfr, h1.1.eag.1 i.eag⟩, h1, h2, hid⟩
  · refine Classical.byContradiction (fun hc => ?_)
    by_cases hbs : b < s.next
    · have hk' : (s.effs b).kind = .branch := (h1.1.stat b hbs).kind.symm.trans hk
      have := hid b hbs (hj (h1.1.stuck.symm.trans hst) b (live_mono h1.1 hbs hb) hk' (fun h => hc ((h2 b).trans h)))
      exact absurd (this.symm.trans hb.2) (by decide)
    · exact hc ((h1.1.new b (Nat.le_of_not_lt hbs) hb.1).1 hk)
  · intro a h; rw [hsc] at h; exact nomatch h
  · obtain ⟨l, h⟩ := h1.1.coll; exact h
  · obtain ⟨l, h⟩ := h1.1.upds; exact h

/-! ### Runs of the user effects -/

/-- The state without the record of the eager re-runs in progress. -/
def nz (s : St V X) : St V X := { s with eag := none, dfr := none, early := fun _ => none, stuck := false }

theorem nz_eag (s : St V X) (x : Option (List Nat × List Nat)) : nz { s with eag := x } = nz s := rfl

theorem WF.nzE {s : St V X} (w : WF s) : WF (nz s) := w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)

theorem WF.ofnz {s : St V X} (w : WF (Pkg07Reactivity07.nz s)) : WF s :=
  w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)

theorem Got.nzE {s : St V X} {v : Nat} (h : Got s v) : Got (nz s) v := by
  unfold Got at h
  cases hu : s.upds with
  | some u => rw [hu] at h; unfold Got; show (match s.upds with | some u => _ | none => _); rw [hu]; exact h
  | none =>
    rw [hu] at h
    dsimp only at h
    by_cases hc : s.comm = true
    · rw [ite_eq_left hc] at h; exact Got.commit hu hc h.1 (fun _ _ _ h => nomatch h)
    · rw [ite_eq_right hc] at h; exact Got.idle hu hc h.1 h.2

theorem Go.nzE {E : Nat → Prop} {s t : St V X} (h : Go g E s t) : Go g E (nz s) (nz t) :=
  ⟨{ h.1 with
      dfr := rfl
      early := rfl
      eag := EGrow.of rfl
      stuck := rfl
      chg := fun hi v hv he => ⟨(h.1.chg hi v hv he).1.imp id Got.nzE, fun a p b i c d => ((h.1.chg hi v hv he).2 a p b i c d).imp id Got.nzE⟩ },
    h.2.nzE⟩

/-- The effects that run when user effect `e` has its turn: `e` and block effects (those of `t` that are blocks). -/
def Eu (P : Nat → Prop) (t : St V X) : Nat → Prop := fun v => P v ∨ (v < t.next ∧ (t.effs v).kind = .block)

/-- EagerBlocks holds block effects that exist. -/
def Ebk (s : St V X) : Prop := ∀ a d, s.eag = some (a, d) → ∀ b, b ∈ a ∨ b ∈ d → b < s.next ∧ (s.effs b).kind = .block

/-- Steps of RunUserEffects compose. -/
theorem Go.useq {P : Nat → Prop} {a b c : St V X} (wa : WF a) (h1 : Go g (Eu P b) (nz a) (nz b)) (h2 : Go g (Eu P c) (nz b) (nz c))
    (hP : ∀ v, P v → v < a.next) : Go g (Eu P c) (nz a) (nz c) := by
  refine (h1.weaken (fun v hv => ?_)).trans wa.nzE h2 (fun _ _ h => h) (fun v hv h => ⟨Or.inl h, fun hb hk => ?_⟩)
  · exact hv.imp id (fun h => ⟨Nat.lt_of_lt_of_le h.1 h2.1.next, (h2.1.stat v h.1).kind.trans h.2⟩)
  · rcases h with h | h
    · exact absurd (hP v h) (Nat.not_lt.mpr hv)
    · have := (h2.1.stat v hb).kind.symm.trans h.2
      exact absurd (this.symm.trans hk) (by decide)

theorem Ebk.grow {E : Nat → Prop} {s t : St V X} (h : Ebk s) (fr : Fr g E s t) (hn : s.eag ≠ none) : Ebk t := by
  intro a d he b hb
  cases hs : s.eag with
  | none => exact absurd hs hn
  | some p =>
    obtain ⟨l, h1, h2⟩ := fr.eag.2 p.1 p.2 hs
    rw [he] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    have old : b ∈ p.1 ∨ b ∈ p.2 → b < t.next ∧ (t.effs b).kind = .block := fun hb => by
      have := h p.1 p.2 hs b hb
      exact ⟨Nat.lt_of_lt_of_le this.1 fr.next, (fr.stat b this.1).kind.trans this.2⟩
    rcases hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact old (Or.inl hb)
      · exact h2 b hb
    · exact old (Or.inr hb)

theorem eagerRun_go (hg : g.Acyclic) {s : St V X} (w : WF s) {c : Nat} (hc : c < s.next) :
    Go g (· = c) s (eagerRun g s c) := by
  unfold eagerRun
  split
  · exact Go.refl w
  · rename_i h
    refine rerun_go hg c w ⟨hc, ?_⟩
    cases hd : (s.effs c).dead with
    | false => rfl
    | true => rw [hd] at h; exact absurd rfl h

/-- The turns of the block effects `l` (step 1.c of sec-runeagerblocks). -/
def cturns (g : XGraph V X Unit) : List Nat → St V X → List (Nat × St V X)
  | [], _ => []
  | c :: l, s => (c, s) :: cturns g l (eagerRun g s c)

/-- The turns of the block effects in one step of the loop of RunEagerBlocks: the block, and the state in which it is
  re-run unless it is destroyed or skipped. -/
def eturn (g : XGraph V X Unit) (s : St V X) : List (Nat × St V X) :=
  match s.eag with
  | some (b :: t, d) =>
    let s0 := { s with eag := some (t, b :: d) }
    if (s.effs b).dead || skipped s b then [(b, s0)] else
    let ch := (ancs s b).filter (fun a => t.contains a || d.contains a)
    cturns g (ch.reverse ++ [b]) { s with eag := some (t.filter (fun a => !ch.contains a), b :: d.filter (fun a => !ch.contains a)) }
  | _ => []

/-- The turns of the block effects in RunEagerBlocks. -/
def eturns (g : XGraph V X Unit) : Nat → St V X → List (Nat × St V X)
  | 0, _ => []
  | n + 1, s => match s.eag with
    | some (_ :: _, _) => eturn g s ++ eturns g n (estep g s)
    | _ => []

theorem mem_cturns {b : Nat} : ∀ {l : List Nat} {s : St V X}, b ∈ l → ∃ sb, (b, sb) ∈ cturns g l s
  | c :: l, s, h => by
    rcases List.mem_cons.mp h with h | h
    · subst h; exact ⟨s, List.mem_cons_self⟩
    · obtain ⟨sb, h⟩ := mem_cturns h (s := eagerRun g s c)
      exact ⟨sb, List.mem_cons_of_mem _ h⟩

theorem chain_go (hg : g.Acyclic) {P : Nat → Prop} : ∀ (l : List Nat) (s : St V X), WF s → Ebk s → s.eag ≠ none → (∀ v, P v → v < s.next) →
    (∀ c ∈ l, c < s.next ∧ (s.effs c).kind = .block) →
    Go g (Eu P (l.foldl (eagerRun g) s)) s (l.foldl (eagerRun g) s) ∧ Ebk (l.foldl (eagerRun g) s) ∧
      (l.foldl (eagerRun g) s).eag ≠ none
  | [], s, w, h, hn, _, _ => ⟨Go.refl w, h, hn⟩
  | c :: l, s, w, h, hn, hP, hl => by
    rw [List.foldl_cons]
    have hc := hl c List.mem_cons_self
    have h1 := eagerRun_go hg w hc.1
    have hn1 : (eagerRun g s c).eag ≠ none := by
      cases hs : s.eag with
      | none => exact absurd hs hn
      | some p => obtain ⟨l, h, _⟩ := h1.1.eag.2 p.1 p.2 hs; rw [h]; exact fun h => nomatch h
    obtain ⟨h2, h3, h4⟩ := chain_go hg l (eagerRun g s c) h1.2 (h.grow h1.1 hn) hn1
      (fun v hv => Nat.lt_of_lt_of_le (hP v hv) h1.1.next) (fun d hd => by
        have := hl d (List.mem_cons_of_mem _ hd)
        exact ⟨Nat.lt_of_lt_of_le this.1 h1.1.next, (h1.1.stat d this.1).kind.trans this.2⟩)
    refine ⟨(h1.weaken (fun v hv => ?_)).trans w h2 (fun _ _ h => h) (fun v hv h => ⟨Or.inl h, fun hb hk => ?_⟩), h3, h4⟩
    · subst hv
      have hc1 := Nat.lt_of_lt_of_le hc.1 h1.1.next
      exact Or.inr ⟨Nat.lt_of_lt_of_le hc1 h2.1.next, (h2.1.stat v hc1).kind.trans ((h1.1.stat v hc.1).kind.trans hc.2)⟩
    · rcases h with h | h
      · exact absurd (hP v h) (Nat.not_lt.mpr hv)
      · have := (h2.1.stat v hb).kind.symm.trans h.2
        exact absurd (this.symm.trans hk) (by decide)

/-- One step of RunEagerBlocks. -/
theorem estep_go (hg : g.Acyclic) {P : Nat → Prop} {s : St V X} (w : WF s) (h : Ebk s) (hn : s.eag ≠ none) (hP : ∀ v, P v → v < s.next) :
    Go g (Eu P (estep g s)) (nz s) (nz (estep g s)) ∧ Ebk (estep g s) ∧ (estep g s).eag ≠ none ∧
      (estep g s).stuck = s.stuck ∧ (estep g s).dfr = s.dfr ∧ (estep g s).early = s.early ∧
    ∀ b0 a d, s.eag = some (b0 :: a, d) → ∀ b ∈ b0 :: a, (∃ sb, (b, sb) ∈ eturn g s) ∨
      ∃ a' d', (estep g s).eag = some (a', d') ∧ b ∈ a' := by
  cases hs : s.eag with
  | none => exact absurd hs hn
  | some p =>
    obtain ⟨l, d⟩ := p
    cases l with
    | nil =>
      have e : estep g s = s := by unfold estep; rw [hs]
      rw [e]
      exact ⟨(Go.refl w).nzE, h, hn, rfl, rfl, rfl, fun b0 a d he => nomatch (Prod.mk.inj (Option.some.inj he)).1⟩
    | cons b0 a =>
      have hb0 := h _ _ hs b0 (Or.inl List.mem_cons_self)
      by_cases hd : ((s.effs b0).dead || skipped s b0) = true
      · have e : estep g s = { s with eag := some (a, b0 :: d) } := by
          unfold estep; rw [hs]; dsimp only; rw [ite_eq_left hd]
        have et : eturn g s = [(b0, { s with eag := some (a, b0 :: d) })] := by
          unfold eturn; rw [hs]; dsimp only; rw [ite_eq_left hd]
        rw [e, et]
        refine ⟨(Go.refl w).nzE, ?_, (fun h => nomatch h), rfl, rfl, rfl, ?_⟩
        · intro a' d' he b hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
          refine h _ _ hs b ?_
          rcases hb with hb | hb
          · exact Or.inl (List.mem_cons_of_mem _ hb)
          · rcases List.mem_cons.mp hb with hb | hb
            · subst hb; exact Or.inl List.mem_cons_self
            · exact Or.inr hb
        · intro b1 a1 d1 he b hb
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj he)
          obtain ⟨rfl, rfl⟩ := List.cons.inj h1
          rcases List.mem_cons.mp hb with hb | hb
          · subst hb; exact Or.inl ⟨_, List.mem_singleton_self _⟩
          · exact Or.inr ⟨_, _, rfl, hb⟩
      · generalize hch : (ancs s b0).filter (fun x => a.contains x || d.contains x) = ch
        generalize hs1 : ({ s with eag := some (a.filter (fun x => !ch.contains x), b0 :: d.filter (fun x => !ch.contains x)) } : St V X) = s1
        have e : estep g s = (ch.reverse ++ [b0]).foldl (eagerRun g) s1 := by
          unfold estep; rw [hs]; dsimp only; rw [ite_eq_right hd, hch, hs1]
        have et : eturn g s = cturns g (ch.reverse ++ [b0]) s1 := by
          unfold eturn; rw [hs]; dsimp only; rw [ite_eq_right hd, hch, hs1]
        rw [e, et]
        have hchb : ∀ c ∈ ch.reverse ++ [b0], c < s.next ∧ (s.effs c).kind = .block := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · rw [List.mem_reverse, ← hch, List.mem_filter] at hc
            have := hc.2
            rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at this
            exact h _ _ hs c (this.imp (List.mem_cons_of_mem _) id)
          · rw [List.mem_singleton] at hc; subst hc; exact hb0
        have w1 : WF s1 := by rw [← hs1]; exact w.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
        have h1 : Ebk s1 := by
          rw [← hs1]
          intro a' d' he b hb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
          refine h _ _ hs b ?_
          rcases hb with hb | hb
          · exact Or.inl (List.mem_cons_of_mem _ (List.mem_filter.mp hb).1)
          · rcases List.mem_cons.mp hb with hb | hb
            · subst hb; exact Or.inl List.mem_cons_self
            · exact Or.inr (List.mem_filter.mp hb).1
        obtain ⟨g1, g2, g3⟩ := chain_go hg (P := P) (ch.reverse ++ [b0]) s1 w1 h1 (by rw [← hs1]; exact fun h => nomatch h)
          (by rw [← hs1]; exact hP) (by rw [← hs1]; exact hchb)
        have en : nz s1 = nz s := by rw [← hs1]; rfl
        refine ⟨en ▸ g1.nzE, g2, g3, ?_, ?_, ?_, ?_⟩
        · rw [g1.1.stuck, ← hs1]
        · rw [g1.1.dfr, ← hs1]
        · rw [g1.1.early, ← hs1]
        · intro b1 a1 d1 he b hb
          obtain ⟨h1', rfl⟩ := Prod.mk.inj (Option.some.inj he)
          obtain ⟨rfl, rfl⟩ := List.cons.inj h1'
          by_cases hbc : b ∈ ch.reverse ++ [b0]
          · exact Or.inl (mem_cturns hbc)
          · have hba : b ∈ a := by
              rcases List.mem_cons.mp hb with hb | hb
              · subst hb; exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) hbc
              · exact hb
            have hnc : b ∉ ch := fun h => hbc (List.mem_append_left _ (List.mem_reverse.mpr h))
            obtain ⟨l, hl, _⟩ := g1.1.eag.2 (a.filter (fun x => !ch.contains x)) (b0 :: d.filter (fun x => !ch.contains x)) (by rw [← hs1])
            exact Or.inr ⟨_, _, hl, List.mem_append_left _ (List.mem_filter.mpr ⟨hba, by simpa using hnc⟩)⟩

/-- **RunEagerBlocks gives every block effect in EagerBlocks its turn**, those that its own runs add included. -/
theorem eagerLoop_go (hg : g.Acyclic) {P : Nat → Prop} : ∀ (n : Nat) (s : St V X), WF s → Ebk s → s.eag ≠ none → (∀ v, P v → v < s.next) →
    Go g (Eu P (eagerLoop g n s)) (nz s) (nz (eagerLoop g n s)) ∧ (eagerLoop g n s).early = s.early ∧
    ((eagerLoop g n s).stuck = false → s.stuck = false ∧
      ∀ a d, s.eag = some (a, d) → ∀ b ∈ a, ∃ sb, (b, sb) ∈ eturns g n s)
  | 0, s, w, h, hn, _ => by
    refine ⟨(Go.refl w).nzE, rfl, fun hs => ?_⟩
    have hs := Bool.or_eq_false_iff.mp hs
    refine ⟨hs.1, fun a d he b hb => ?_⟩
    have := hs.2
    rw [he] at this
    cases a with
    | nil => exact nomatch hb
    | cons _ _ => exact nomatch this
  | n + 1, s, w, h, hn, hP => by
    cases hs : s.eag with
    | none => exact absurd hs hn
    | some p =>
      obtain ⟨l, d⟩ := p
      cases l with
      | nil =>
        have e : eagerLoop g (n + 1) s = s := by unfold eagerLoop; rw [hs]
        rw [e]
        refine ⟨(Go.refl w).nzE, rfl, fun h => ⟨h, fun a d he b hb => ?_⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact nomatch hb
      | cons b0 a =>
        have e : eagerLoop g (n + 1) s = eagerLoop g n (estep g s) := by
          rw [eagerLoop, hs]
        have et : eturns g (n + 1) s = eturn g s ++ eturns g n (estep g s) := by rw [eturns, hs]
        rw [e, et]
        obtain ⟨g1, g2, g3, g4, _, g5, g6⟩ := estep_go hg (P := P) w h hn hP
        obtain ⟨k1, k2, k3⟩ := eagerLoop_go hg n (estep g s) g1.2.ofnz g2 g3 (fun v hv => Nat.lt_of_lt_of_le (hP v hv) g1.1.next)
        refine ⟨g1.useq w k1 hP, k2.trans g5, fun hh => ⟨g4 ▸ (k3 hh).1, fun a' d' he b hb => ?_⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        rcases g6 b0 a d hs b hb with ⟨sb, h⟩ | ⟨a2, d2, h1, h2⟩
        · exact ⟨sb, List.mem_append_left _ h⟩
        · obtain ⟨sb, h⟩ := (k3 hh).2 a2 d2 h1 b h2
          exact ⟨sb, List.mem_append_right _ h⟩

/-- Whether RunUserEffects runs `e` (steps 1.a to 1.d of sec-runusereffects). -/
def URuns (g : XGraph V X Unit) (e : Nat) (s : St V X) : Prop :=
  (s.effs e).dead = false ∧ skipped s e = false ∧ (isDirty g e s).1 = true

/-- The state after the run of user effect `e`, when RunEagerBlocks starts. -/
def urun (g : XGraph V X Unit) (e : Nat) (s : St V X) : St V X :=
  rerun g e { (isDirty g e s).2 with eag := some ([], []) }

theorem userVisit_run {n e : Nat} {s : St V X} (h : URuns g e s) : userVisit g n s e =
    let t := eagerLoop g n { urun g e s with dfr := some s.early }
    { t with eag := none, dfr := none
             early := fun i => if t.ds.sver i ≠ s.ds.sver i then some (t.ds.sval i) else s.early i } := by
  unfold userVisit
  rw [ite_eq_right (by rw [h.1, h.2.1]; decide), ite_eq_left h.2.2]
  rfl

/-- **What the turn of a user effect can change**: the user effect runs, and block effects. -/
theorem userVisit_go (hg : g.Acyclic) (n : Nat) {s : St V X} (i : UI g s) {e : Nat} (he : e < s.next) :
    UI g (userVisit g n s e) ∧ Go g (Eu (· = e) (userVisit g n s e)) (nz s) (nz (userVisit g n s e)) ∧
    ((userVisit g n s e).stuck = false → s.stuck = false) := by
  have ui : ∀ t : St V X, Go g (Eu (· = e) t) (nz s) (nz t) → t.eag = none → t.dfr = none → (t.stuck = false → s.stuck = false) → UI g t := by
    intro t h h1 h2 h3
    have fr := h.1
    have hu : t.upds = none := by obtain ⟨l, x⟩ := fr.upds; exact x.trans (by show (nz s).upds.map _ = none; rw [show (nz s).upds = none from i.upds]; rfl)
    have hcm : t.comm = true := fr.comm.trans i.comm
    refine ⟨h.2.ofnz, Nat.lt_of_lt_of_le i.pos fr.next, (fr.ds i.ds).1, fun hst b hb hk => ?_, fr.lst i.lst, fr.ust i.ust, fr.bop.2 i.opn, fr.acl i.acl, ?_, hu,
      hcm, h2, h1⟩
    · by_cases hbs : b < s.next
      · have hk' := (fr.stat b hbs).kind.symm.trans hk
        exact fr.brc b hbs hk' (i.cl (h3 hst) b (live_mono fr hbs hb) hk')
      · exact (fr.new b (Nat.le_of_not_lt hbs) hb.1).1 hk
    · obtain ⟨l, x⟩ := fr.coll; exact x.trans (by show (nz s).coll.map _ = none; rw [show (nz s).coll = none from i.coll]; rfl)
  have h0 := (isDirty_soft hg e s).go i.wf
  have wk : ∀ {a b : St V X}, Go g (· = e) a b → Go g (Eu (· = e) b) a b := fun h => h.weaken (fun _ => Or.inl)
  have fin : ∀ t : St V X, Go g (Eu (· = e) t) (nz s) (nz t) → t.eag = none → t.dfr = none → (t.stuck = false → s.stuck = false) →
      UI g t ∧ Go g (Eu (· = e) t) (nz s) (nz t) ∧ (t.stuck = false → s.stuck = false) := fun t h a b c => ⟨ui t h a b c, h, c⟩
  by_cases hd : ((s.effs e).dead || skipped s e) = true
  · have : userVisit g n s e = s := by unfold userVisit; rw [ite_eq_left hd]
    rw [this]; exact fin s (Go.refl i.wf).nzE i.eag i.dfr id
  · have hd' : (s.effs e).dead = false ∧ skipped s e = false := by simpa using hd
    by_cases hi : (isDirty g e s).1 = true
    · rw [userVisit_run ⟨hd'.1, hd'.2, hi⟩]
      have hl0 := h0.live ⟨he, hd'.1⟩
      have w1 : WF ({ (isDirty g e s).2 with eag := some ([], []) } : St V X) :=
        h0.2.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)
      have h1 : Go g (· = e) { (isDirty g e s).2 with eag := some ([], []) } (urun g e s) := rerun_go (g := g) hg e w1 hl0
      have hz := (wk h1).nzE
      rw [nz_eag] at hz
      have hb1 : Ebk (urun g e s) := by
        refine Ebk.grow (g := g) (s := { (isDirty g e s).2 with eag := some ([], []) }) ?_ h1.1 (fun h => nomatch h)
        intro a d he b hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact hb.elim (fun h => nomatch h) (fun h => nomatch h)
      have hn1 : (urun g e s).eag ≠ none := by
        obtain ⟨l, h, _⟩ := h1.1.eag.2 [] [] rfl
        rw [show (urun g e s).eag = _ from h]; exact fun h => nomatch h
      have a1 : Go g (Eu (· = e) (urun g e s)) (nz s) (nz (urun g e s)) :=
        Go.useq (b := (isDirty g e s).2) i.wf (wk h0).nzE hz (fun v h => by rw [show v = e from h]; exact he)
      have h2 : (urun g e s).stuck = (isDirty g e s).2.stuck := h1.1.stuck
      dsimp only
      clear h1
      generalize urun g e s = u at a1 hb1 hn1 h2 ⊢
      have hnx : ∀ v, v = e → v < u.next := fun v h => by
        rw [h]; exact Nat.lt_of_lt_of_le he a1.1.next
      obtain ⟨b1, _, b3⟩ := eagerLoop_go hg (P := (· = e)) n { u with dfr := some s.early }
        (a1.2.ofnz.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)) hb1 hn1 hnx
      have b3 := fun h => (b3 h).1
      generalize eagerLoop g n { u with dfr := some s.early } = t at b1 b3 ⊢
      have b1 : Go g (Eu (· = e) t) (nz u) (nz t) := b1
      have a2 := Go.useq i.wf a1 b1 (fun v h => by rw [show v = e from h]; exact he)
      exact fin _ a2 rfl rfl (fun h => h0.1.stuck.symm.trans (h2.symm.trans (b3 h)))
    · have : userVisit g n s e = (isDirty g e s).2 := by unfold userVisit; rw [ite_eq_right hd, ite_eq_right hi]
      rw [this]
      exact fin _ (wk h0).nzE (h0.1.eag.1 i.eag) (h0.1.dfr.trans i.dfr) (fun h => h0.1.stuck.symm.trans h)

/-- The states in which the user effects of the list have their turn. -/
def uturns (g : XGraph V X Unit) (n : Nat) : List Nat → St V X → List (Nat × St V X)
  | [], _ => []
  | e :: l, s => (e, s) :: uturns g n l (userVisit g n s e)

/-- **What RunUserEffects can change**: only the user effects of the list and block effects run. -/
theorem users_go (hg : g.Acyclic) (n : Nat) : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next) →
    UI g (l.foldl (userVisit g n) s) ∧
    Go g (Eu (· ∈ l) (l.foldl (userVisit g n) s)) (nz s) (nz (l.foldl (userVisit g n) s)) ∧
    ((l.foldl (userVisit g n) s).stuck = false → s.stuck = false)
  | [], s, i, _ => ⟨i, (Go.refl i.wf).nzE, id⟩
  | e :: l, s, i, hl => by
    rw [List.foldl_cons]
    have he := hl e List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := userVisit_go hg n i he
    obtain ⟨k1, k2, k3⟩ := users_go hg n l _ h1 (fun d hd => Nat.lt_of_lt_of_le (hl d (List.mem_cons_of_mem _ hd)) h2.1.next)
    refine ⟨k1, ?_, fun h => h3 (k3 h)⟩
    refine Go.useq i.wf (h2.weaken (fun v hv => hv.imp (fun h => ?_) id)) (k2.weaken (fun v hv => hv.imp (List.mem_cons_of_mem _) id)) hl
    rw [show v = e from h]; exact List.mem_cons_self

/-- The turns of the list: one for each effect, in the order of the list, each from the state that the earlier ones
  leave. -/
theorem uturns_spec (hg : g.Acyclic) (n : Nat) : ∀ (l : List Nat) (s : St V X), UI g s → (∀ e ∈ l, e < s.next) →
    (uturns g n l s).map (·.1) = l ∧
    ∀ e se, (e, se) ∈ uturns g n l s → UI g se ∧ e < se.next ∧ ∃ l1 l2, l = l1 ++ e :: l2 ∧ se = l1.foldl (userVisit g n) s ∧
      l.foldl (userVisit g n) s = l2.foldl (userVisit g n) (userVisit g n se e)
  | [], _, _, _ => ⟨rfl, fun _ _ h => nomatch h⟩
  | a :: l, s, i, hl => by
    obtain ⟨h1, h2, _⟩ := userVisit_go hg n i (hl a List.mem_cons_self)
    obtain ⟨k1, k2⟩ := uturns_spec hg n l _ h1 (fun d hd => Nat.lt_of_lt_of_le (hl d (List.mem_cons_of_mem _ hd)) h2.1.next)
    refine ⟨by unfold uturns; rw [List.map_cons, k1], fun e se h => ?_⟩
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨i, hl e List.mem_cons_self, [], l, rfl, rfl, rfl⟩
    · obtain ⟨a1, a2, l1, l2, a3, a4, a5⟩ := k2 e se h
      exact ⟨a1, a2, a :: l1, l2, by rw [a3]; rfl, a4, a5⟩

end SvelteReactivity.Pkg07Reactivity07
