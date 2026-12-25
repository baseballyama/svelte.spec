/-
  Annex D.1, package 07-reactivity-03: the effect tree. In every reachable state the [[Children]] lists
  form a tree (`TI`): the [[Parent]] of a child is the effect that lists it, and no list has an effect
  twice. Every task keeps this.

  Clause references: sec-reactivity-effect-records, sec-createeffect, sec-destroyeffect,
  sec-destroyeffectchildren.
-/
import SvelteReactivity.Pkg07Reactivity03Life

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity03

open SvelteReactivity SvelteReactivity.XM

variable {V X R : Type}

/-- No effect has `c` in its [[Children]]. -/
def Un (st : MS V X R) (c : Nat) : Prop := ∀ p r, st.effs p = some r → c ∉ r.kids

/-- The [[Children]] lists form a tree (sec-reactivity-effect-records). -/
structure TI (st : MS V X R) : Prop where
  par : ∀ p r c, st.effs p = some r → c ∈ r.kids → ∃ rc, st.effs c = some rc ∧ rc.parent = some p
  nodup : ∀ p r, st.effs p = some r → r.kids.Nodup

/-- What a task does to the tree: the [[Children]] lists get only new effects, and an effect that is in no
  list keeps its [[Parent]], unless it is one of `cs`. -/
structure Gr (cs : List Nat) (a b : MS V X R) : Prop where
  kids : ∀ p r' c, b.effs p = some r' → c ∈ r'.kids → c < a.next → ∃ r, a.effs p = some r ∧ c ∈ r.kids
  par : ∀ c r, a.effs c = some r → Un a c → c ∉ cs → ∃ r', b.effs c = some r' ∧ r'.parent = r.parent

theorem Gr.un {cs : List Nat} {a b : MS V X R} (h : Gr cs a b) {c : Nat} (hu : Un a c) (hc : c < a.next) : Un b c := by
  intro p r' hr' hm
  obtain ⟨r, hr, hm'⟩ := h.kids p r' c hr' hm hc
  exact hu p r hr hm'

/-- The result of a task. -/
def Rs (cs : List Nat) (a b : MS V X R) : Prop := WF b ∧ TI b ∧ a.next ≤ b.next ∧ Gr cs a b

theorem Rs.refl {a : MS V X R} (hw : WF a) (ht : TI a) : Rs [] a a :=
  ⟨hw, ht, Nat.le_refl _, fun _ r' _ h hc _ => ⟨r', h, hc⟩, fun _ r h _ _ => ⟨r, h, rfl⟩⟩

theorem Rs.tr {cs ds : List Nat} {a b c : MS V X R} (hw : WF a) (h : Rs cs a b) (k : Rs ds b c) : Rs (cs ++ ds) a c := by
  refine ⟨k.1, k.2.1, Nat.le_trans h.2.2.1 k.2.2.1, fun p r' x hr hx hlt => ?_, fun x r hr hu hx => ?_⟩
  · obtain ⟨r1, h1, h2⟩ := k.2.2.2.kids p r' x hr hx (Nat.lt_of_lt_of_le hlt h.2.2.1)
    exact h.2.2.2.kids p r1 x h1 h2 hlt
  · obtain ⟨r1, h1, h2⟩ := h.2.2.2.par x r hr hu (fun h' => hx (List.mem_append_left _ h'))
    obtain ⟨r2, h3, h4⟩ := k.2.2.2.par x r1 h1 (h.2.2.2.un hu (hw.lt hr)) (fun h' => hx (List.mem_append_right _ h'))
    exact ⟨r2, h3, h4.trans h2⟩

/-- Effects of `cs` that were in a list need no exception. -/
theorem Rs.drop {cs : List Nat} {a b : MS V X R} (h : Rs cs a b) (hc : ∀ c ∈ cs, ¬ Un a c) : Rs [] a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.kids, fun c r hr hu _ => h.2.2.2.par c r hr hu (fun h' => hc c h' hu)⟩

theorem E1.rs {a b : MS V X R} (h : E1 a b) (hw : WF a) (ht : TI a) : Rs [] a b := by
  refine ⟨h.wf hw, ?_⟩
  obtain ⟨hn, _, h | ⟨e, r, r', he, h, _, _, hk, hp⟩⟩ := h
  · refine ⟨⟨?_, ?_⟩, Nat.le_of_eq hn.symm, ⟨?_, ?_⟩⟩ <;> rw [h]
    · exact ht.par
    · exact ht.nodup
    · exact fun p r' c h1 h2 _ => ⟨r', h1, h2⟩
    · exact fun c r h1 _ _ => ⟨r, h1, rfl⟩
  · have back : ∀ p q, b.effs p = some q → ∃ q', a.effs p = some q' ∧ q.kids.Sublist q'.kids ∧ q.parent = q'.parent := by
      intro p q hq
      rw [h] at hq
      by_cases hx : p = e
      · subst hx; simp [XM.oset] at hq; subst hq; exact ⟨r, he, hk, hp⟩
      · simp [XM.oset, hx] at hq; exact ⟨q, hq, List.Sublist.refl _, rfl⟩
    have fwd : ∀ p q, a.effs p = some q → ∃ q', b.effs p = some q' ∧ q'.parent = q.parent := by
      intro p q hq
      rw [h]
      by_cases hx : p = e
      · subst hx; rw [he] at hq; cases hq; exact ⟨r', by simp [XM.oset], hp⟩
      · exact ⟨q, by simp [XM.oset, hx, hq], rfl⟩
    refine ⟨⟨fun p q c hq hc => ?_, fun p q hq => ?_⟩, Nat.le_of_eq hn.symm, ⟨fun p q c hq hc _ => ?_, fun c q hq _ _ => fwd c q hq⟩⟩
    · obtain ⟨q', h1, h2, _⟩ := back p q hq
      obtain ⟨rc, h3, h4⟩ := ht.par p q' c h1 (h2.subset hc)
      obtain ⟨rc', h5, h6⟩ := fwd c rc h3
      exact ⟨rc', h5, h6.trans h4⟩
    · obtain ⟨q', h1, h2, _⟩ := back p q hq
      exact (ht.nodup p q' h1).sublist h2
    · obtain ⟨q', h1, h2, _⟩ := back p q hq
      exact ⟨q', h1, h2.subset hc⟩

theorem detach_rs {a : MS V X R} (hw : WF a) (ht : TI a) {c : Nat} (hu : Un a c) : Rs [c] a (detach c a) := by
  refine ⟨(detach_wf hw c).1, ?_⟩
  unfold detach; split
  · rename_i r h
    have back : ∀ p q, oset a.effs c { r with parent := none } p = some q → ∃ q', a.effs p = some q' ∧ q.kids = q'.kids := by
      intro p q hq
      by_cases hx : p = c
      · subst hx; simp [oset] at hq; subst hq; exact ⟨r, h, rfl⟩
      · simp [oset, hx] at hq; exact ⟨q, hq, rfl⟩
    refine ⟨⟨fun p q x hq hx => ?_, fun p q hq => ?_⟩, Nat.le_refl _, ⟨fun p q x hq hx _ => ?_, fun x q hq _ hx => ⟨q, ?_, rfl⟩⟩⟩
    · obtain ⟨q', h1, h2⟩ := back p q hq
      rw [h2] at hx
      obtain ⟨rc, h3, h4⟩ := ht.par p q' x h1 hx
      have : x ≠ c := fun h' => hu p q' h1 (h' ▸ hx)
      exact ⟨rc, by simp [oset, this, h3], h4⟩
    · obtain ⟨q', h1, h2⟩ := back p q hq; rw [h2]; exact ht.nodup p q' h1
    · obtain ⟨q', h1, h2⟩ := back p q hq; exact ⟨q', h1, h2 ▸ hx⟩
    · have : x ≠ c := by simpa using hx
      simp [oset, this, hq]
  · exact ⟨ht, Nat.le_refl _, fun _ r' _ h hc _ => ⟨r', h, hc⟩, fun _ r h _ _ => ⟨r, h, rfl⟩⟩

theorem kill_rs {a : MS V X R} (hw : WF a) (ht : TI a) (e : Nat) : Rs [] a (kill e a) := by
  refine ⟨(kill_wf hw e).1, ?_⟩
  unfold kill; split
  · rename_i r h
    have back : ∀ p q, oset a.effs e { r with dead := true } p = some q → ∃ q', a.effs p = some q' ∧ q.kids = q'.kids := by
      intro p q hq
      by_cases hx : p = e
      · subst hx; simp [oset] at hq; subst hq; exact ⟨r, h, rfl⟩
      · simp [oset, hx] at hq; exact ⟨q, hq, rfl⟩
    have fwd : ∀ p q, a.effs p = some q → ∃ q', oset a.effs e { r with dead := true } p = some q' ∧ q'.parent = q.parent := by
      intro p q hq
      by_cases hx : p = e
      · subst hx; rw [h] at hq; cases hq; exact ⟨{ r with dead := true }, by simp [oset], rfl⟩
      · exact ⟨q, by simp [oset, hx, hq], rfl⟩
    refine ⟨⟨fun p q x hq hx => ?_, fun p q hq => ?_⟩, Nat.le_refl _, ⟨fun p q x hq hx _ => ?_, fun x q hq _ _ => fwd x q hq⟩⟩
    · obtain ⟨q', h1, h2⟩ := back p q hq
      rw [h2] at hx
      obtain ⟨rc, h3, h4⟩ := ht.par p q' x h1 hx
      obtain ⟨rc', h5, h6⟩ := fwd x rc h3
      exact ⟨rc', h5, h6.trans h4⟩
    · obtain ⟨q', h1, h2⟩ := back p q hq; rw [h2]; exact ht.nodup p q' h1
    · obtain ⟨q', h1, h2⟩ := back p q hq; exact ⟨q', h1, h2 ▸ hx⟩
  · exact ⟨ht, Nat.le_refl _, fun _ r' _ h hc _ => ⟨r', h, hc⟩, fun _ r h _ _ => ⟨r, h, rfl⟩⟩

/-- A new effect is in no [[Children]] list yet, and has the parent `par`. -/
theorem createP_rs {a : MS V X R} (hw : WF a) (ht : TI a) (par : Option Nat) (t : Nat) :
    Rs [] a (createP par t a) ∧ Un (createP par t a) a.next ∧
      (createP par t a).effs a.next = some ⟨t, par, [], [], false, false, false, none, 0, false⟩ := by
  have hold : ∀ p q, (createP par t a).effs p = some q → q.kids ≠ [] → a.effs p = some q := by
    intro p q hq hk
    by_cases hx : p = a.next
    · subst hx; simp [createP, oset] at hq; subst hq; exact absurd rfl hk
    · simpa [createP, oset, hx] using hq
  have hk0 : ∀ p q x, (createP par t a).effs p = some q → x ∈ q.kids → a.effs p = some q :=
    fun p q x hq hx => hold p q hq (fun h => by rw [h] at hx; cases hx)
  have hkeep : ∀ p q, a.effs p = some q → (createP par t a).effs p = some q := by
    intro p q hq
    have := hw.lt hq
    simp [createP, oset, show p ≠ a.next by omega, hq]
  refine ⟨⟨(createP_mono hw par t).2, ⟨fun p q x hq hx => ?_, fun p q hq => ?_⟩, by simp [createP],
    ⟨fun p q x hq hx _ => ⟨q, hk0 p q x hq hx, hx⟩, fun x q hq _ _ => ⟨q, hkeep x q hq, rfl⟩⟩⟩, ?_, by simp [createP, oset]⟩
  · obtain ⟨rc, h1, h2⟩ := ht.par p q x (hk0 p q x hq hx) hx
    exact ⟨rc, hkeep x rc h1, h2⟩
  · by_cases hk : q.kids = []
    · rw [hk]; exact List.nodup_nil
    · exact ht.nodup p q (hold p q hq hk)
  · intro p q hq hx
    obtain ⟨rc, h1, _⟩ := ht.par p q a.next (hk0 p q a.next hq hx) hx
    have := hw.lt h1; omega

/-- Step 6.a of CreateEffect for an effect that is in no list and whose [[Parent]] is `par`; `a0` is the state
  in which the effect was created. -/
theorem attach_rs {a0 a : MS V X R} (hw : WF a) (ht : TI a) {par : Option Nat} (hp : ∀ p, par = some p → p < a0.next)
    (hu : Un a a0.next) (hc : ∃ rc, a.effs a0.next = some rc ∧ rc.parent = par) (h0 : a0.next ≤ a.next) (hg : Gr [] a0 a) :
    Rs [] a0 (attach par a0.next a) := by
  refine ⟨(attach_wf hw par a0.next hp).1, ?_⟩
  unfold attach; split
  · rename_i p
    split
    · rename_i rp hrp
      have back : ∀ x q, oset a.effs p { rp with kids := rp.kids ++ [a0.next] } x = some q → ∃ q', a.effs x = some q' ∧
          q'.parent = q.parent ∧ ∀ y ∈ q.kids, y ∈ q'.kids ∨ (y = a0.next ∧ x = p) := by
        intro x q hq
        by_cases hx : x = p
        · subst hx; simp [oset] at hq; subst hq
          exact ⟨rp, hrp, rfl, fun y hy => by simpa using hy⟩
        · simp [oset, hx] at hq; exact ⟨q, hq, rfl, fun y hy => .inl hy⟩
      have fwd : ∀ x q, a.effs x = some q → ∃ q', oset a.effs p { rp with kids := rp.kids ++ [a0.next] } x = some q' ∧ q'.parent = q.parent := by
        intro x q hq
        by_cases hx : x = p
        · subst hx; rw [hrp] at hq; cases hq; exact ⟨{ rp with kids := rp.kids ++ [a0.next] }, by simp [oset], rfl⟩
        · exact ⟨q, by simp [oset, hx, hq], rfl⟩
      refine ⟨⟨fun x q y hq hy => ?_, fun x q hq => ?_⟩, h0, ⟨fun x q y hq hy hlt => ?_, fun x q hq hux hn => ?_⟩⟩
      · obtain ⟨q', h1, _, h2⟩ := back x q hq
        rcases h2 y hy with h2 | ⟨h2, h3⟩
        · obtain ⟨rc, h3, h4⟩ := ht.par x q' y h1 h2
          obtain ⟨rc', h5, h6⟩ := fwd y rc h3
          exact ⟨rc', h5, h6.trans h4⟩
        · subst h2; subst h3
          obtain ⟨rc, h3, h4⟩ := hc
          obtain ⟨rc', h5, h6⟩ := fwd _ rc h3
          exact ⟨rc', h5, h6.trans h4⟩
      · by_cases hx : x = p
        · subst hx; simp [oset] at hq; subst hq
          have := ht.nodup x rp hrp
          rw [List.nodup_append]
          exact ⟨this, by simp, fun y hy z hz => by simp at hz; subst hz; exact fun h' => hu x rp hrp (h' ▸ hy)⟩
        · simp [oset, hx] at hq; exact ht.nodup x q hq
      · obtain ⟨q', h1, _, h2⟩ := back x q hq
        rcases h2 y hy with h2 | ⟨h2, _⟩
        · exact hg.kids x q' y h1 h2 hlt
        · omega
      · obtain ⟨q', h1, h2⟩ := hg.par x q hq hux hn
        obtain ⟨q2, h3, h4⟩ := fwd x q' h1
        exact ⟨q2, h3, h4.trans h2⟩
    · exact ⟨ht, h0, hg⟩
  · exact ⟨ht, h0, hg⟩

section
variable [Inhabited V] [DecidableEq V] {g : OG V X R}

theorem startRun_rs {a : MS V X R} (hw : WF a) (ht : TI a) (e : Nat) : Rs [] a (startRun g.mg e a) := by
  have hw' := (startRun_mono g.mg hw e).2
  have h1 := abortE_e1 g.mg .rerun e a
  have k1 := h1.rs hw ht
  revert hw'
  unfold startRun; dsimp only; split
  · rename_i r h
    intro hw'
    have h2 : E1 (abortE g.mg .rerun e a) { abortE g.mg .rerun e a with
        effs := oset (abortE g.mg .rerun e a).effs e { r with forced := false, runs := r.runs + 1 } } :=
      E1.oset _ h rfl rfl rfl rfl (List.Sublist.refl _) rfl (fun _ h => h)
    have k2 := k1.tr hw (h2.rs k1.1 k1.2.1)
    exact ⟨hw', ⟨k2.2.1.par, k2.2.1.nodup⟩, k2.2.2.1, ⟨k2.2.2.2.kids, k2.2.2.2.par⟩⟩
  · exact fun _ => k1

/-- The children that DestroyEffectChildren gets are in no list (step 1 of sec-destroyeffectchildren has
  emptied it). -/
def TU (t : OT V X) (a : OS V X R) : Prop :=
  match t with
  | .destroyKids cs => ∀ c ∈ cs, Un a.m c ∧ c < a.m.next
  | _ => True

/-- The effects whose [[Parent]] a task can change. -/
def xs : OT V X → List Nat
  | .destroyKids cs => cs
  | _ => []

theorem clearKids_un {a : MS V X R} (hw : WF a) (ht : TI a) {e : Nat} {r : ER V X} (hr : a.effs e = some r) :
    ∀ c ∈ r.kids, Un (clearKids e a) c ∧ c < (clearKids e a).next := by
  intro c hc
  obtain ⟨rc, h1, h2⟩ := ht.par e r c hr hc
  have hn : (clearKids e a).next = a.next := (clearKids_e1 e a).1
  refine ⟨fun p q hq hm => ?_, by rw [hn]; exact hw.lt h1⟩
  unfold clearKids at hq
  rw [hr] at hq
  by_cases hp : p = e
  · subst hp; simp [oset] at hq; subst hq; cases hm
  · simp [oset, hp] at hq
    obtain ⟨rc', h3, h4⟩ := ht.par p q c hq hm
    rw [h1] at h3; cases h3; rw [h2] at h4; cases h4; exact hp rfl

/-- **The effect tree.** Every task keeps the tree. -/
theorem goO_ti : ∀ (n : Nat) (t : OT V X) (st : OS V X R), WF st.m → TI st.m → TB g t st → TU t st →
    Rs (xs t) st.m (goO g n t st).m := by
  intro n
  induction n with
  | zero =>
    intro t st hw ht _ _
    have h := (raise_e1 st.m).rs hw ht
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.kids, fun c r hr hu _ => h.2.2.2.par c r hr hu (by simp)⟩
  | succ n ih =>
    intro t st hw ht hb hu
    have qr : ∀ {a : MS V X R} {m'}, WF a → TI a → Q a m' → Rs [] a m' := fun hw ht hq => hq.e1.rs hw ht
    have ab : ∀ {a : MS V X R}, WF a → TI a → Rs [] a (abruptR a) := fun hw ht => (abruptR_e1 _).rs hw ht
    cases t with
    | runE e =>
      rw [goO]
      split
      · exact Rs.refl hw ht
      · rename_i r hr
        split
        · exact Rs.refl hw ht
        · have r0 := (clearKids_e1 e st.m).rs hw ht
          have r1 := r0.tr hw (ih (.destroyKids r.kids) (st.up (clearKids e)) r0.1 r0.2.1 trivial (clearKids_un hw ht hr))
          have r1 : Rs [] st.m _ := r1.drop (fun c hc hu' => hu' e r hr hc)
          have r2 := r1.tr hw ((tearO_e1 g e _).rs r1.1 r1.2.1)
          dsimp only
          split
          · exact r2
          · have r3 := r2.tr hw (startRun_rs (g := g) r2.1 r2.2.1 e)
            exact r3.tr hw (ih (.exec _) (OS.up _ _) r3.1 r3.2.1 trivial trivial)
    | exec p =>
      cases p with
      | ret v => rw [goO]; exact (commitO_e1 g v st).rs hw ht
      | throw => rw [goO]; exact ab hw ht
      | read s k =>
        rw [goO]
        have r1 := qr hw ht (readE_q g.mg (tracksTop g.mg st.m) s st.m)
        have r2 := r1.tr hw (ih (.evals (evald st.m.d (readE g.mg (tracksTop g.mg st.m) s st.m).1.d (sigB s))) { st with m := _ } r1.1 r1.2.1 trivial trivial)
        split
        · exact r2.tr hw (ab r2.1 r2.2.1)
        · exact r2.tr hw (ih (.exec _) _ r2.1 r2.2.1 trivial trivial)
      | readU s k =>
        rw [goO]
        have r1 := qr hw ht (readE_q g.mg false s st.m)
        have r2 := r1.tr hw (ih (.evals (evald st.m.d (readE g.mg false s st.m).1.d (sigB s))) { st with m := _ } r1.1 r1.2.1 trivial trivial)
        split
        · exact r2.tr hw (ab r2.1 r2.2.1)
        · exact r2.tr hw (ih (.exec _) _ r2.1 r2.2.1 trivial trivial)
      | write i v next =>
        rw [goO]
        have r1 := qr hw ht (wr_q g.mg (tracksTop g.mg st.m) st.m i v)
        exact r1.tr hw (ih (.exec _) (OS.up _ _) r1.1 r1.2.1 trivial trivial)
      | assign d v next =>
        rw [goO]
        have r1 := qr hw ht (asgE_q g.mg d v st.m)
        have r2 := r1.tr hw (ih (.evals (evald st.m.d (asgE g.mg d v st.m).d (d + 1))) { st with m := _ } r1.1 r1.2.1 trivial trivial)
        split
        · exact r2.tr hw (ab r2.1 r2.2.1)
        · exact r2.tr hw (ih (.exec _) _ r2.1 r2.2.1 trivial trivial)
      | spawn t next =>
        rw [goO]
        have r2 := ih (.spawn (topEff st.m) t) st hw ht (topEff_lt hw) trivial
        split
        · exact r2.tr hw (ab r2.1 r2.2.1)
        · exact r2.tr hw (ih (.exec _) _ r2.1 r2.2.1 trivial trivial)
      | flush next =>
        rw [goO]
        have r2 := ih .flush st hw ht trivial trivial
        split
        · exact r2.tr hw (ab r2.1 r2.2.1)
        · exact r2.tr hw (ih (.exec _) _ r2.1 r2.2.1 trivial trivial)
      | signal next =>
        rw [goO]
        have r1 := ((markReq_e1 st.m).q (setRq_q (markReq st.m))).rs hw ht
        exact r1.tr hw (ih (.exec _) (OS.up _ _) r1.1 r1.2.1 trivial trivial)
      | tracking k => rw [goO]; exact ih (.exec _) _ hw ht trivial trivial
    | spawn par t =>
      rw [goO]
      split
      · exact Rs.refl hw ht
      · obtain ⟨c1, c2, c3⟩ := createP_rs hw ht par t
        have hlt : st.m.next < (createP par t st.m).next := by simp [createP]
        dsimp only
        split
        · have r2 := qr c1.1 c1.2.1 ((ensureBatch_q (createP par t st.m)).trans (schedule_q _ st.m.next))
          obtain ⟨rc, h1, h2⟩ := r2.2.2.2.par _ _ c3 c2 (by simp)
          have r3 := c1.tr hw r2
          exact attach_rs r2.1 r2.2.1 hb (r2.2.2.2.un c2 hlt) ⟨rc, h1, h2⟩ r3.2.2.1 r3.2.2.2
        · have r1 := startRun_rs (g := g) c1.1 c1.2.1 st.m.next
          have r2 := r1.tr c1.1 (ih (.exec (g.prog t)) (st.up (fun m => startRun g.mg st.m.next (createP par t m))) r1.1 r1.2.1 trivial trivial)
          have r3 := c1.tr hw r2
          split
          · exact r3.tr hw (ih (.destroyE st.m.next) _ r3.1 r3.2.1 trivial trivial)
          · obtain ⟨rc, h1, h2⟩ := r2.2.2.2.par _ _ c3 c2 (by simp [xs])
            exact attach_rs r2.1 r2.2.1 hb (r2.2.2.2.un c2 hlt) ⟨rc, h1, h2⟩ r3.2.2.1 r3.2.2.2
    | destroyE e =>
      rw [goO]
      split
      · exact Rs.refl hw ht
      · rename_i r hr
        split
        · exact Rs.refl hw ht
        · have r0 := (clearKids_e1 e st.m).rs hw ht
          have r1 := r0.tr hw (ih (.destroyKids r.kids) (st.up (clearKids e)) r0.1 r0.2.1 trivial (clearKids_un hw ht hr))
          have r1 : Rs [] st.m _ := r1.drop (fun c hc hu' => hu' e r hr hc)
          have r2 := r1.tr hw ((tearO_e1 g e _).rs r1.1 r1.2.1)
          have r3 := r2.tr hw ((unlink_e1 e _).rs r2.1 r2.2.1)
          exact r3.tr hw (kill_rs r3.1 r3.2.1 e)
    | destroyKids cs =>
      cases cs with
      | nil => rw [goO]; exact Rs.refl hw ht
      | cons c cs =>
        rw [goO]
        have r1 := (abortE_e1 g.mg .destroy c st.m).rs hw ht
        obtain ⟨u1, u2⟩ := hu c (by simp)
        have key : ∀ (b : OS V X R), Rs [c] st.m b.m → Rs (xs (.destroyKids (c :: cs) : OT V X)) st.m (goO g n (.destroyKids cs) b).m := by
          intro b rb
          refine rb.tr hw (ih (.destroyKids cs) b rb.1 rb.2.1 trivial (fun x hx => ?_))
          obtain ⟨v1, v2⟩ := hu x (List.mem_cons_of_mem _ hx)
          exact ⟨rb.2.2.2.un v1 v2, Nat.lt_of_lt_of_le v2 rb.2.2.1⟩
        have wk : ∀ {b : MS V X R}, Rs [] st.m b → Rs [c] st.m b :=
          fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.kids, fun x r hr hu _ => h.2.2.2.par x r hr hu (by simp)⟩
        split
        · split
          · exact key ((st.up (abortE g.mg .destroy c)).up (detach c)) (r1.tr hw (detach_rs r1.1 r1.2.1 (r1.2.2.2.un u1 u2)))
          · exact key _ (wk (r1.tr hw (ih (.destroyE c) (st.up (abortE g.mg .destroy c)) r1.1 r1.2.1 trivial trivial)))
        · exact key (st.up (abortE g.mg .destroy c)) (wk r1)
    | destroyAll cs =>
      cases cs with
      | nil => rw [goO]; exact Rs.refl hw ht
      | cons c cs =>
        rw [goO]
        have r1 := ih (.destroyE c) st hw ht trivial trivial
        exact r1.tr hw (ih (.destroyAll cs) _ r1.1 r1.2.1 trivial trivial)
    | evals ks =>
      cases ks with
      | nil => rw [goO]; exact Rs.refl hw ht
      | cons k ks =>
        rw [goO]
        split
        · rename_i hce
          have hown : ∀ p, g.owner k = some p → p < st.m.next := by
            intro p hp
            unfold canEval at hce
            rw [hp] at hce
            simp only [MS.live] at hce
            cases hr : st.m.effs p with
            | none => rw [hr] at hce; cases hce
            | some r => exact hw.lt hr
          have r1 := ih (.destroyAll (st.owned k)) { st with owned := fset st.owned k [] } hw ht trivial trivial
          have r2 := r1.tr hw (ih (.spawnD k (g.body k (st.m.d.runs k - 1))) _ r1.1 r1.2.1
            (fun p hp => Nat.lt_of_lt_of_le (hown p hp) r1.2.2.1) trivial)
          exact r2.tr hw (ih (.evals ks) _ r2.1 r2.2.1 trivial trivial)
        · exact ih (.evals ks) _ hw ht trivial trivial
    | spawnD k ts =>
      cases ts with
      | nil => rw [goO]; exact Rs.refl hw ht
      | cons t ts =>
        rw [goO]
        split
        · exact Rs.refl hw ht
        split
        · exact Rs.refl hw ht
        split
        · exact (raise_e1 _).rs hw ht
        have r1 := ih (.spawn (g.owner k) t) st hw ht hb trivial
        dsimp only
        split
        · exact r1
        · have hb' : ∀ p, g.owner k = some p → p < (goO g n (.spawn (g.owner k) t) st).m.next :=
            fun p hp => Nat.lt_of_lt_of_le (hb p hp) r1.2.2.1
          split
          · exact r1.tr hw (ih (.spawnD k ts) _ r1.1 r1.2.1 hb' trivial)
          · exact r1.tr hw (ih (.spawnD k ts) { m := _, owned := _, bad := _ } r1.1 r1.2.1 hb' trivial)
    | flush =>
      rw [goO]
      split
      · exact Rs.refl hw ht
      split
      · exact Rs.refl hw ht
      split
      · exact qr hw ht ⟨rfl, rfl, rfl, rfl, rfl⟩
      split
      · exact (raise_e1 _).rs hw ht
      · have r1 := qr (m' := { st.m with count := st.m.count + 1, frames := (st.m.sched ++ pullE g.mg st.m) :: st.m.frames, sched := [] })
          hw ht ⟨rfl, rfl, rfl, rfl, rfl⟩
        have r2 := r1.tr hw (ih .round (st.up (fun m => { m with count := m.count + 1, frames := (m.sched ++ pullE g.mg m) :: m.frames, sched := [] })) r1.1 r1.2.1 trivial trivial)
        exact r2.tr hw (ih .flush _ r2.1 r2.2.1 trivial trivial)
    | round =>
      rw [goO]
      split
      · exact Rs.refl hw ht
      split
      · exact Rs.refl hw ht
      · exact qr hw ht ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rename_i e es fs _
        have r1 := qr (m' := { st.m with frames := es :: fs }) hw ht ⟨rfl, rfl, rfl, rfl, rfl⟩
        dsimp only
        split
        · have r2 := r1.tr hw (qr r1.1 r1.2.1 (isDirtyE_q g.mg e _))
          have r3 := r2.tr hw (ih (.evals (evald st.m.d (isDirtyE g.mg e { st.m with frames := es :: fs }).2.d (depB { st.m with frames := es :: fs } e)))
            { st with m := (isDirtyE g.mg e { st.m with frames := es :: fs }).2 } r2.1 r2.2.1 trivial trivial)
          split
          · have r4 := r3.tr hw (ih (.runE e) _ r3.1 r3.2.1 trivial trivial)
            exact r4.tr hw (ih .round _ r4.1 r4.2.1 trivial trivial)
          · exact r3.tr hw (ih .round _ r3.1 r3.2.1 trivial trivial)
        · exact r1.tr hw (ih .round (st.up (fun m => { m with frames := es :: fs })) r1.1 r1.2.1 trivial trivial)

/-- **In every reachable state the effects form a tree** (sec-reactivity-effect-records). -/
theorem oreach_ti {st : OS V X R} (h : OReach g st) : TI st.m := by
  induction h with
  | init vals => exact ⟨(by intro p r c h; cases h), (by intro p r h; cases h)⟩
  | @step st fuel op hr ih =>
    have hw := oreach_wf hr
    have se : ∀ b : MS V X R, TI b → TI (settle b) := fun b h => by
      have := (settle_ev b).2.1
      exact ⟨by rw [this]; exact h.par, by rw [this]; exact h.nodup⟩
    have q1 : ∀ {m'}, Q st.m m' → Rs [] st.m m' := fun hq => hq.e1.rs hw ih
    cases op with
    | set i v => exact (q1 (wr_q g.mg false st.m i v)).2.1
    | assign d v =>
      have r1 := q1 (asgE_q g.mg d v st.m)
      exact se _ (goO_ti fuel (.evals _) { st with m := _ } r1.1 r1.2.1 trivial trivial).2.1
    | get s =>
      have r1 := q1 (readE_q g.mg false s st.m)
      exact se _ (goO_ti fuel (.evals _) { st with m := _ } r1.1 r1.2.1 trivial trivial).2.1
    | flush n => exact se _ (goO_ti n .flush st hw ih trivial trivial).2.1
    | mount t n => exact se _ (goO_ti n (.spawn (topEff st.m) t) st hw ih (topEff_lt hw) trivial).2.1
    | destroy e n => exact se _ (goO_ti n (.destroyE e) st hw ih trivial trivial).2.1
    | disconnect k =>
      refine (q1 (m' := if affected st.m (.der k) = [] then drainD g.mg { st.m with d := disconnectD g.x k st.m.d } else st.m) ?_).2.1
      split
      · exact (drainD_q g.mg _).qaft ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Q.refl _

/-- No exception is left when an operation has ended. -/
theorem oreach_exc {st : OS V X R} (h : OReach g st) : st.m.exc = false := by
  induction h with
  | init vals => rfl
  | @step st fuel op hr ih =>
    cases op with
    | set i v => exact (wr_q g.mg false st.m i v).exc.trans ih
    | disconnect k =>
      show (if affected st.m (.der k) = [] then drainD g.mg { st.m with d := disconnectD g.x k st.m.d } else st.m).exc = false
      split
      · exact (drainD_q g.mg _).exc.trans ih
      · exact ih
    | assign d v => exact (settle_ev _).2.2.2.1
    | get s => exact (settle_ev _).2.2.2.1
    | flush n => exact (settle_ev _).2.2.2.1
    | mount t n => exact (settle_ev _).2.2.2.1
    | destroy e n => exact (settle_ev _).2.2.2.1

end

end SvelteReactivity.Pkg07Reactivity03
