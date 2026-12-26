/-
  Annex D.1, package 07-reactivity-07: step 5 of ProcessBatch (sec-processbatch): ResolveRoots marks the way to every
  scheduled effect (`resolve_spec`), and the rounds of the traversal visit all of them (`rounds_visit`).

  Clause references: sec-processbatch, sec-resolveroots, sec-traverseeffecttree.
-/
import SvelteReactivity.Pkg07Reactivity07Order

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

variable {V X : Type} [Inhabited V] [DecidableEq V]

/-! ### ResolveRoots -/

/-- ResolveRoots only makes branches `dirty`. -/
structure Mk (s t : St V X) : Prop where
  same : ∀ v, SameT (s.effs v) (t.effs v)
  deps : ∀ v, (t.effs v).deps = (s.effs v).deps
  st : ∀ v, (t.effs v).status = (s.effs v).status ∨ ((s.effs v).kind = .branch ∧ (t.effs v).status = .dirty)
  eq : t = { s with effs := t.effs }

theorem Mk.refl (s : St V X) : Mk s s := ⟨fun _ => SameT.refl _, fun _ => rfl, fun _ => Or.inl rfl, rfl⟩

theorem Mk.trans {a b c : St V X} (h1 : Mk a b) (h2 : Mk b c) : Mk a c where
  same v := { toSameS := (h1.same v).toSameS.trans (h2.same v).toSameS, kids := (h2.same v).kids.trans (h1.same v).kids,
              cnt := (h2.same v).cnt.trans (h1.same v).cnt, dead := (h2.same v).dead.trans (h1.same v).dead }
  deps v := (h2.deps v).trans (h1.deps v)
  st v := by
    rcases h2.st v with h | h
    · rcases h1.st v with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨h'.1, h.trans h'.2⟩
    · exact Or.inr ⟨(h1.same v).kind.symm.trans h.1, h.2⟩
  eq := by rw [h2.eq, h1.eq]

theorem Mk.next {s t : St V X} (h : Mk s t) : t.next = s.next := by rw [h.eq]

theorem Mk.wf {s t : St V X} (h : Mk s t) (w : WF s) : WF t := w.congr h.next h.same (fun v _ => Or.inl (h.deps v))

theorem Mk.live {s t : St V X} (h : Mk s t) {v : Nat} : Live t v ↔ Live s v := by
  unfold Live; rw [h.next, (h.same v).dead]

theorem Mk.anc {s t : St V X} (h : Mk s t) {a v : Nat} : Anc t a v ↔ Anc s a v := by
  constructor
  · intro ha
    induction ha with
    | refl => exact .refl
    | step hp _ ih => exact .step ((h.same _).parent.symm.trans hp) ih
  · intro ha
    induction ha with
    | refl => exact .refl
    | step hp _ ih => exact .step ((h.same _).parent.trans hp) ih

theorem Mk.skip {s t : St V X} (h : Mk s t) (v : Nat) : isSkip t v = isSkip s v :=
  isSkip_congr (by rw [h.eq]) (h.same v).kind (h.same v).parent (h.same v).key

theorem Mk.nc {s t : St V X} (h : Mk s t) {v : Nat} (hn : nc s v) : nc t v := by
  intro hk
  have hk' := (h.same v).kind.symm.trans hk
  rcases h.st v with x | x
  · rw [x]; exact hn hk'
  · rw [x.2]; exact fun h => nomatch h

theorem Mk.chain {s t : St V X} (h : Mk s t) {k x : Nat} (hc : Chain s k x) : Chain t k x :=
  ⟨h.anc.mpr hc.1, fun b h1 h2 => h.nc (hc.2 b (h.anc.mp h1) (h.anc.mp h2))⟩

theorem Mk.hid {s t : St V X} (h : Mk s t) {x : Nat} (hc : Hid s x) : Hid t x :=
  let ⟨k, a, b⟩ := hc; ⟨k, (h.skip k).trans a, h.chain b⟩

theorem markUp_spec : ∀ (a : Nat) (s : St V X), WF s → a < s.next → Mk s (markUp s a) ∧
    ∃ k, Anc s k a ∧ (k = 0 ∨ (k ≠ a ∧ (s.effs k).kind = .branch ∧ (s.effs k).status ≠ .clean)) ∧
      (∀ b, Anc s k b → Anc s b a → b ≠ a → nc (markUp s a) b) ∧
      ∀ b, ((markUp s a).effs b).status ≠ (s.effs b).status → Anc s k b ∧ Anc s b a ∧ b ≠ a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro s w ha
    rw [markUp_eq]
    cases hp : (s.effs a).parent with
    | none =>
      have h0 := w.root a ha hp
      subst h0
      refine ⟨Mk.refl s, 0, .refl, Or.inl rfl, fun b h1 h2 hne => ?_, fun b h => absurd rfl h⟩
      have := h2.le w ha
      exact absurd (by omega) hne
    | some p =>
      have hpa := (w.par a ha p hp).1
      dsimp only
      rw [dite_eq_left hpa]
      have up : ∀ {b}, Anc s b a → b ≠ a → Anc s b p := by
        intro b h hne
        cases h with
        | refl => exact absurd rfl hne
        | step hq h => rw [hp] at hq; obtain rfl := Option.some.inj hq; exact h
      have ltp : ∀ {b}, Anc s b p → b ≠ a := by
        intro b h; have := h.le w (by omega); omega
      split
      · rename_i hk
        split
        · -- the branch becomes `dirty`
          rename_i hc
          have m1 : Mk s (s.up p (fun x => { x with status := .dirty })) := by
            constructor
            · intro v
              by_cases h : v = p
              · subst h; rw [up_self]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
              · rw [up_other _ h]; exact SameT.refl _
            · intro v
              by_cases h : v = p
              · subst h; rw [up_self]
              · rw [up_other _ h]
            · intro v
              by_cases h : v = p
              · subst h; rw [up_self]; exact Or.inr ⟨hk, rfl⟩
              · rw [up_other _ h]; exact Or.inl rfl
            · rfl
          have hps : p < s.next := by omega
          obtain ⟨m2, k, h1, h2, h3, h4⟩ := ih p hpa _ (m1.wf w) hps
          have h1 := m1.anc.mp h1
          have ncp : nc (markUp (s.up p (fun x => { x with status := .dirty })) p) p := by
            intro _
            rcases m2.st p with h | h
            · rw [h, up_self]; exact fun h => nomatch h
            · rw [h.2]; exact fun h => nomatch h
          refine ⟨m1.trans m2, k, .step hp h1, ?_, fun b h5 h6 h7 => ?_, fun b h5 => ?_⟩
          · rcases h2 with h2 | ⟨h2, h2', h2''⟩
            · exact Or.inl h2
            · rw [up_other _ h2] at h2' h2''
              exact Or.inr ⟨ltp h1, h2', h2''⟩
          · by_cases hbp : b = p
            · subst hbp; exact ncp
            · exact h3 b (m1.anc.mpr h5) (m1.anc.mpr (up h6 h7)) hbp
          · by_cases hbp : b = p
            · subst hbp; exact ⟨h1, .step hp .refl, by omega⟩
            · have := h4 b (by rw [up_other _ hbp]; exact h5)
              have h6 := m1.anc.mp this.2.1
              exact ⟨m1.anc.mp this.1, .step hp h6, ltp h6⟩
        · rename_i hc
          refine ⟨Mk.refl s, p, .step hp .refl, Or.inr ⟨by omega, hk, hc⟩, fun b h1 h2 h3 => ?_, fun b h => absurd rfl h⟩
          have h2 := up h2 h3
          have := h1.le w (Nat.lt_of_le_of_lt (h2.le w (by omega)) (by omega))
          have := h2.le w (by omega)
          have : b = p := by omega
          subst this; exact fun _ => hc
      · rename_i hk
        obtain ⟨m2, k, h1, h2, h3, h4⟩ := ih p hpa s w (by omega)
        refine ⟨m2, k, .step hp h1, ?_, fun b h5 h6 h7 => ?_, fun b h5 => ?_⟩
        · exact h2.imp id (fun h => ⟨ltp h1, h.2⟩)
        · by_cases hbp : b = p
          · subst hbp; exact fun h => absurd ((m2.same b).kind.symm.trans h) hk
          · exact h3 b h5 (up h6 h7) hbp
        · obtain ⟨x, y, _⟩ := h4 b h5
          exact ⟨x, .step hp y, ltp y⟩

/-- Every branch that is not `clean` can be reached from the root, or is below a skipped branch. -/
def Jn (s : St V X) : Prop := ∀ b, Live s b → (s.effs b).kind = .branch → (s.effs b).status ≠ .clean → Chain s 0 b ∨ Hid s b

/-- Every branch that is not `clean` is below a skipped branch: the state between the rounds. -/
def Jh (s : St V X) : Prop := ∀ b, Live s b → (s.effs b).kind = .branch → (s.effs b).status ≠ .clean → Hid s b

theorem Anc.of {s t : St V X} (h : t.effs = s.effs) {a v : Nat} (ha : Anc s a v) : Anc t a v := by
  induction ha with
  | refl => exact .refl
  | step hp _ ih => exact .step (by rw [h]; exact hp) ih

theorem Hid.of {s t : St V X} (h : t.effs = s.effs) (h' : t.acts = s.acts) {v : Nat} (hh : Hid s v) : Hid t v := by
  obtain ⟨k, a, b, c⟩ := hh
  refine ⟨k, (by unfold isSkip at a ⊢; rw [h, h']; exact a), b.of h, fun d hd hc hk => ?_⟩
  rw [h] at hk ⊢
  exact c d (hd.of h.symm) (hc.of h.symm) hk

theorem Jh.of {s t : St V X} (h : t.effs = s.effs) (h' : t.acts = s.acts) (hn : t.next = s.next) (j : Jh s) : Jh t := by
  intro b hb hk hc
  unfold Live at hb
  rw [h] at hk hc hb; rw [hn] at hb
  exact (j b hb hk hc).of h h'

theorem markUp_jn {s : St V X} (w : WF s) (j : Jn s) {a : Nat} (ha : Live s a) (hn : nc s a) :
    Mk s (markUp s a) ∧ Jn (markUp s a) ∧ (Chain (markUp s a) 0 a ∨ Hid (markUp s a) a) := by
  obtain ⟨m, k, h1, h2, h3, h4⟩ := markUp_spec a s w ha.1
  have ck : ∀ b, Anc s k b → Anc s b a → Chain (markUp s a) k b := by
    intro b h5 h6
    refine ⟨m.anc.mpr h5, fun d h7 h8 => ?_⟩
    have h7 := m.anc.mp h7
    have h8 := m.anc.mp h8
    by_cases hd : d = a
    · subst hd; exact m.nc hn
    · exact h3 d h7 (h8.trans h6) hd
  have lk := h1.live w ha
  have tk : ∀ b, Chain (markUp s a) k b → Chain (markUp s a) 0 b ∨ Hid (markUp s a) b := by
    intro b hc
    rcases h2 with h2 | ⟨_, h2, h2'⟩
    · subst h2; exact Or.inl hc
    · rcases j k lk h2 h2' with h | ⟨q, h, h'⟩
      · exact Or.inl ((m.chain h).trans hc)
      · exact Or.inr ⟨q, (m.skip q).trans h, (m.chain h').trans hc⟩
  refine ⟨m, fun b hb hk hc => ?_, tk a (ck a h1 .refl)⟩
  by_cases hs : ((markUp s a).effs b).status = (s.effs b).status
  · rw [hs] at hc
    exact (j b (m.live.mp hb) ((m.same b).kind.symm.trans hk) hc).imp m.chain m.hid
  · obtain ⟨x, y, _⟩ := h4 b hs
    exact tk b (ck b x y)

/-- **ResolveRoots marks the way to every scheduled effect** (sec-resolveroots). -/
theorem resolve_fold : ∀ (l : List Nat) (s : St V X), WF s → Jn s → (∀ e ∈ l, e < s.next ∧ (s.effs e).kind ≠ .branch) →
    let t := l.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e) s
    Mk s t ∧ Jn t ∧ ∀ e ∈ l, Live s e → (s.effs e).status ≠ .clean → Chain t 0 e ∨ Hid t e
  | [], s, _, j, _ => ⟨Mk.refl s, j, fun _ h => nomatch h⟩
  | a :: l, s, w, j, hl => by
    dsimp only
    rw [List.foldl_cons]
    have ha := hl a List.mem_cons_self
    have step : ∀ s', Mk s s' → Jn s' → (Live s a → (s.effs a).status ≠ .clean → Chain s' 0 a ∨ Hid s' a) →
        let t := l.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e) s'
        Mk s t ∧ Jn t ∧ ∀ e ∈ a :: l, Live s e → (s.effs e).status ≠ .clean → Chain t 0 e ∨ Hid t e := by
      intro s' m j' h
      obtain ⟨m2, j2, h2⟩ := resolve_fold l s' (m.wf w) j' (fun e he => by
        rw [m.next, (m.same e).kind]; exact hl e (List.mem_cons_of_mem _ he))
      refine ⟨m.trans m2, j2, fun e he hle hs => ?_⟩
      rcases List.mem_cons.mp he with he | he
      · subst he; exact (h hle hs).imp m2.chain m2.hid
      · refine h2 e he (m.live.mpr hle) ?_
        rcases m.st e with x | x
        · rw [x]; exact hs
        · exact absurd x.1 (hl e (List.mem_cons_of_mem _ he)).2
    split
    · rename_i h
      refine step s (Mk.refl s) j (fun h1 h2 => ?_)
      rw [h1.2] at h; simp [h2] at h
    · rename_i h
      have h : (s.effs a).dead = false ∧ (s.effs a).status ≠ .clean := by simpa using h
      obtain ⟨m, j', h'⟩ := markUp_jn w j ⟨ha.1, h.1⟩ (fun hk => absurd hk ha.2)
      exact step _ m j' (fun _ _ => h')

/-! ### Rounds -/

section
variable {g : XGraph V X Unit}

/-- What holds between the rounds of the traversal of a batch, apart from `Jh`. -/
structure RJ (g : XGraph V X Unit) (s : St V X) : Prop where
  wf : WF s
  pos : 0 < s.next
  ds : Inv g s.ds
  lst : Lst s
  ust : Ust s
  opn : Opn s
  acl : ∀ a ∈ s.acts, a.block < s.next
  coll : ∃ l, s.coll = some l
  upds : ∃ l, s.upds = some l
  comm : s.comm = false
  dfr : s.dfr = none
  eag : s.eag = none
  sc : s.sched ≠ [] → s.coll = some []

/-- What holds between the rounds of the traversal of a batch. -/
structure RI (g : XGraph V X Unit) (s : St V X) : Prop extends RJ g s where
  jh : Jh s

theorem ti_root {s : St V X} (w : WF s) (h : 0 < s.next) : TI [0] s := by
  refine ⟨w, fun x hx => ?_, List.pairwise_singleton _ _, fun x hx p hp hne => ?_⟩
  · rw [List.mem_singleton] at hx; subst hx; exact h
  · rw [List.mem_singleton] at hx; subst hx
    have := hp.le w h
    exact absurd (by omega) hne

theorem resolve_spec {s : St V X} (h : RI g s) : Mk { s with sched := [] } (resolve s) ∧ Jn (resolve s) ∧
    ∀ e ∈ s.sched, Live s e → (s.effs e).status ≠ .clean → Chain (resolve s) 0 e ∨ Hid (resolve s) e :=
  resolve_fold s.sched { s with sched := [] } (h.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl))
    (fun b hb hk hs => Or.inr (by refine Hid.of ?_ ?_ (h.jh b hb hk hs) <;> rfl)) (fun e he => h.lst e (Or.inl he))

theorem resolve_mk {s : St V X} (h : RJ g s) : Mk { s with sched := [] } (resolve s) := by
  have : ∀ (l : List Nat) (s' : St V X), WF s' → (∀ e ∈ l, e < s'.next) →
      Mk s' (l.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e) s') := by
    intro l
    induction l with
    | nil => exact fun s' _ _ => Mk.refl s'
    | cons a l ih =>
      intro s' w hl
      rw [List.foldl_cons]
      split
      · exact ih s' w (fun e he => hl e (List.mem_cons_of_mem _ he))
      · have m := (markUp_spec a s' w (hl a List.mem_cons_self)).1
        exact m.trans (ih _ (m.wf w) (fun e he => by rw [m.next]; exact hl e (List.mem_cons_of_mem _ he)))
  exact this s.sched { s with sched := [] } (h.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl))
    (fun e he => (h.lst e (Or.inl he)).1)

/-- The configuration at the end of the traversal of a round. -/
def rtrav (g : XGraph V X Unit) (n : Nat) (s : St V X) : List Nat × St V X := trav g n ([0], resolve s)

/-- The visits of a round. -/
def rtrace (g : XGraph V X Unit) (n : Nat) (s : St V X) : List (Nat × St V X) := trace g n ([0], resolve s)

theorem rtrav_go (hg : g.Acyclic) (n : Nat) {s : St V X} (h : RJ g s) : TI [0] (resolve s) ∧
    Go g (Vd g n ([0], resolve s)) (resolve s) (rtrav g n s).2 := by
  have m := resolve_mk h
  have i : TI [0] (resolve s) := ti_root (m.wf (h.wf.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl)))
    (by rw [m.next]; exact h.pos)
  exact ⟨i, trav_go hg n _ _ i⟩

theorem resolve_eq {s : St V X} (h : RJ g s) : resolve s = { s with sched := [], effs := (resolve s).effs } :=
  (resolve_mk h).eq

/-- After a round whose traversal is complete, the branches that are not `clean` are those below a skipped branch. -/
theorem rtrav_jh (hg : g.Acyclic) (n : Nat) {s : St V X} (h : RI g s) (hw : (rtrav g n s).1 = []) : Jh (rtrav g n s).2 := by
  obtain ⟨i, _⟩ := rtrav_go hg n h.toRJ
  have jn := (resolve_spec h).2.1
  have := (trav_ind hg (P := fun w s => ∀ b, Live s b → (s.effs b).kind = .branch → (s.effs b).status ≠ .clean → Rch w s b)
    (Q := fun _ _ => True) (fun e w s ks t hi hp hv b hb hk hc => ?_) (fun _ _ _ _ _ => trivial) n [0] (resolve s) i
    (fun b hb hk hc => (jn b hb hk hc).elim (fun h => Or.inr (Or.inl ⟨0, List.mem_singleton_self _, h⟩)) (fun h => Or.inr (Or.inr h)))).2.1
  · intro b hb hk hc
    rcases this b hb hk hc with h | ⟨k, h, _⟩ | h
    · exact absurd (h.symm.trans hb.2) (by decide)
    · have hw : (trav g n ([0], resolve s)).1 = [] := hw
      rw [hw] at h; exact nomatch h
    · exact h
  · have fr := hv.go.1
    by_cases hbs : b < s.next
    · have hk' := (fr.stat b hbs).kind.symm.trans hk
      have hc' : (s.effs b).status ≠ .clean := fun h => hc (fr.brc b hbs hk' h)
      refine hv.rch hi.wf hbs (hp b (live_mono fr hbs hb) hk' hc') ?_
      by_cases hbe : b = e
      · subst hbe
        rcases hv.ks with ⟨_, _, _, _, h⟩ | ⟨_, hts, h⟩
        · exact absurd (h hk') hc
        · subst hts
          rcases h with h | ⟨_, h | h⟩
          · rw [hb.2] at h; exact absurd h (by decide)
          · exact absurd h hc
          · exact Or.inr h
      · exact Or.inl hbe
    · exact absurd ((fr.new b (by omega) hb.1).1 hk) hc

theorem round_eq (n : Nat) (s : St V X) : round g n s =
    if (rtrav g n s).2.sched.isEmpty then { (rtrav g n s).2 with stuck := (rtrav g n s).2.stuck || !(rtrav g n s).1.isEmpty }
    else { (rtrav g n s).2 with
      stuck := (rtrav g n s).2.stuck || !(rtrav g n s).1.isEmpty
      sched := (rtrav g n s).2.sched ++ (rtrav g n s).2.coll.getD []
      coll := some [] } := rfl

/-- A round keeps the invariant. -/
theorem round_rj (hg : g.Acyclic) (n : Nat) {s : St V X} (h : RJ g s) : RJ g (round g n s) := by
  obtain ⟨_, fr, wt⟩ := rtrav_go hg n h
  have e := resolve_eq h
  have hl : Lst (resolve s) := by
    refine Lst.step (s := s) (by rw [e]; exact Nat.le_refl _) (fun v _ => ((resolve_mk h).same v).kind) (fun v hv => Or.inl ?_) h.lst
    rw [e] at hv
    rcases hv with hv | hv
    · exact nomatch hv
    · exact Or.inr hv
  have hc : ∃ l, (rtrav g n s).2.coll = some l := by
    obtain ⟨l, x⟩ := fr.coll; obtain ⟨l', y⟩ := h.coll; rw [e] at x; dsimp only at x; rw [y] at x; exact ⟨_, x⟩
  have hu : ∃ l, (rtrav g n s).2.upds = some l := by
    obtain ⟨l, x⟩ := fr.upds; obtain ⟨l', y⟩ := h.upds; rw [e] at x; dsimp only at x; rw [y] at x; exact ⟨_, x⟩
  have ho : Opn (rtrav g n s).2 := fr.bop.2 (by
    rw [e]; intro x; exact h.opn (x.imp id (fun x => absurd rfl x)))
  have hlt := fr.lst hl
  have hus : Ust (rtrav g n s).2 := fr.ust (by rw [e]; exact h.ust)
  have hac := fr.acl (by rw [e]; exact h.acl)
  have hd := (fr.ds (by rw [e]; exact h.ds)).1
  have hp : 0 < (rtrav g n s).2.next := Nat.lt_of_lt_of_le (by rw [e]; exact h.pos) fr.next
  have hcm : (rtrav g n s).2.comm = false := fr.comm.trans (by rw [e]; exact h.comm)
  have hdf : (rtrav g n s).2.dfr = none := fr.dfr.trans (by rw [e]; exact h.dfr)
  have heg : (rtrav g n s).2.eag = none := fr.eag.1 (by rw [e]; exact h.eag)
  rw [round_eq]
  split
  · rename_i hs
    exact ⟨wt.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), hp, hd, hlt, hus, ho, hac, hc, hu, hcm, hdf, heg,
      fun h => absurd (List.isEmpty_iff.mp hs) h⟩
  · rename_i hs
    have hs' : (rtrav g n s).2.sched ≠ [] := fun h => hs (List.isEmpty_iff.mpr h)
    refine ⟨wt.congr rfl (fun _ => SameT.refl _) (fun _ _ => Or.inl rfl), hp, hd, ?_, hus, fun _ => ho (Or.inr hs'), hac,
      ⟨_, rfl⟩, hu, hcm, hdf, heg, fun _ => rfl⟩
    refine Lst.step (s := (rtrav g n s).2) (Nat.le_refl _) (fun _ _ => rfl) (fun v hv => Or.inl ?_) hlt
    rcases hv with hv | hv | hv | hv
    · exact (List.mem_append.mp hv).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact nomatch hv

/-- The states in which the rounds of the traversal of a batch start. -/
def starts (g : XGraph V X Unit) (n : Nat) : Nat → St V X → List (St V X)
  | 0, _ => []
  | m + 1, s => if s.sched.isEmpty then [] else s :: starts g n m (round g n s)

theorem round_stuck (n : Nat) (s : St V X) : (round g n s).stuck = ((rtrav g n s).2.stuck || !(rtrav g n s).1.isEmpty) := by
  rw [round_eq]; split <;> rfl

theorem round_ri (hg : g.Acyclic) (n : Nat) {s : St V X} (h : RI g s) (hw : (rtrav g n s).1 = []) : RI g (round g n s) :=
  { round_rj hg n h.toRJ with
    jh := by
      have := rtrav_jh hg n h hw
      rw [round_eq]
      split
      · refine Jh.of ?_ ?_ ?_ this <;> rfl
      · refine Jh.of ?_ ?_ ?_ this <;> rfl }

theorem rounds_stuck (hg : g.Acyclic) (n : Nat) : ∀ (m : Nat) (s : St V X), RJ g s → s.stuck = true →
    (rounds g n m s).stuck = true
  | 0, s, _, h => by unfold rounds; rw [h]; rfl
  | m + 1, s, i, h => by
    unfold rounds
    split
    · exact h
    · refine rounds_stuck hg n m _ (round_rj hg n i) ?_
      rw [round_stuck, (rtrav_go hg n i).2.1.stuck, resolve_eq i]
      show (s.stuck || _) = true
      rw [h]; rfl

/-- Induction over the rounds of a batch, when no loop runs out of fuel: a property that every complete round keeps
  holds at the end; what every round gives holds for each round. -/
theorem rounds_ind (hg : g.Acyclic) (n : Nat) {P : St V X → Prop}
    (hstep : ∀ s, RI g s → s.sched ≠ [] → (rtrav g n s).1 = [] → P s → P (round g n s)) : ∀ (m : Nat) (s : St V X), RI g s → P s →
    (rounds g n m s).stuck = false → RI g (rounds g n m s) ∧ (rounds g n m s).sched = [] ∧ P (rounds g n m s) ∧
      s.stuck = false ∧
      ∀ r ∈ starts g n m s, RI g r ∧ P r ∧ r.sched ≠ [] ∧ (rtrav g n r).1 = [] := by
  intro m
  induction m with
  | zero =>
    intro s i p h
    unfold rounds at h
    have h := Bool.or_eq_false_iff.mp h
    have hs : s.sched = [] := by have := h.2; simpa using this
    have e : rounds g n 0 s = s := by
      have : (s.stuck || !s.sched.isEmpty) = s.stuck := by rw [h.1, hs]; rfl
      unfold rounds; rw [this]
    rw [e]; exact ⟨i, hs, p, h.1, fun _ h => nomatch h⟩
  | succ m ih =>
    intro s i p h
    unfold rounds at h ⊢
    unfold starts
    split
    · rename_i hs
      exact ⟨i, List.isEmpty_iff.mp hs, p, by rw [ite_eq_left hs] at h; exact h, fun _ h => nomatch h⟩
    · rename_i hs
      rw [ite_eq_right hs] at h
      have hs' : s.sched ≠ [] := fun h => hs (List.isEmpty_iff.mpr h)
      have hr : (round g n s).stuck = false := by
        cases hh : (round g n s).stuck with
        | false => rfl
        | true => rw [rounds_stuck hg n m _ (round_rj hg n i.toRJ) hh] at h; exact absurd h (by decide)
      rw [round_stuck, Bool.or_eq_false_iff] at hr
      have hw : (rtrav g n s).1 = [] := by have := hr.2; simpa using this
      have hstk : s.stuck = false := by
        have := (rtrav_go hg n i.toRJ).2.1.stuck
        rw [hr.1, resolve_eq i.toRJ] at this; exact this.symm
      obtain ⟨a, b, c, _, d⟩ := ih _ (round_ri hg n i hw) (hstep s i hs' hw p) h
      refine ⟨a, b, c, hstk, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with hr | hr
      · subst hr; exact ⟨i, p, hs', hw⟩
      · exact d r hr

/-- **A round visits every effect that is scheduled**: an effect that is scheduled, or below a branch that was skipped
  so far, is visited before its status can change to `clean`, or it is destroyed before its turn, or it is below a
  skipped branch until the end of the round. -/
theorem round_visit (hg : g.Acyclic) (n : Nat) {s : St V X} (i : RI g s) (hw : (rtrav g n s).1 = []) {v : Nat}
    (hv : v < s.next) (h : v ∈ s.sched ∨ Hid s v ∨ (s.effs v).dead = true)
    (hs : (s.effs v).status ≠ .clean) {P : St V X → Prop}
    (hP : ∀ {E s t}, WF s → Fr g E s t → ¬ E v → v < s.next → P s → P t) (hp : P (resolve s)) :
    (∃ sv, (v, sv) ∈ rtrace g n s ∧ Live sv v ∧ (sv.effs v).status ≠ .clean ∧ (sv.effs v).kind = (s.effs v).kind ∧ P sv) ∨
      ((rtrav g n s).2.effs v).dead = true ∨ Hid (rtrav g n s).2 v := by
  obtain ⟨ti, _⟩ := rtrav_go hg n i.toRJ
  obtain ⟨m, _, hr⟩ := resolve_spec i
  have hst : ((resolve s).effs v).status ≠ .clean := by
    rcases m.st v with h | h
    · rw [h]; exact hs
    · rw [h.2]; exact fun h => nomatch h
  have hv' : v < (resolve s).next := by rw [m.next]; exact hv
  have r : Rch [0] (resolve s) v := by
    by_cases hd : (s.effs v).dead = true
    · exact Or.inl ((m.same v).dead.trans hd)
    · have hl : Live s v := ⟨hv, by simpa using hd⟩
      rcases h with h | h | h
      · exact (hr v h hl hs).elim (fun h => Or.inr (Or.inl ⟨0, List.mem_singleton_self _, h⟩)) (fun h => Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (m.hid (by refine Hid.of ?_ ?_ h <;> rfl)))
      · exact absurd h hd
  rcases trav_rch hg (P := fun t => (t.effs v).status ≠ .clean ∧ P t) (x := v)
      (fun w fr he hx hp => ⟨fr.ncl v hx he hp.1, hP w fr he hx hp.2⟩) n [0] (resolve s) ti hv' r ⟨hst, hp⟩ with h | h
  · obtain ⟨sv, a, b, _, c, d⟩ := h
    exact Or.inl ⟨sv, a, b, c, ((trace_stat hg ti a).2.2.2 v hv').1.kind.trans (m.same v).kind, d⟩
  · rcases h with h | ⟨k, h, _⟩ | h
    · exact Or.inr (Or.inl h)
    · have hw : (trav g n ([0], resolve s)).1 = [] := hw
      rw [hw] at h; exact nomatch h
    · exact Or.inr (Or.inr h)

end

end SvelteReactivity.Pkg07Reactivity07
