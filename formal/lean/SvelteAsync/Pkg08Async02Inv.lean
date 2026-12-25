/-
  Annex D.9 (SvelteAsync), work package 08-async-02: the invariants of the machine.

  `ungate A crt` only changes the gates, so every lemma of the extended machine applies to each
  operation. `Mid` holds between an operation and the validation that follows it, `Post` after the
  validation; both relate the ledger to the state: every run that has started has its start in the
  ledger, every recorded outcome its settlement, a settled evaluation is never pending again, and
  the settlement of every gate of an expression precedes the first start of the expression.
-/
import SvelteAsync.Pkg08Async02Count

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## A program without the gates of the created expressions -/

theorem anc_ungate {A : App V} (crt : List Nat) {U B : Nat} (h : AncU A U B) : AncU (ungate A crt) U B := by
  induction h with
  | refl => exact .refl _
  | up hB _ ih => exact .up hB ih

theorem anc_of_ungate {A : App V} (crt : List Nat) {U B : Nat} (h : AncU (ungate A crt) U B) : AncU A U B := by
  induction h with
  | refl => exact .refl _
  | up hB _ ih => exact .up hB ih

theorem tmpl_ungate {A : App V} (crt : List Nat) : ∀ (ts : List (Tok V)) (stk : List (Nat × Nat)),
    A.TmplOK stk ts → (ungate A crt).TmplOK stk ts
  | [], _, _ => trivial
  | .tag _ :: ts, stk, h =>
    ⟨KProg.reads_mono (fun _ hk k he => ⟨(hk k he).1, anc_ungate crt (hk k he).2⟩) h.1, tmpl_ungate crt ts stk h.2⟩
  | .aexp _ :: ts, stk, h => ⟨h.1, h.2.1, h.2.2.1, tmpl_ungate crt ts stk h.2.2.2⟩
  | .openE _ :: ts, _, h => tmpl_ungate crt ts _ h
  | .closeE :: ts, _, h => tmpl_ungate crt ts _ h
  | .openB _ :: ts, _, h => ⟨h.1, h.2.1, h.2.2.1, tmpl_ungate crt ts _ h.2.2.2⟩
  | .closeB :: ts, _, h => tmpl_ungate crt ts _ h

theorem mem_gate_ungate {A : App V} {crt : List Nat} {j g : Nat} (h : g ∈ (ungate A crt).gate j) :
    j ∉ crt ∧ g ∈ A.gate j := by
  simp only [ungate] at h
  split at h
  · cases h
  · exact ⟨‹_›, h⟩

/-- The program without the gates of the created expressions is well-formed. -/
theorem wf_ungate {A : App V} (hA : A.WF) (crt : List Nat) : (ungate A crt).WF where
  rpar_lt := hA.rpar_lt
  rpar_unit := hA.rpar_unit
  root := hA.root
  pb_unit := hA.pb_unit
  reads := fun j => KProg.reads_mono (fun _ hk k he => ⟨(hk k he).1, anc_ungate crt (hk k he).2⟩) (hA.reads j)
  gate := fun j g hg => ⟨(hA.gate j g (mem_gate_ungate hg).2).1, anc_ungate crt (hA.gate j g (mem_gate_ungate hg).2).2⟩
  tmpl := tmpl_ungate crt _ _ hA.tmpl

section
variable [DecidableEq V] [Inhabited V]

theorem base_ungate {A : App V} {st : St V} (crt : List Nat) (h : Base A st) : Base (ungate A crt) st :=
  ⟨h.clock, h.ids, h.fresh, h.act, h.runs, h.nd, h.hact, h.hruns, h.hnd, h.shownWF, h.coh, h.revTop, h.revU, h.revNd,
    h.abortSig⟩

theorem base_of_ungate {A : App V} {st : St V} (crt : List Nat) (h : Base (ungate A crt) st) : Base A st :=
  ⟨h.clock, h.ids, h.fresh, h.act, h.runs, h.nd, h.hact, h.hruns, h.hnd, h.shownWF, h.coh, h.revTop, h.revU, h.revNd,
    h.abortSig⟩

theorem valid_of_ungate {A : App V} {st : St V} (crt : List Nat) (h : Valid (ungate A crt) st) : Valid A st := h
theorem valid_ungate {A : App V} {st : St V} (crt : List Nat) (h : Valid A st) : Valid (ungate A crt) st := h

/-! ## Runs and identities through an operation -/

/-- A run after a validation is a run from before it, or a new run, without an outcome and with an
  identity that was not given before (sec-createasyncexpression step 2). -/
theorem cur_revalAll_new {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (I : AInv st) {x : Run V}
    (hx : Cur (revalAll A st) x) : Cur st x ∨ (x.out = none ∧ ¬ Fresh st x.rid) := by
  rcases hx with ⟨b', hb', hx⟩ | hx
  · rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rcases (rb_of h I hb).runs x hx with h1 | ⟨h1, h2, _, _⟩
    · exact .inl (.inl ⟨b, hb, h1⟩)
    · rcases (revalB_spec A hA st h.shownWF b (h.runs b hb) (h.nd b hb)).runs x hx with h1' | ⟨_, _, h3, _⟩
      · exact .inl (.inl ⟨b, hb, h1'⟩)
      · refine .inr ⟨h3, fun hf => ?_⟩
        have := (hf.2 (by rw [h1]; exact Nat.ne_of_gt (h.fresh b hb).1)).2 b hb h1.symm
        omega
  · rw [revalAll_held] at hx
    rcases (rh_of h I).runs x hx with h1 | ⟨h1, h2, _, _⟩
    · exact .inl (.inr h1)
    · rcases (revalH_fold A hA st A.nA (st.held, st.hseq, []) h.hruns h.hnd).runs x hx with h1' | ⟨_, _, h3, _⟩
      · exact .inl (.inr h1')
      · refine .inr ⟨h3, fun hf => ?_⟩
        have := hf.1 h1
        omega

theorem fresh_revalAll {A : App V} {st : St V} (h : Base A st) (I : AInv st) {x : Rid} (hx : Fresh st x) :
    Fresh (revalAll A st) x := by
  refine ⟨fun h0 => Nat.lt_of_lt_of_le (hx.1 h0) (rh_of h I).seq, fun h0 => ⟨(hx.2 h0).1, fun b' hb' hid => ?_⟩⟩
  rw [revalAll_bs] at hb'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  have R := rb_of h I hb
  exact Nat.lt_of_lt_of_le ((hx.2 h0).2 b hb ((revalB_idx A st b).symm.trans hid)) R.nseq

theorem fresh_sub {st st' : St V} (hseq : st'.hseq = st.hseq) (hclk : st'.clock = st.clock)
    (hn : ∀ b' ∈ st'.bs, ∃ x ∈ st.bs, x.id = b'.id ∧ x.nseq = b'.nseq) {x : Rid} (hx : Fresh st x) : Fresh st' x := by
  refine ⟨fun h0 => hseq ▸ hx.1 h0, fun h0 => ⟨hclk ▸ (hx.2 h0).1, fun b' hb' hid => ?_⟩⟩
  obtain ⟨y, hy, hyi, hyn⟩ := hn b' hb'
  rw [← hyn]
  exact (hx.2 h0).2 y hy (hyi.trans hid)

/-- An operation of settlement creates no run and gives no identity again. -/
theorem advOp_sub {A : App V} {st st' : St V} {evs : List (LEv V)} (he : advOp A st = some (st', evs)) :
    (∀ x, Cur st' x → Cur st x) ∧ ∀ x, Fresh st x → Fresh st' x := by
  rcases advOp_cases he with ⟨a, c, ha, hc, hlt, rfl, rfl⟩ | ⟨c, hc, hr, _, rfl, rfl⟩ | ⟨U, hU, rfl, rfl⟩
  · refine ⟨fun x hx => ?_, fun x hx => fresh_sub (st := st) (st' := mergeSt A st a c) rfl rfl (fun b' hb' => mergeSt_ids ha hb') hx⟩
    rcases hx with ⟨b', hb', hx⟩ | hx
    · obtain ⟨_, y, hy, hxy, _⟩ := mergeSt_origin ha hc hb' hx
      exact .inl ⟨y, hy, hxy⟩
    · exact .inr hx
  · refine ⟨fun x hx => ?_, fun x hx => fresh_sub (st := st) (st' := commitB st c) rfl rfl
      (fun b' hb' => ⟨b', (List.mem_filter.1 hb').1, rfl, rfl⟩) hx⟩
    rcases hx with ⟨b', hb', hx⟩ | hx
    · exact .inl ⟨b', (List.mem_filter.1 hb').1, hx⟩
    · exact .inr hx
  · refine ⟨fun x hx => ?_, fun x hx => fresh_sub (st := st) (st' := revealB A st U) rfl rfl
      (fun b' hb' => ⟨b', hb', rfl, rfl⟩) hx⟩
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (List.mem_filter.1 hx).1

/-! ## The events of a validation -/

theorem mem_dropEv {r : Run V} {e : LEv V} (h : e ∈ dropEv r) : ∃ x q p cu, e = .drop x q p cu := by
  unfold dropEv at h
  split at h
  · cases h
  · simp only [List.mem_singleton] at h
    exact ⟨_, _, _, _, h⟩

theorem mem_startEv {r : Run V} {e : LEv V} (h : e ∈ startEv r) : r.blk = false ∧ e = .start r.rid r.req false := by
  unfold startEv at h
  split at h
  · cases h
  · rename_i hb
    simp only [List.mem_singleton] at h
    exact ⟨by simpa using hb, h⟩

theorem startEv_mem {r : Run V} (hb : r.blk = false) : .start r.rid r.req false ∈ startEv r := by
  simp [startEv, hb]

/-- An event is not a settlement: validation and settlement of batches settle no promise. -/
def LEv.noSettle : LEv V → Prop
  | .settle _ _ _ _ => False
  | _ => True

theorem noSettle_dropEv {r : Run V} {e : LEv V} (h : e ∈ dropEv r) : e.noSettle := by
  obtain ⟨_, _, _, _, rfl⟩ := mem_dropEv h; trivial

theorem noSettle_startEv {r : Run V} {e : LEv V} (h : e ∈ startEv r) : e.noSettle := by
  obtain ⟨_, rfl⟩ := mem_startEv h; trivial

/-- What the events of the validation of expression `j` in a batch are, and that a new run that has
  started has its event (sec-createasyncexpression step 2). -/
theorem jEv_spec (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) :
    (∀ e ∈ jEv A st s sOwn b j, e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr = j ∧ A.pb j ∈ st.rev) ∧
    ∀ x ∈ (revalJ A st s sOwn b j).1.runs, x ∈ b.runs ∨ (x.blk = false → .start x.rid x.req false ∈ jEv A st s sOwn b j) := by
  have hd : ∀ (r : Run V), ∀ e ∈ dropEv r, e.noSettle ∧ ∀ r' q cu, e = .start r' q cu → cu = false ∧ r'.expr = j ∧ A.pb j ∈ st.rev := by
    intro r e he
    obtain ⟨_, _, _, _, rfl⟩ := mem_dropEv he
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  unfold revalJ jEv
  by_cases hact : A.pb j ∈ st.rev
  · have hs : ∀ e ∈ startEv (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩),
        e.noSettle ∧ ∀ r' q cu, e = .start r' q cu → cu = false ∧ r'.expr = j ∧ A.pb j ∈ st.rev := by
      intro e he
      obtain ⟨_, rfl⟩ := mem_startEv he
      refine ⟨trivial, fun r' q cu h => ?_⟩
      cases h
      exact ⟨rfl, by rw [mkRun_rid], hact⟩
    rw [ite_eq_left hact, ite_eq_left hact]
    cases hr : ownRun b.runs j with
    | some r =>
      simp only
      split
      · exact ⟨hd r, fun x hx => .inl (List.mem_filter.1 hx).1⟩
      · split
        · exact ⟨by simp, fun x hx => .inl hx⟩
        · split
          · rw [List.append_nil]
            exact ⟨hd r, fun x hx => .inl (List.mem_filter.1 hx).1⟩
          · refine ⟨fun e he => ?_, fun x hx => ?_⟩
            · rcases List.mem_append.1 he with he | he
              · exact hd r e he
              · exact hs e he
            · simp only [addRun, dropJ, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact .inl (List.mem_filter.1 hx).1
              · exact .inr (fun hb => List.mem_append_right _ (startEv_mem hb))
    | none =>
      simp only
      split
      · exact ⟨by simp, fun x hx => .inl hx⟩
      · refine ⟨hs, fun x hx => ?_⟩
        simp only [addRun, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact .inl hx
        · exact .inr startEv_mem
  · rw [ite_eq_right hact, ite_eq_right hact]
    exact ⟨by simp, fun x hx => .inl hx⟩

theorem bEv_spec (A : App V) (st : St V) (b : Batch V) :
    (∀ e ∈ (bEv A st b).2, e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < A.nA ∧ A.pb r.expr ∈ st.rev) ∧
    ∀ x ∈ (revalB A st b).1.runs, x ∈ b.runs ∨ (x.blk = false → .start x.rid x.req false ∈ (bEv A st b).2) := by
  have hrev : (revalB A st b).1 = (bEv A st b).1 := (bEv_fst A st b A.nA).symm
  rw [hrev]
  unfold bEv
  suffices hgen : ∀ n p, p = (List.range n).foldl
      (fun (acc : Batch V × List (LEv V)) j => ((revalJ A st (view A st b) (ownView A st b) acc.1 j).1,
        acc.2 ++ jEv A st (view A st b) (ownView A st b) acc.1 j)) (b, []) →
      (∀ e ∈ p.2, e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < n ∧ A.pb r.expr ∈ st.rev) ∧
      ∀ x ∈ p.1.runs, x ∈ b.runs ∨ (x.blk = false → .start x.rid x.req false ∈ p.2) from hgen A.nA _ rfl
  intro n
  induction n with
  | zero => rintro p rfl; exact ⟨by simp, fun x hx => .inl hx⟩
  | succ n ih =>
    intro p' hp'
    rw [List.range_succ, List.foldl_append] at hp'
    simp only [List.foldl] at hp'
    generalize hp0 : (List.range n).foldl _ (b, []) = p at hp'
    subst hp'
    have ih := ih p hp0.symm
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨g1, g2⟩ := jEv_spec A st (view A st b) (ownView A st b) p.1 n
    refine ⟨fun e he => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · refine ⟨(h1 e he).1, fun r q cu hh => ?_⟩
        obtain ⟨a1, a2, a3⟩ := (h1 e he).2 r q cu hh
        exact ⟨a1, by omega, a3⟩
      · refine ⟨(g1 e he).1, fun r q cu hh => ?_⟩
        obtain ⟨a1, a2, a3⟩ := (g1 e he).2 r q cu hh
        exact ⟨a1, by omega, by rw [a2]; exact a3⟩
    · rcases g2 x hx with hx | hx
      · rcases h2 x hx with hx | hx
        · exact .inl hx
        · exact .inr (fun hb => List.mem_append_left _ (hx hb))
      · exact .inr (fun hb => List.mem_append_right _ (hx hb))

/-- The gates of `j` have a value in content that does not show yet: they have a committed value or
  a settled held run (sec-runscriptsteps step 3). -/
def GateV (st : St V) (g : Nat) : Prop :=
  (∃ s, st.shown g = some s) ∨ ∃ x ∈ st.held, x.rid.expr = g ∧ x.out.isSome = true

theorem mkHeld_started {A : App V} {po : Key → Option V} {rid : Rid} (h : (mkHeld A po rid).blk = false) :
    gateOk A po rid.expr = true := by
  unfold mkHeld at h
  split at h
  · assumption
  · cases h

/-- The events of the validation of content that does not show yet (sec-createboundarycontent
  step 5): an expression starts only when its gates have values, and a new held run that has
  started has its event. -/
theorem hEv_spec (A : App V) (hA : A.WF) {st : St V} (h : Base A st) :
    (∀ e ∈ (hEv A st).2, e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < A.nA ∧
      (∀ g ∈ A.gate r.expr, GateV st g) ∧ ∃ x ∈ (revalH A st).1, x.rid = r ∧ x.blk = false) ∧
    ∀ x ∈ (revalH A st).1, x ∈ st.held ∨ (x.blk = false → .start x.rid x.req false ∈ (hEv A st).2) := by
  have hrev : (revalH A st) = (hEv A st).1 := (hEv_fst A st A.nA).symm
  rw [hrev]
  unfold hEv
  suffices hgen : ∀ n p, p = (List.range n).foldl
      (fun (acc : (List (Run V) × Nat × List Ev) × List (LEv V)) j => (revalHJ A st acc.1 j, acc.2 ++ hjEv A st acc.1 j))
        ((st.held, st.hseq, []), []) →
      (∀ e ∈ p.2, e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < n ∧
        (∀ g ∈ A.gate r.expr, GateV st g) ∧ ∃ x ∈ p.1.1, x.rid = r ∧ x.blk = false) ∧
      ∀ x ∈ p.1.1, x ∈ st.held ∨ (x.blk = false → .start x.rid x.req false ∈ p.2) from hgen A.nA _ rfl
  intro n
  induction n with
  | zero => rintro p rfl; exact ⟨by simp, fun x hx => .inl hx⟩
  | succ n ih =>
    intro p' hp'
    have hsp := revalH_fold A hA st n (st.held, st.hseq, []) h.hruns h.hnd
    rw [← hEv_fst A st n] at hsp
    rw [List.range_succ, List.foldl_append] at hp'
    simp only [List.foldl] at hp'
    generalize hp0 : (List.range n).foldl _ ((st.held, st.hseq, []), []) = p at hp' hsp
    subst hp'
    have ih := ih p hp0.symm
    obtain ⟨h1, h2⟩ := ih
    -- the new held run
    have hgate : ∀ hb : (mkHeld A (hO A st p.1.1) ⟨0, n, p.1.2.1⟩).blk = false, ∀ g ∈ A.gate n, GateV st g := by
      intro hb g hg
      have hgo := mkHeld_started hb
      simp only [gateOk, List.all_eq_true] at hgo
      have hv := hgo g hg
      simp only [hO] at hv
      split at hv
      · left
        cases hs : st.shown g with
        | none => rw [hs] at hv; cases hv
        | some s => exact ⟨s, rfl⟩
      · right
        cases hr : ownRun p.1.1 g with
        | none => rw [hr] at hv; cases hv
        | some r =>
          rw [hr] at hv
          simp only at hv
          have ⟨hm, he⟩ := ownRun_mem hr
          rcases hsp.runs r hm with h' | ⟨_, _, h3, _⟩
          · exact ⟨r, h', he, hv⟩
          · rw [h3] at hv; cases hv
    have hkeep : ∀ r : Rid, r.expr < n → (∃ x ∈ p.1.1, x.rid = r ∧ x.blk = false) →
        ∃ x ∈ p.1.1.filter (fun x => decide (x.rid.expr ≠ n)), x.rid = r ∧ x.blk = false := by
      rintro r hr ⟨x, hx, rfl, hb⟩
      exact ⟨x, List.mem_filter.2 ⟨hx, by simp; omega⟩, rfl, hb⟩
    -- the step
    unfold revalHJ hjEv
    by_cases hact : A.pb n ∈ st.rev
    · simp only [hact, ↓reduceIte, List.append_nil]
      refine ⟨fun e he => ⟨(h1 e he).1, fun r q cu hh => ?_⟩, h2⟩
      obtain ⟨a1, a2, a3, a4⟩ := (h1 e he).2 r q cu hh
      exact ⟨a1, by omega, a3, a4⟩
    · simp only [hact, ↓reduceIte]
      have hold : ∀ e ∈ p.2, ∀ l : List (Run V), (∀ x ∈ p.1.1.filter (fun x => decide (x.rid.expr ≠ n)), x ∈ l) →
          e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < n + 1 ∧
          (∀ g ∈ A.gate r.expr, GateV st g) ∧ ∃ x ∈ l, x.rid = r ∧ x.blk = false := by
        intro e he l hl
        refine ⟨(h1 e he).1, fun r q cu hh => ?_⟩
        obtain ⟨a1, a2, a3, a4⟩ := (h1 e he).2 r q cu hh
        obtain ⟨x, hx, hx'⟩ := hkeep r a2 a4
        exact ⟨a1, by omega, a3, x, hl x hx, hx'⟩
      have hnew : ∀ e ∈ startEv (mkHeld A (hO A st p.1.1) ⟨0, n, p.1.2.1⟩), ∀ l : List (Run V),
          mkHeld A (hO A st p.1.1) ⟨0, n, p.1.2.1⟩ ∈ l →
          e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < n + 1 ∧
          (∀ g ∈ A.gate r.expr, GateV st g) ∧ ∃ x ∈ l, x.rid = r ∧ x.blk = false := by
        intro e he l hl
        obtain ⟨hb, rfl⟩ := mem_startEv he
        refine ⟨trivial, fun r q cu hh => ?_⟩
        cases hh
        rw [mkHeld_rid]
        exact ⟨rfl, Nat.lt_succ_self n, hgate hb, _, hl, mkHeld_rid _ _ _, hb⟩
      cases hr : ownRun p.1.1 n with
      | some r =>
        simp only
        split
        · refine ⟨fun e he => ?_, fun x hx => ?_⟩
          · rw [List.append_nil] at he
            exact hold e he _ (fun x hx => (List.mem_filter.1 hx).1)
          · rw [List.append_nil]; exact h2 x hx
        · refine ⟨fun e he => ?_, fun x hx => ?_⟩
          · rcases List.mem_append.1 he with he | he
            · exact hold e he _ (fun x hx => List.mem_append_left _ hx)
            · rcases List.mem_append.1 he with he | he
              · obtain ⟨_, _, _, _, rfl⟩ := mem_dropEv he
                exact ⟨trivial, fun _ _ _ hh => by cases hh⟩
              · exact hnew e he _ (by simp)
          · simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · rcases h2 x (List.mem_filter.1 hx).1 with h' | h'
              · exact .inl h'
              · exact .inr (fun hb => List.mem_append_left _ (h' hb))
            · exact .inr (fun hb => List.mem_append_right _ (List.mem_append_right _ (startEv_mem hb)))
      | none =>
        simp only
        refine ⟨fun e he => ?_, fun x hx => ?_⟩
        · rcases List.mem_append.1 he with he | he
          · exact hold e he _ (fun x hx => List.mem_append_left _ (List.mem_filter.1 hx).1)
          · exact hnew e he _ (by simp)
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · rcases h2 x hx with h' | h'
            · exact .inl h'
            · exact .inr (fun hb => List.mem_append_left _ (h' hb))
          · exact .inr (fun hb => List.mem_append_right _ (startEv_mem hb))

/-- The events of a validation: starts of expressions of units that show their content, or of
  expressions whose gates have values; and every new run that has started has its event. -/
theorem allEv_spec (A : App V) (hA : A.WF) {st : St V} (h : Base A st) :
    (∀ e ∈ allEv A st, e.noSettle ∧ ∀ r q cu, e = .start r q cu → cu = false ∧ r.expr < A.nA ∧
      (A.pb r.expr ∈ st.rev ∨ ((∀ g ∈ A.gate r.expr, GateV st g) ∧
        ∃ x ∈ (revalAll A st).held, x.rid = r ∧ x.blk = false))) ∧
    ∀ x, Cur (revalAll A st) x → Cur st x ∨ (x.blk = false → .start x.rid x.req false ∈ allEv A st) := by
  obtain ⟨h1, h2⟩ := hEv_spec A hA h
  unfold allEv
  refine ⟨fun e he => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hl
      refine ⟨((bEv_spec A st b).1 e he).1, fun r q cu hh => ?_⟩
      obtain ⟨a1, a2, a3⟩ := ((bEv_spec A st b).1 e he).2 r q cu hh
      exact ⟨a1, a2, .inl a3⟩
    · refine ⟨(h1 e he).1, fun r q cu hh => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := (h1 e he).2 r q cu hh
      exact ⟨a1, a2, .inr ⟨a3, a4⟩⟩
  · rcases hx with ⟨b', hb', hx⟩ | hx
    · rw [revalAll_bs] at hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      rcases (bEv_spec A st b).2 x hx with hx | hx
      · exact .inl (.inl ⟨b, hb, hx⟩)
      · exact .inr (fun hbl => List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hb, hx hbl⟩))
    · rcases h2 x hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr (fun hbl => List.mem_append_right _ (hx hbl))

/-! ## The order of the ledger -/

/-- The ledger contains the settlement of a run of expression `g` (sec-settlerun). -/
def Settled (l : List (LEv V)) (g : Nat) : Prop := ∃ r q v, .settle r q v false ∈ l ∧ r.expr = g

theorem Settled.mono {l l' : List (LEv V)} {g : Nat} (h : Settled l g) (hs : ∀ e ∈ l, e ∈ l') : Settled l' g := by
  obtain ⟨r, q, v, hm, he⟩ := h
  exact ⟨r, q, v, hs _ hm, he⟩

/-- Every start of an evaluation comes after the settlement of every gate of its expression
  (async.script.sequential). -/
def Seq (A : App V) (l : List (LEv V)) : Prop :=
  ∀ l1 l2 r q cu, l = l1 ++ .start r q cu :: l2 → ∀ g ∈ A.gate r.expr, Settled l1 g

theorem seq_append {A : App V} {l new : List (LEv V)} (h : Seq A l)
    (hn : ∀ r q cu, .start r q cu ∈ new → ∀ g ∈ A.gate r.expr, Settled l g) : Seq A (l ++ new) := by
  intro l1 l2 r q cu he g hg
  rcases List.append_eq_append_iff.1 he with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · refine (hn r q cu ?_ g hg).mono (fun e he => by rw [h1]; exact List.mem_append_left _ he)
    rw [h2]; simp
  · cases a with
    | nil =>
      simp only [List.append_nil] at h1
      subst h1
      refine hn r q cu ?_ g hg
      simp only [List.nil_append] at h2
      rw [← h2]; simp
    | cons x a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact h l1 a r q cu h1 g hg

/-! ## The invariants -/

/-- The invariant between an operation and the validation that follows it, for a relation `F` that
  records the outcomes of the evaluations (`F r q v`: evaluation `r`, with request `q`, fulfilled
  with `v`). -/
structure Mid (A : App V) (F : Rid → V → V → Prop) (c : Core V) : Prop where
  base : Base A c.st
  ids : AInv c.st
  si : Conn.SI c.st
  doneHist : ∀ w ∈ c.st.done, w ∈ c.st.hist
  val : ∀ r, Cur c.st r → ∀ v, r.out = some v → F r.rid r.req v
  shown : ∀ j s, c.st.shown j = some s → F s.rid s.req s.val
  led : ∀ r q v, F r q v → .settle r q v false ∈ c.led
  done : ∀ r q v, .settle r q v false ∈ c.led → Fresh c.st r ∧ ∀ x, Cur c.st x → x.rid = r → x.out.isSome = true
  uniq : ∀ r q v q' v', .settle r q v false ∈ c.led → .settle r q' v' false ∈ c.led → q = q' ∧ v = v'
  started : ∀ r, Cur c.st r → r.blk = false → .start r.rid r.req false ∈ c.led
  seq : Seq A c.led
  crtLt : ∀ j ∈ c.crt, j < A.nA ∧ ∃ r q, .start r q false ∈ c.led ∧ r.expr = j
  startCrt : ∀ r q cu, .start r q cu ∈ c.led → r.expr ∈ c.crt
  revCrt : ∀ j < A.nA, A.pb j ∈ c.st.rev → j ∈ c.crt

/-- The invariant after a validation. -/
structure Post (A : App V) (F : Rid → V → V → Prop) (c : Core V) : Prop extends Mid A F c where
  valid : Valid A c.st
  validH : ValidH (ungate A c.crt) c.st

theorem Mid.gates {A : App V} {F : Rid → V → V → Prop} {c : Core V} (M : Mid A F c) {j : Nat} (hj : j ∈ c.crt) :
    ∀ g ∈ A.gate j, Settled c.led g := by
  intro g hg
  obtain ⟨_, r, q, hr, rfl⟩ := M.crtLt j hj
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hr
  exact (M.seq l1 l2 r q false hl g hg).mono (fun e he => by rw [hl]; exact List.mem_append_left _ he)

theorem Mid.gateV {A : App V} {F : Rid → V → V → Prop} {c : Core V} (M : Mid A F c) {g : Nat} (h : GateV c.st g) :
    Settled c.led g := by
  rcases h with ⟨s, hs⟩ | ⟨x, hx, rfl, ho⟩
  · exact ⟨s.rid, s.req, s.val, M.led _ _ _ (M.shown g s hs), (M.base.shownWF g s hs).2.1⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ho
    exact ⟨x.rid, x.req, v, M.led _ _ _ (M.val x (.inr hx) v hv), rfl⟩

theorem mem_crtUpd {A : App V} {crt : List Nat} {st : St V} {j : Nat} :
    j ∈ crtUpd A crt st ↔ j < A.nA ∧ (j ∈ crt ∨ startedIn st.held j = true) := by
  simp [crtUpd]

/-- Removing the gates of the expressions whose held run has started keeps the content that does not
  show yet valid: a run that has started does not wait for its gates. -/
theorem validH_crtUpd {A : App V} {crt : List Nat} {st : St V} (h : Base A st) (hH : ValidH (ungate A crt) st) :
    ValidH (ungate A (crtUpd A crt st)) st := by
  intro j hj hact
  obtain ⟨r, hr, hok⟩ := hH j hj hact
  refine ⟨r, hr, ?_⟩
  have ⟨hm, he⟩ := ownRun_mem hr
  cases hb : r.blk
  · simp only [okHeld, hb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact hok
  · simp only [okHeld, hb, ↓reduceIte] at hok ⊢
    rw [he] at hok ⊢
    have : (ungate A (crtUpd A crt st)).gate j = (ungate A crt).gate j := by
      simp only [ungate]
      by_cases hc : j ∈ crt
      · have : j ∈ crtUpd A crt st := mem_crtUpd.2 ⟨hj, .inl hc⟩
        simp [hc, this]
      · have : j ∉ crtUpd A crt st := by
          intro hc'
          rcases (mem_crtUpd.1 hc').2 with h' | h'
          · exact hc h'
          · simp only [startedIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
              Bool.not_true] at h'
            obtain ⟨x, hx, hxe, hxb⟩ := h'
            have hox := ownRun_of_nodup h.hnd hx
            rw [hxe, hr] at hox
            obtain rfl := Option.some.inj hox
            rw [hb] at hxb; cases hxb
        simp [hc, this]
    unfold gateOk at hok ⊢
    rw [this]
    exact hok

theorem revalAll_rev (A : App V) (st : St V) : (revalAll A st).rev = st.rev := rfl
theorem revalAll_shown (A : App V) (st : St V) : (revalAll A st).shown = st.shown := rfl

/-- Validation establishes the invariant (sec-async-batch-view, sec-createboundarycontent step 5,
  async.script.sequential). -/
theorem mid_reval {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} {c : Core V} (M : Mid A F c) :
    Post A F (c.reval A) := by
  have hA' := wf_ungate hA c.crt
  have hB := base_ungate c.crt M.base
  obtain ⟨hV, hH⟩ := revalAll_valid _ hA' _ hB
  have hB' := revalAll_base _ hA' _ hB
  obtain ⟨hev, hst⟩ := allEv_spec _ hA' hB
  have hgates : ∀ r q cu, .start r q cu ∈ allEv (ungate A c.crt) c.st → ∀ g ∈ A.gate r.expr, Settled c.led g := by
    intro r q cu he g hg
    obtain ⟨_, hlt, h'⟩ := (hev _ he).2 r q cu rfl
    rcases h' with hp | ⟨hgv, _⟩
    · exact M.gates (M.revCrt _ hlt hp) g hg
    · by_cases hc : r.expr ∈ c.crt
      · exact M.gates hc g hg
      · exact M.gateV (hgv g (by simp [ungate, hc, hg]))
  have hstep : ∀ e ∈ c.led, e ∈ c.led ++ allEv (ungate A c.crt) c.st := fun e he => List.mem_append_left _ he
  have hsettle : ∀ r q v, .settle r q v false ∈ c.led ++ allEv (ungate A c.crt) c.st → .settle r q v false ∈ c.led := by
    intro r q v he
    rcases List.mem_append.1 he with he | he
    · exact he
    · exact ((hev _ he).1).elim
  have hstarted : ∀ r, Cur (revalAll (ungate A c.crt) c.st) r → r.blk = false →
      .start r.rid r.req false ∈ c.led ++ allEv (ungate A c.crt) c.st := by
    intro r hr hb
    rcases hst r hr with h' | h'
    · exact hstep _ (M.started r h' hb)
    · exact List.mem_append_right _ (h' hb)
  exact {
    base := base_of_ungate _ hB'
    ids := ainv_revalAll hB M.ids
    si := Conn.si_revalAll hA' hB M.si
    doneHist := M.doneHist
    val := by
      intro r hr v hv
      rcases cur_revalAll_new hA' hB M.ids hr with h' | ⟨h', _⟩
      · exact M.val r h' v hv
      · rw [h'] at hv; cases hv
    shown := M.shown
    led := fun r q v hf => hstep _ (M.led r q v hf)
    done := by
      intro r q v he
      obtain ⟨h1, h2⟩ := M.done r q v (hsettle r q v he)
      refine ⟨fresh_revalAll hB M.ids h1, fun x hx hxr => ?_⟩
      rcases cur_revalAll_new hA' hB M.ids hx with h' | ⟨_, h'⟩
      · exact h2 x h' hxr
      · exact absurd (hxr ▸ h1) h'
    uniq := fun r q v q' v' h1 h2 => M.uniq r q v q' v' (hsettle _ _ _ h1) (hsettle _ _ _ h2)
    started := hstarted
    seq := seq_append M.seq hgates
    crtLt := by
      intro j hj
      obtain ⟨hlt, h'⟩ := mem_crtUpd.1 hj
      refine ⟨hlt, ?_⟩
      rcases h' with h' | h'
      · obtain ⟨_, r, q, hr, he⟩ := M.crtLt j h'
        exact ⟨r, q, hstep _ hr, he⟩
      · simp only [startedIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true] at h'
        obtain ⟨x, hx, hxe, hxb⟩ := h'
        exact ⟨x.rid, x.req, hstarted x (.inr hx) hxb, hxe⟩
    startCrt := by
      intro r q cu he
      rcases List.mem_append.1 he with he | he
      · have := M.startCrt r q cu he
        exact mem_crtUpd.2 ⟨(M.crtLt _ this).1, .inl this⟩
      · obtain ⟨_, hlt, h'⟩ := (hev _ he).2 r q cu rfl
        refine mem_crtUpd.2 ⟨hlt, ?_⟩
        rcases h' with hp | ⟨_, x, hx, rfl, hb⟩
        · exact .inl (M.revCrt _ hlt hp)
        · right
          simp only [startedIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
            Bool.not_true]
          exact ⟨x, hx, rfl, hb⟩
    revCrt := fun j hj hp => mem_crtUpd.2 ⟨hj, .inl (M.revCrt j hj hp)⟩
    valid := hV
    validH := validH_crtUpd (base_of_ungate _ hB') hH }

/-! ## Operations of settlement -/

theorem mergeEv_spec {a c : Batch V} {e : LEv V} (he : e ∈ mergeEv a c) : ∃ x q p cu, e = .drop x q p cu := by
  obtain ⟨l, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hl
  exact mem_dropEv he

theorem advOp_evs {A : App V} {st st' : St V} {evs : List (LEv V)} (he : advOp A st = some (st', evs)) :
    ∀ e ∈ evs, ∃ x q p cu, e = .drop x q p cu := by
  rcases advOp_cases he with ⟨a, c, ha, hc, hlt, rfl, rfl⟩ | ⟨c, hc, hr, _, rfl, rfl⟩ | ⟨U, hU, rfl, rfl⟩
  · exact fun e he => mergeEv_spec he
  · simp
  · simp

/-- What an operation of settlement does to the committed values: each is a committed value from
  before, or the outcome of a run of the state (sec-commitbatch step 6, sec-createboundarycontent
  step 5). -/
theorem advOp_shown {A : App V} {st st' : St V} {evs : List (LEv V)} (he : advOp A st = some (st', evs)) (j : Nat)
    (s : Shown V) (hs : st'.shown j = some s) :
    st.shown j = some s ∨ ∃ r, Cur st r ∧ r.out = some s.val ∧ r.rid = s.rid ∧ r.req = s.req := by
  rcases advOp_cases he with ⟨a, c, ha, hc, hlt, rfl, rfl⟩ | ⟨c, hc, hr, _, rfl, rfl⟩ | ⟨U, hU, rfl, rfl⟩
  · exact .inl hs
  · simp only [commitB, commitShown] at hs
    split at hs
    · rename_i r hr
      split at hs
      · rename_i v hv
        cases hs
        exact .inr ⟨r, .inl ⟨c, hc, (ownRun_mem hr).1⟩, hv, rfl, rfl⟩
      · exact .inl hs
    · exact .inl hs
  · simp only [revealB, revealShown] at hs
    split at hs
    · split at hs
      · rename_i r hr
        split at hs
        · rename_i v hv
          cases hs
          exact .inr ⟨r, .inr (ownRun_mem hr).1, hv, rfl, rfl⟩
        · exact .inl hs
      · exact .inl hs
    · exact .inl hs

/-- An operation of settlement keeps the invariants of the state (sec-commitbatch,
  sec-mergebatch, sec-createboundarycontent). -/
theorem advOp_state {A : App V} (hA : A.WF) {crt : List Nat} {st st' : St V} {evs : List (LEv V)} (h : Base A st)
    (I : AInv st) (hS : Conn.SI st) (hV : Valid A st) (hH : ValidH (ungate A crt) st)
    (he : advOp A st = some (st', evs)) : Base A st' ∧ AInv st' ∧ Conn.SI st' := by
  rcases advOp_cases he with ⟨a, c, ha, hc, hlt, rfl, rfl⟩ | ⟨c, hc, hr, hf, rfl, rfl⟩ | ⟨U, hU, rfl, rfl⟩
  · obtain ⟨hlt', hint⟩ := Conn.earlier_spec hlt
    exact ⟨mergeSt_base A st a c h ha hc, ainv_mergeSt h I ha hc (Nat.ne_of_lt hlt'),
      Conn.si_mergeSt A h hS ha hc (Nat.ne_of_lt hlt') hint⟩
  · exact ⟨commitB_base A st c h hV hc hr hf, ainv_commitB I hc, Conn.si_commitB h hS hc⟩
  · exact ⟨base_of_ungate crt (revealB_base (ungate A crt) (wf_ungate hA crt) st U (base_ungate crt h) hH hU),
      ainv_revealB h I U, Conn.si_revealB A hS U⟩

/-- An operation of settlement keeps the invariant (sec-commitbatch, sec-mergebatch,
  sec-createboundarycontent). -/
theorem post_advOp {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} {c : Core V} (M : Post A F c) {st' : St V}
    {evs : List (LEv V)} (he : advOp A c.st = some (st', evs)) : Mid A F ⟨st', c.crt, c.led ++ evs⟩ := by
  obtain ⟨hB, hI, hS⟩ := advOp_state hA M.base M.ids M.si M.valid M.validH he
  obtain ⟨hsub, hfr⟩ := advOp_sub he
  have hev := advOp_evs he
  have hstep : ∀ e ∈ c.led, e ∈ c.led ++ evs := fun e he => List.mem_append_left _ he
  exact {
    base := hB
    ids := hI
    si := hS
    doneHist := by
      intro w hw
      rcases advOp_cases he with ⟨_, _, _, _, _, rfl, _⟩ | ⟨b, hb, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
      · exact M.doneHist w hw
      · rcases List.mem_append.1 hw with hw | hw
        · exact M.si.wsHist b hb w hw
        · exact M.doneHist w hw
      · exact M.doneHist w hw
    val := fun r hr v hv => M.val r (hsub r hr) v hv
    shown := by
      intro j s hs
      rcases advOp_shown he j s hs with h' | ⟨r, hr, ho, h1, h2⟩
      · exact M.shown j s h'
      · rw [← h1, ← h2]; exact M.val r hr _ ho
    led := fun r q v hf => hstep _ (M.led r q v hf)
    done := by
      intro r q v h'
      rcases List.mem_append.1 h' with h' | h'
      · obtain ⟨h1, h2⟩ := M.done r q v h'
        exact ⟨hfr r h1, fun x hx => h2 x (hsub x hx)⟩
      · obtain ⟨_, _, _, _, hh⟩ := hev _ h'
        cases hh
    uniq := by
      have hs : ∀ r q v, .settle r q v false ∈ c.led ++ evs → .settle r q v false ∈ c.led := by
        intro r q v h'
        rcases List.mem_append.1 h' with h' | h'
        · exact h'
        · obtain ⟨_, _, _, _, hh⟩ := hev _ h'
          cases hh
      exact fun r q v q' v' h1 h2 => M.uniq r q v q' v' (hs _ _ _ h1) (hs _ _ _ h2)
    started := fun r hr hb => hstep _ (M.started r (hsub r hr) hb)
    seq := by
      refine seq_append M.seq (fun r q cu h' => ?_)
      obtain ⟨_, _, _, _, hh⟩ := hev _ h'
      cases hh
    crtLt := by
      intro j hj
      obtain ⟨h1, r, q, hr, h2⟩ := M.crtLt j hj
      exact ⟨h1, r, q, hstep _ hr, h2⟩
    startCrt := by
      intro r q cu h'
      rcases List.mem_append.1 h' with h' | h'
      · exact M.startCrt r q cu h'
      · obtain ⟨_, _, _, _, hh⟩ := hev _ h'
        cases hh
    revCrt := by
      intro j hj hp
      rcases advOp_cases he with ⟨a, c', _, _, _, rfl, _⟩ | ⟨c', _, _, _, rfl, _⟩ | ⟨U, hU, rfl, _⟩
      · exact M.revCrt j hj hp
      · exact M.revCrt j hj hp
      · simp only [revealB, List.mem_cons] at hp
        rcases hp with hp | hp
        · obtain ⟨_, _, _, _, hall⟩ := readyB_spec hU
          obtain ⟨r, hr, ho⟩ := hall j hj hp
          have ⟨hm, hre⟩ := ownRun_mem hr
          have hb := (M.base.hruns r hm).not_blk ho
          rw [← hre]
          exact M.startCrt _ _ _ (M.started r (.inr hm) hb)
        · exact M.revCrt j hj hp }

theorem advOp_none {A : App V} {st : St V} (he : advOp A st = none) : NoReady A st :=
  advance_none (by rw [advance_advOp, he]; rfl)

theorem measure_ungate (A : App V) (crt : List Nat) (st : St V) : measure (ungate A crt) st = measure A st := rfl

theorem advOp_measure {A : App V} {st st' : St V} {evs : List (LEv V)} (he : advOp A st = some (st', evs)) :
    measure A st' < measure A st := by
  rcases advOp_cases he with ⟨a, c, _, hc, _, rfl, _⟩ | ⟨c, hc, _, _, rfl, _⟩ | ⟨U, hU, rfl, _⟩
  · exact measure_mergeSt A st a hc
  · exact measure_commitB A st hc
  · exact measure_revealB A st hU

theorem reval_measure (A : App V) (c : Core V) : measure A (c.reval A).st = measure A c.st :=
  measure_revalAll (ungate A c.crt) c.st

/-- Settlement keeps the invariant and ends with nothing left to do (sec-settlerun step 5). -/
theorem post_stab {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} : ∀ (n : Nat) (c : Core V), Post A F c →
    measure A c.st ≤ n → Post A F (c.stab A n) ∧ NoReady A (c.stab A n).st
  | 0, c, M, hm => ⟨M, noReady_of_measure_zero (Nat.le_zero.1 hm)⟩
  | n + 1, c, M, hm => by
    simp only [Core.stab]
    cases he : advOp A c.st with
    | none => exact ⟨M, advOp_none he⟩
    | some p =>
      obtain ⟨st', evs⟩ := p
      have M' := mid_reval hA (post_advOp hA M he)
      have hlt := advOp_measure he
      refine post_stab hA n _ M' ?_
      rw [reval_measure]
      simp only
      omega

theorem post_settle {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} {c : Core V} (M : Mid A F c) :
    Post A F (c.settle A) ∧ NoReady A (c.settle A).st :=
  post_stab hA _ _ (mid_reval hA M) (Nat.le_refl _)

/-! ## The count through settlement -/

/-- The difference between the counter of boundary `B` and the number of its pending runs. -/
def gap (A : App V) (B : Nat) (c : Core V) : Int := net A B c.led - cnt A B (runsOf c.st)

theorem gap_reval {A : App V} (hA : A.WF) (B : Nat) {c : Core V} (h : Base A c.st) :
    gap A B (c.reval A) = gap A B c := by
  have h1 := cnt_revalAll (ungate A c.crt) B (wf_ungate hA c.crt) (base_ungate c.crt h)
  have h1 : cnt A B (runsOf (revalAll (ungate A c.crt) c.st)) =
      cnt A B (runsOf c.st) + net A B (allEv (ungate A c.crt) c.st) := by
    have hn : ∀ l : List (LEv V), net (ungate A c.crt) B l = net A B l := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih => simp only [net, ih]; rfl
    rw [← hn]; exact h1
  simp only [gap, Core.reval, net_append, h1]
  omega

theorem gap_stab {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} (B : Nat) : ∀ (n : Nat) (c : Core V), Post A F c →
    gap A B (c.stab A n) = gap A B c
  | 0, _, _ => rfl
  | n + 1, c, M => by
    simp only [Core.stab]
    cases he : advOp A c.st with
    | none => rfl
    | some p =>
      obtain ⟨st', evs⟩ := p
      have M1 := post_advOp hA M he
      simp only
      rw [gap_stab hA B n _ (mid_reval hA M1), gap_reval hA B M1.base]
      simp only [gap, net_append, cnt_advOp A B M.base he]
      omega

theorem gap_settle {A : App V} (hA : A.WF) {F : Rid → V → V → Prop} (B : Nat) {c : Core V} (M : Mid A F c) :
    gap A B (c.settle A) = gap A B c := by
  unfold Core.settle
  rw [gap_stab hA B _ _ (mid_reval hA M), gap_reval hA B M.base]

end

end SvelteAsync.Full.Pkg08Async02
