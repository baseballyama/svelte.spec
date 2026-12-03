/-
  Annex D.9 (SvelteAsync), the extended model: lemmas on programs over keys, on the current run of
  an expression, and what validation establishes (sec-annex-d-async-full-invariants).
-/
import SvelteAsync.FullMachine

namespace SvelteAsync.Full

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Programs over keys -/

namespace KProg

/-- The dependencies that a run records have, in the oracle it ran with, the values it read
  (sec-async-dependency-tracking). -/
theorem run_deps {po : Key → Option V} : ∀ {p : KProg V} {d : List (Key × V)} {v : V},
    p.run po = some (d, v) → ∀ q ∈ d, po q.1 = some q.2
  | .pure _, d, v, h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp
  | .read k c, d, v, h => by
    unfold run at h
    cases hk : po k with
    | none => simp [hk] at h
    | some x =>
      cases hr : run po (c x) with
      | none => simp [hk, hr] at h
      | some p =>
        obtain ⟨d', v'⟩ := p
        simp only [hk, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hk
        · exact run_deps hr q hq

/-- A run gives the same result in every oracle that gives the values it read
  (sec-async-dependency-tracking). -/
theorem run_cons {po po' : Key → Option V} : ∀ {p : KProg V} {d : List (Key × V)} {v : V},
    p.run po = some (d, v) → (∀ q ∈ d, po' q.1 = some q.2) → p.run po' = some (d, v)
  | .pure _, d, v, h, _ => by simpa [run] using h
  | .read k c, d, v, h, h' => by
    unfold run at h ⊢
    cases hk : po k with
    | none => simp [hk] at h
    | some x =>
      cases hr : run po (c x) with
      | none => simp [hk, hr] at h
      | some p =>
        obtain ⟨d', v'⟩ := p
        simp only [hk, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hk' : po' k = some x := h' (k, x) (by simp)
        have := run_cons hr (fun q hq => h' q (by simp [hq]))
        simp [hk', this]

theorem reads_mono {P Q : Key → Prop} (hPQ : ∀ k, P k → Q k) : ∀ {p : KProg V}, p.Reads P → p.Reads Q
  | .pure _, _ => trivial
  | .read _ c, h => ⟨hPQ _ h.1, fun x => reads_mono hPQ (p := c x) (h.2 x)⟩

/-- The keys that a run read satisfy every property of the keys the program can read. -/
theorem run_reads {P : Key → Prop} {po : Key → Option V} : ∀ {p : KProg V} {d : List (Key × V)} {v : V},
    p.Reads P → p.run po = some (d, v) → ∀ q ∈ d, P q.1
  | .pure _, d, v, _, h => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp
  | .read k c, d, v, hR, h => by
    unfold run at h
    cases hk : po k with
    | none => simp [hk] at h
    | some x =>
      cases hr : run po (c x) with
      | none => simp [hk, hr] at h
      | some p =>
        obtain ⟨d', v'⟩ := p
        simp only [hk, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hR.1
        · exact run_reads (hR.2 x) hr q hq

/-- A blocked program read a key that has no value (sec-async-derived: it waits for a pending
  async signal). -/
theorem run_none {P : Key → Prop} {po : Key → Option V} : ∀ {p : KProg V},
    p.Reads P → p.run po = none → ∃ k, P k ∧ po k = none
  | .pure _, _, h => by simp [run] at h
  | .read k c, hR, h => by
    unfold run at h
    cases hk : po k with
    | none => exact ⟨k, hR.1, hk⟩
    | some x =>
      cases hr : run po (c x) with
      | none => exact run_none (hR.2 x) hr
      | some p => obtain ⟨d', v'⟩ := p; simp [hk, hr] at h

/-- A blocked program stops at a key that it reads and that has no value (sec-async-derived). -/
theorem waitsOn_of_run_none {P : Key → Prop} {po : Key → Option V} : ∀ {p : KProg V},
    p.Reads P → p.run po = none → ∃ k, p.waitsOn po = some k ∧ P k ∧ po k = none
  | .pure _, _, h => by simp [run] at h
  | .read k c, hR, h => by
    unfold run at h
    cases hk : po k with
    | none => exact ⟨k, by simp [waitsOn, hk], hR.1, hk⟩
    | some x =>
      cases hr : run po (c x) with
      | none =>
        obtain ⟨k', hw, hP, hn⟩ := waitsOn_of_run_none (hR.2 x) hr
        exact ⟨k', by simp [waitsOn, hk, hw], hP, hn⟩
      | some p => obtain ⟨d', v'⟩ := p; simp [hk, hr] at h

/-- A program that stops at a key does not run to its end. -/
theorem run_none_of_waitsOn {po : Key → Option V} : ∀ {p : KProg V} {k : Key},
    p.waitsOn po = some k → p.run po = none
  | .pure _, _, h => by simp [waitsOn] at h
  | .read k' c, k, h => by
    unfold waitsOn at h
    unfold run
    cases hk : po k' with
    | none => rfl
    | some x =>
      rw [hk] at h
      simp only at h
      simp [run_none_of_waitsOn h]

/-- A program gives the same run in two oracles that agree on the keys it can read. -/
theorem run_congr {P : Key → Prop} {po po' : Key → Option V} (hag : ∀ k, P k → po k = po' k) :
    ∀ {p : KProg V}, p.Reads P → p.run po = p.run po'
  | .pure _, _ => rfl
  | .read k c, hR => by
    unfold run
    rw [hag k hR.1]
    cases po' k with
    | none => rfl
    | some x => simp only [run_congr hag (hR.2 x)]

/-- With a total oracle, a program runs to its evaluation. -/
theorem run_total (o : Key → V) : ∀ (p : KProg V), ∃ d, p.run (fun k => some (o k)) = some (d, p.eval o)
  | .pure v => ⟨[], rfl⟩
  | .read k c => by
    obtain ⟨d, hd⟩ := run_total o (c (o k))
    exact ⟨(k, o k) :: d, by simp [run, eval, hd]⟩

/-- A program that can read only keys with a value in `po`, the value of the total oracle `o`,
  runs to its evaluation in `o`. -/
theorem run_of_agree {P : Key → Prop} {po : Key → Option V} {o : Key → V} {p : KProg V}
    (hR : p.Reads P) (hag : ∀ k, P k → po k = some (o k)) : ∃ d, p.run po = some (d, p.eval o) := by
  obtain ⟨d, hd⟩ := run_total o p
  exact ⟨d, (run_congr (po' := fun k => some (o k)) hag hR).trans hd⟩

theorem run_total_eq {o : Key → V} {p : KProg V} {d : List (Key × V)} {v : V}
    (h : p.run (fun k => some (o k)) = some (d, v)) : v = p.eval o := by
  obtain ⟨d', hd'⟩ := run_total o p
  rw [h] at hd'
  simp only [Option.some.injEq, Prod.mk.injEq] at hd'
  exact hd'.2

end KProg

/-! ## Consistency -/

section
variable [DecidableEq V]

theorem cons_iff (po : Key → Option V) (d : List (Key × V)) :
    cons po d = true ↔ ∀ q ∈ d, po q.1 = some q.2 := by
  simp [cons, List.all_eq_true]

theorem cons_congr {P : Key → Prop} {po po' : Key → Option V} (hag : ∀ k, P k → po k = po' k)
    {d : List (Key × V)} (hd : ∀ q ∈ d, P q.1) : cons po d = cons po' d := by
  apply Bool.eq_iff_iff.2
  rw [cons_iff, cons_iff]
  constructor <;> intro h q hq
  · rw [← hag q.1 (hd q hq)]; exact h q hq
  · rw [hag q.1 (hd q hq)]; exact h q hq

theorem cons_run {po : Key → Option V} {p : KProg V} {d : List (Key × V)} {v : V}
    (h : p.run po = some (d, v)) : cons po d = true :=
  (cons_iff po d).2 (KProg.run_deps h)

end

/-! ## The current run of an expression -/

theorem ownRun_mem {rs : List (Run V)} {j : Nat} {r : Run V} (h : ownRun rs j = some r) :
    r ∈ rs ∧ r.rid.expr = j :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem ownRun_eq_none {rs : List (Run V)} {j : Nat} : ownRun rs j = none ↔ ∀ r ∈ rs, r.rid.expr ≠ j := by
  unfold ownRun
  simp [List.find?_eq_none]

theorem ownRun_filter_ne (rs : List (Run V)) {j k : Nat} (h : k ≠ j) :
    ownRun (rs.filter (fun x => decide (x.rid.expr ≠ j))) k = ownRun rs k := by
  unfold ownRun
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : x.rid.expr = k
  · subst hx; simp [h]
  · simp [hx]

theorem ownRun_filter_self (rs : List (Run V)) (j : Nat) :
    ownRun (rs.filter (fun x => decide (x.rid.expr ≠ j))) j = none := by
  rw [ownRun_eq_none]
  intro r hr
  simpa using (List.mem_filter.1 hr).2

theorem ownRun_append_none {rs : List (Run V)} {j : Nat} (h : ownRun rs j = none) (l : List (Run V)) :
    ownRun (rs ++ l) j = ownRun l j := by
  unfold ownRun at h ⊢
  rw [List.find?_append, h]
  rfl

theorem ownRun_append_some {rs : List (Run V)} {j : Nat} {r : Run V} (h : ownRun rs j = some r) (l : List (Run V)) :
    ownRun (rs ++ l) j = some r := by
  unfold ownRun at h ⊢
  rw [List.find?_append, h]
  rfl

theorem ownRun_append_ne (rs : List (Run V)) {r : Run V} {k : Nat} (h : r.rid.expr ≠ k) :
    ownRun (rs ++ [r]) k = ownRun rs k := by
  unfold ownRun
  rw [List.find?_append]
  cases hf : List.find? (fun r => decide (r.rid.expr = k)) rs with
  | some x => rfl
  | none => simp [h]

theorem ownRun_append_self {rs : List (Run V)} {r : Run V} {j : Nat} (h : ownRun rs j = none) (hr : r.rid.expr = j) :
    ownRun (rs ++ [r]) j = some r := by
  rw [ownRun_append_none h]
  simp [ownRun, hr]

theorem ownRun_of_nodup {rs : List (Run V)} (hnd : (rs.map (·.rid.expr)).Nodup) {r : Run V} (hr : r ∈ rs) :
    ownRun rs r.rid.expr = some r := by
  induction rs with
  | nil => simp at hr
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp [ownRun]
    · have hne : x.rid.expr ≠ r.rid.expr := fun he => hnd.1 ⟨r, hr, he.symm⟩
      have := ih hnd.2 hr
      simp only [ownRun, List.find?_cons] at this ⊢
      simp [hne, this]

theorem nodup_filter_map {rs : List (Run V)} (h : (rs.map (·.rid.expr)).Nodup) (p : Run V → Bool) :
    ((rs.filter p).map (·.rid.expr)).Nodup :=
  List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h

theorem nodup_filter_append {rs : List (Run V)} (h : (rs.map (·.rid.expr)).Nodup) (j : Nat) (r : Run V)
    (hr : r.rid.expr = j) :
    ((rs.filter (fun x => decide (x.rid.expr ≠ j)) ++ [r]).map (·.rid.expr)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨nodup_filter_map h _, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_filter] at ha
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := ha
  subst hb
  simpa [hr] using hx

theorem nodup_append_none {rs : List (Run V)} (h : (rs.map (·.rid.expr)).Nodup) {j : Nat} (r : Run V)
    (hn : ownRun rs j = none) (hr : r.rid.expr = j) : ((rs ++ [r]).map (·.rid.expr)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨h, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  obtain ⟨x, hx, rfl⟩ := ha
  subst hb
  rw [hr]
  exact (ownRun_eq_none.1 hn) x hx

/-! ## Well-formed runs and committed values -/

/-- A run records the request and the values its request read with some partial oracle; a
  blocked run has no outcome (sec-annex-d-async-full-invariants). -/
def RunWF (A : App V) (r : Run V) : Prop :=
  (r.blk = true → r.out = none) ∧ (r.blk = false → ∃ po, (A.req r.rid.expr).run po = some (r.deps, r.req))

/-- A committed value records the request and the values read by the run of `j` that produced it
  (sec-commitbatch, step 6). -/
def ShownWF (A : App V) (j : Nat) (c : Shown V) : Prop :=
  j < A.nA ∧ c.rid.expr = j ∧ ∃ po, (A.req j).run po = some (c.deps, c.req)

/-- The keys that expression `j` can read are signals and earlier async signals.
  (sec-async-script-steps, sec-annex-d-async-full-model) -/
def Plt (j : Nat) : Key → Prop := fun key => ∀ k, key = .asy k → k < j

theorem App.WF.lt {A : App V} (hA : A.WF) (j : Nat) : (A.req j).Reads (Plt j) :=
  KProg.reads_mono (fun _ h k hk => (h k hk).1) (hA.reads j)

theorem RunWF.deps {A : App V} (hA : A.WF) {r : Run V} (h : RunWF A r) (hb : r.blk = false) :
    ∀ q ∈ r.deps, Plt r.rid.expr q.1 := by
  obtain ⟨po, hpo⟩ := h.2 hb
  exact KProg.run_reads (hA.lt _) hpo

theorem ShownWF.deps {A : App V} (hA : A.WF) {j : Nat} {c : Shown V} (h : ShownWF A j c) :
    ∀ q ∈ c.deps, Plt j q.1 := by
  obtain ⟨_, _, po, hpo⟩ := h
  exact KProg.run_reads (hA.lt _) hpo

section
variable [DecidableEq V] [Inhabited V]

/-- A new run is valid in the oracle it was evaluated with. -/
theorem okRun_mkRun (A : App V) (po : Key → Option V) (rid : Rid) : okRun A po (mkRun A po rid) = true := by
  unfold mkRun
  cases h : (A.req rid.expr).run po with
  | none => simp [okRun, h]
  | some p =>
    obtain ⟨d, v⟩ := p
    simp only [okRun]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact cons_run h

theorem mkRun_rid (A : App V) (po : Key → Option V) (rid : Rid) : (mkRun A po rid).rid = rid := by
  unfold mkRun; split <;> rfl

theorem mkRun_out (A : App V) (po : Key → Option V) (rid : Rid) : (mkRun A po rid).out = none := by
  unfold mkRun; split <;> rfl

theorem mkRun_wf (A : App V) (po : Key → Option V) (rid : Rid) : RunWF A (mkRun A po rid) := by
  unfold mkRun
  cases h : (A.req rid.expr).run po with
  | none => exact ⟨fun _ => rfl, fun h => by simp at h⟩
  | some p => obtain ⟨d, v⟩ := p; exact ⟨fun h => by simp at h, fun _ => ⟨po, h⟩⟩

theorem okHeld_mkHeld (A : App V) (po : Key → Option V) (rid : Rid) : okHeld A po (mkHeld A po rid) = true := by
  unfold mkHeld
  by_cases hg : gateOk A po rid.expr = true
  · simp only [hg, ↓reduceIte]
    unfold mkRun
    cases h : (A.req rid.expr).run po with
    | none => simp [okHeld, h]
    | some p =>
      obtain ⟨d, v⟩ := p
      simp only [okHeld, Bool.false_eq_true, ↓reduceIte]
      exact cons_run h
  · simp [hg, okHeld]

theorem mkHeld_rid (A : App V) (po : Key → Option V) (rid : Rid) : (mkHeld A po rid).rid = rid := by
  unfold mkHeld; split
  · exact mkRun_rid A po rid
  · rfl

theorem mkHeld_out (A : App V) (po : Key → Option V) (rid : Rid) : (mkHeld A po rid).out = none := by
  unfold mkHeld; split
  · exact mkRun_out A po rid
  · rfl

theorem mkHeld_wf (A : App V) (po : Key → Option V) (rid : Rid) : RunWF A (mkHeld A po rid) := by
  unfold mkHeld; split
  · exact mkRun_wf A po rid
  · exact ⟨fun _ => rfl, fun h => by simp at h⟩

/-- Validity of a run depends only on the keys its expression can read. -/
theorem okRun_congr {A : App V} (hA : A.WF) {po po' : Key → Option V} {r : Run V} (hwf : RunWF A r)
    (hag : ∀ k, Plt r.rid.expr k → po k = po' k) : okRun A po r = okRun A po' r := by
  unfold okRun
  by_cases hb : r.blk = true
  · simp only [hb, ↓reduceIte]
    rw [KProg.run_congr hag (hA.lt _)]
  · have hb' : r.blk = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    exact cons_congr hag (hwf.deps hA hb')

theorem gateOk_congr {A : App V} (hA : A.WF) {po po' : Key → Option V} {j : Nat}
    (hag : ∀ k, Plt j k → po k = po' k) : gateOk A po j = gateOk A po' j := by
  unfold gateOk
  apply Bool.eq_iff_iff.2
  rw [List.all_eq_true, List.all_eq_true]
  have : ∀ g ∈ A.gate j, po (.asy g) = po' (.asy g) :=
    fun g hg => hag (.asy g) (fun k hk => by cases hk; exact (hA.gate j g hg).1)
  constructor <;> intro h g hg
  · rw [← this g hg]; exact h g hg
  · rw [this g hg]; exact h g hg

theorem okHeld_congr {A : App V} (hA : A.WF) {po po' : Key → Option V} {r : Run V} (hwf : RunWF A r)
    (hag : ∀ k, Plt r.rid.expr k → po k = po' k) : okHeld A po r = okHeld A po' r := by
  unfold okHeld
  by_cases hb : r.blk = true
  · simp only [hb, ↓reduceIte]
    rw [KProg.run_congr hag (hA.lt _), gateOk_congr hA hag]
  · have hb' : r.blk = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    exact cons_congr hag (hwf.deps hA hb')

/-! ## Validation of a batch -/

theorem cokJ_iff (A : App V) (st : St V) (sOwn : Nat → V) (b : Batch V) (j : Nat) :
    cokJ A st sOwn b j = true ↔ ∃ c, st.shown j = some c ∧ cons (bO A st sOwn b) c.deps = true := by
  unfold cokJ
  cases st.shown j <;> simp

/-- What validation establishes for expression `j` of batch `b` (sec-annex-d-async-full-invariants):
  if its unit shows its content, either the run of `j` in `b` is valid in the view `s` (and, if it
  is blocked, `j` depends on a change of the batch), or `b` has no run of `j` and the committed
  value of `j` read the values of the own view `sOwn`. -/
def okJ (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) : Prop :=
  A.pb j ∈ st.rev →
    match ownRun b.runs j with
    | some r => okRun A (bO A st s b) r = true ∧ (r.blk = true → cokJ A st sOwn b j = false)
    | none => cokJ A st sOwn b j = true

theorem bO_agree (A : App V) (st : St V) (s : Nat → V) {b b' : Batch V} {j : Nat}
    (h : ∀ k < j, ownRun b'.runs k = ownRun b.runs k) : ∀ key, Plt j key → bO A st s b key = bO A st s b' key := by
  intro key hk
  cases key with
  | sig x => rfl
  | asy k => simp only [bO, h k (hk k rfl)]

theorem cokJ_congr {A : App V} (hA : A.WF) {st : St V} {sOwn : Nat → V} {b b' : Batch V} {j : Nat}
    (hsh : ∀ c, st.shown j = some c → ShownWF A j c) (h : ∀ k < j, ownRun b'.runs k = ownRun b.runs k) :
    cokJ A st sOwn b' j = cokJ A st sOwn b j := by
  unfold cokJ
  cases hc : st.shown j with
  | none => rfl
  | some c => exact (cons_congr (bO_agree A st sOwn h) ((hsh c hc).deps hA)).symm

/-- Validity of expression `j` survives changes of the runs of other expressions than those it can
  read (the validation of later expressions). -/
theorem okJ_persist {A : App V} (hA : A.WF) {st : St V} {s sOwn : Nat → V} {b b' : Batch V} {j : Nat}
    (hwf : ∀ r ∈ b.runs, RunWF A r) (hsh : ∀ c, st.shown j = some c → ShownWF A j c)
    (h : ∀ k ≤ j, ownRun b'.runs k = ownRun b.runs k) (hok : okJ A st s sOwn b j) : okJ A st s sOwn b' j := by
  intro hact
  have hok := hok hact
  have hlt : ∀ k < j, ownRun b'.runs k = ownRun b.runs k := fun k hk => h k (Nat.le_of_lt hk)
  have hc := cokJ_congr (sOwn := sOwn) hA hsh hlt
  rw [h j (Nat.le_refl j)]
  cases hr : ownRun b.runs j with
  | some r =>
    rw [hr] at hok
    have ⟨hm, he⟩ := ownRun_mem hr
    simp only
    rw [← okRun_congr hA (hwf r hm) (fun k hk => bO_agree A st s hlt k (he ▸ hk)), hc]
    exact hok
  | none =>
    rw [hr] at hok
    simp only
    rw [hc]
    exact hok

/-- A new run of `j` added to a batch without a run of `j` is its current run and is valid. -/
theorem okJ_addRun {A : App V} (hA : A.WF) {st : St V} {s sOwn : Nat → V} {b bf : Batch V} {j : Nat}
    (hsh : ∀ c, st.shown j = some c → ShownWF A j c)
    (hn : ownRun bf.runs j = none) (hk : ∀ k < j, ownRun bf.runs k = ownRun b.runs k) (rid : Rid) (hrid : rid.expr = j)
    (hcok : (mkRun A (bO A st s b) rid).blk = true → cokJ A st sOwn b j = false) :
    okJ A st s sOwn (addRun bf (mkRun A (bO A st s b) rid)) j := by
  intro _
  have hnr : (mkRun A (bO A st s b) rid).rid.expr = j := by rw [mkRun_rid]; exact hrid
  have hrun : ownRun (addRun bf (mkRun A (bO A st s b) rid)).runs j = some (mkRun A (bO A st s b) rid) :=
    ownRun_append_self hn hnr
  rw [hrun]
  simp only
  have hag : ∀ k < j, ownRun (addRun bf (mkRun A (bO A st s b) rid)).runs k = ownRun b.runs k := by
    intro k hkj
    show ownRun (bf.runs ++ [_]) k = _
    rw [ownRun_append_ne _ (by omega), hk k hkj]
  refine ⟨?_, ?_⟩
  · rw [← okRun_congr hA (mkRun_wf A _ rid) (fun k hk' => bO_agree A st s hag k (hnr ▸ hk'))]
    exact okRun_mkRun A _ rid
  · intro hb
    rw [cokJ_congr hA hsh hag]
    exact hcok hb

/-- An event of validation: the abort signal of a run of an expression that calls
  `getAbortSignal()` (sec-getabortsignal). -/
def AbortEv (A : App V) (e : Ev) : Prop := ∃ r : Rid, e = .abort r ∧ A.sig r.expr = true

/-- What the validation of expression `j` in batch `b` establishes, for its result `p`
  (sec-annex-d-async-full-invariants). -/
structure JPost (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) (p : Batch V × List Ev) : Prop where
  id : p.1.id = b.id
  ids : p.1.ids = b.ids
  ws : p.1.ws = b.ws
  nseq : b.nseq ≤ p.1.nseq
  other : ∀ k, k ≠ j → ownRun p.1.runs k = ownRun b.runs k
  ok : okJ A st s sOwn p.1 j
  runs : ∀ r ∈ p.1.runs, r ∈ b.runs ∨ (r.rid = ⟨b.id, j, b.nseq⟩ ∧ A.pb j ∈ st.rev ∧ r.out = none)
  wf : ∀ r ∈ p.1.runs, RunWF A r
  nd : (p.1.runs.map (·.rid.expr)).Nodup
  evs : ∀ e ∈ p.2, AbortEv A e

/-- What the validation of expression `j` in a batch does (sec-annex-d-async-full-invariants). -/
theorem revalJ_spec (A : App V) (hA : A.WF) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat)
    (hsh : ∀ c, st.shown j = some c → ShownWF A j c)
    (hwf : ∀ r ∈ b.runs, RunWF A r) (hnd : (b.runs.map (·.rid.expr)).Nodup) :
    JPost A st s sOwn b j (revalJ A st s sOwn b j) := by
  have hj' : (⟨b.id, j, b.nseq⟩ : Rid).expr = j := rfl
  have hdk : ∀ k, k ≠ j → ownRun (dropJ b j).runs k = ownRun b.runs k := fun k hk => ownRun_filter_ne _ hk
  have hdlt : ∀ k < j, ownRun (dropJ b j).runs k = ownRun b.runs k := fun k hk => hdk k (by omega)
  -- a new run, added to `bf` (`b` or `dropJ b j`), which has the skeleton of `b` and no run of `j`
  have hnew : ∀ (bf : Batch V) (e : List Ev), bf.id = b.id → bf.ids = b.ids → bf.ws = b.ws → bf.nseq = b.nseq →
      ownRun bf.runs j = none → (∀ k, k ≠ j → ownRun bf.runs k = ownRun b.runs k) →
      (∀ r ∈ bf.runs, r ∈ b.runs) → (bf.runs.map (·.rid.expr)).Nodup → A.pb j ∈ st.rev →
      ((mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩).blk = true → cokJ A st sOwn b j = false) →
      (∀ x ∈ e, AbortEv A x) →
      JPost A st s sOwn b j (addRun bf (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩), e) := by
    intro bf e hid hids hws hseq hn hk hsub hndf hact hcok he
    refine ⟨hid, hids, hws, by simp [addRun, hseq], ?_,
      okJ_addRun hA hsh hn (fun k hkj => hk k (by omega)) _ hj' hcok, ?_, ?_, ?_, he⟩
    · intro k hkj
      show ownRun (bf.runs ++ [_]) k = _
      rw [ownRun_append_ne _ (by rw [mkRun_rid]; exact fun h => hkj h.symm), hk k hkj]
    · intro r hr
      simp only [addRun, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact .inl (hsub r hr)
      · exact .inr ⟨mkRun_rid A _ _, hact, mkRun_out A _ _⟩
    · intro r hr
      simp only [addRun, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hwf r (hsub r hr)
      · exact mkRun_wf A _ _
    · exact nodup_append_none hndf _ hn (by rw [mkRun_rid])
  -- dropping the run of `j`, when `j` does not depend on a change of the batch
  have hdrop : ∀ (e : List Ev), cokJ A st sOwn b j = true → (∀ x ∈ e, AbortEv A x) →
      JPost A st s sOwn b j (dropJ b j, e) := by
    intro e hc he
    refine ⟨rfl, rfl, rfl, Nat.le_refl _, hdk, ?_, fun r hr => .inl (List.mem_filter.1 hr).1,
      fun r hr => hwf r (List.mem_filter.1 hr).1, nodup_filter_map hnd _, he⟩
    intro _
    show (match ownRun (dropJ b j).runs j with
      | some r => okRun A (bO A st s (dropJ b j)) r = true ∧ (r.blk = true → cokJ A st sOwn (dropJ b j) j = false)
      | none => cokJ A st sOwn (dropJ b j) j = true)
    rw [show ownRun (dropJ b j).runs j = none from ownRun_filter_self _ _, cokJ_congr hA hsh hdlt]
    exact hc
  have hsame : okJ A st s sOwn b j → JPost A st s sOwn b j (b, []) :=
    fun hok => ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, hok, fun r hr => .inl hr, hwf, hnd, by simp⟩
  by_cases hact : A.pb j ∈ st.rev
  · cases hr : ownRun b.runs j with
    | some r =>
      have ⟨hrm, hre⟩ := ownRun_mem hr
      by_cases hd : (r.blk && cokJ A st sOwn b j) = true
      · have he : revalJ A st s sOwn b j = (dropJ b j, []) := by simp [revalJ, hact, hr, hd]
        rw [he]
        simp only [Bool.and_eq_true] at hd
        exact hdrop [] hd.2 (by simp)
      · by_cases hok : okRun A (bO A st s b) r = true
        · have he : revalJ A st s sOwn b j = (b, []) := by simp [revalJ, hact, hr, hd, hok]
          rw [he]
          refine hsame (fun _ => ?_)
          rw [hr]
          refine ⟨hok, fun hb => ?_⟩
          simp only [hb, Bool.true_and] at hd
          simpa using hd
        · have hev : ∀ x ∈ (if A.sig j && !r.blk then [Ev.abort r.rid] else []), AbortEv A x := by
            intro e he
            by_cases hs : (A.sig j && !r.blk) = true
            · simp only [hs, ↓reduceIte, List.mem_singleton] at he
              subst he
              simp only [Bool.and_eq_true] at hs
              exact ⟨r.rid, rfl, hre ▸ hs.1⟩
            · simp [hs] at he
          by_cases hnb : ((mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩).blk && cokJ A st sOwn b j) = true
          · have he : revalJ A st s sOwn b j = (dropJ b j, if A.sig j && !r.blk then [.abort r.rid] else []) := by
              simp only [revalJ, hact, ↓reduceIte, hr, hd, Bool.false_eq_true, hok, hnb]
            rw [he]
            simp only [Bool.and_eq_true] at hnb
            exact hdrop _ hnb.2 hev
          · have he : revalJ A st s sOwn b j = (addRun (dropJ b j) (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩),
                if A.sig j && !r.blk then [.abort r.rid] else []) := by
              simp only [revalJ, hact, ↓reduceIte, hr, hd, Bool.false_eq_true, hok, hnb]
            rw [he]
            refine hnew _ _ rfl rfl rfl rfl (ownRun_filter_self _ _) hdk (fun r hr => (List.mem_filter.1 hr).1)
              (nodup_filter_map hnd _) hact (fun hb => ?_) hev
            simp only [hb, Bool.true_and] at hnb
            simpa using hnb
    | none =>
      by_cases hc : cokJ A st sOwn b j = true
      · have he : revalJ A st s sOwn b j = (b, []) := by simp [revalJ, hact, hr, hc]
        rw [he]
        exact hsame (fun _ => by rw [hr]; exact hc)
      · have he : revalJ A st s sOwn b j = (addRun b (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩),
            match st.shown j with
            | some c => if A.sig j then [.abort c.rid] else []
            | none => []) := by
          simp only [revalJ, hact, ↓reduceIte, hr, hc, Bool.false_eq_true]
          rfl
        rw [he]
        refine hnew b _ rfl rfl rfl rfl hr (fun _ _ => rfl) (fun r hr => hr) hnd hact
          (fun _ => by simpa using hc) ?_
        intro e he
        cases hsc : st.shown j with
        | none => rw [hsc] at he; simp at he
        | some c =>
          rw [hsc] at he
          by_cases hs : A.sig j = true
          · simp only [hs, ↓reduceIte, List.mem_singleton] at he
            subst he
            exact ⟨c.rid, rfl, by rw [(hsh c hsc).2.1]; exact hs⟩
          · simp [hs] at he
  · have he : revalJ A st s sOwn b j = (b, []) := by simp [revalJ, hact]
    rw [he]
    exact hsame (fun h => absurd h hact)

end

end SvelteAsync.Full
