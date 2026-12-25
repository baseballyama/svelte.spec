/-
  Annex D.9 (SvelteAsync), work package 08-async-02: the ledger counts the pending evaluations
  (async.effect-pending.count).

  Every operation of the machine changes the counter of a boundary (`net` of the events that it
  adds to the ledger) exactly as it changes the number of started pending runs of the expressions of
  that boundary (`pendingIn`).
-/
import SvelteAsync.Pkg08Async02

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type}

theorem net_append (A : App V) (B : Nat) : ∀ l l' : List (LEv V), net A B (l ++ l') = net A B l + net A B l'
  | [], l' => by simp [net]
  | e :: l, l' => by simp only [List.cons_append, net, net_append A B l l']; omega

/-- Run `r` is a started pending run of an expression whose nearest boundary is `B`
  (async.effect-pending.count). -/
def pendR (A : App V) (B : Nat) (r : Run V) : Bool := !r.blk && r.out.isNone && decide (A.nb r.rid.expr = B)

/-- The number of started pending runs of a list whose nearest boundary is `B`
  (async.effect-pending.count). -/
def cnt (A : App V) (B : Nat) (l : List (Run V)) : Int := ((l.filter (pendR A B)).length : Int)

theorem cnt_nil (A : App V) (B : Nat) : cnt A B [] = 0 := rfl

theorem cnt_append (A : App V) (B : Nat) (l l' : List (Run V)) : cnt A B (l ++ l') = cnt A B l + cnt A B l' := by
  simp [cnt, List.filter_append]

theorem cnt_cons (A : App V) (B : Nat) (r : Run V) (l : List (Run V)) : cnt A B (r :: l) = cnt A B [r] + cnt A B l :=
  cnt_append A B [r] l

theorem cnt_startEv (A : App V) (B : Nat) {r : Run V} (ho : r.out = none) : net A B (startEv r) = cnt A B [r] := by
  unfold startEv cnt
  cases hb : r.blk <;> by_cases hn : A.nb r.rid.expr = B <;>
    simp [net, LEv.delta, pendR, hb, ho, hn]

theorem cnt_dropEv (A : App V) (B : Nat) (r : Run V) : net A B (dropEv r) = - cnt A B [r] := by
  unfold dropEv cnt
  cases hb : r.blk <;> cases ho : r.out <;> by_cases hn : A.nb r.rid.expr = B <;>
    simp [net, LEv.delta, pendR, hb, ho, hn]

theorem cnt_filter (A : App V) (B : Nat) (p : Run V → Bool) : ∀ l : List (Run V),
    cnt A B (l.filter (fun x => !p x)) = cnt A B l + net A B ((l.filter p).map dropEv).flatten
  | [] => by simp [cnt_nil, net]
  | r :: l => by
    have ih := cnt_filter A B p l
    rw [cnt_cons A B r l]
    cases hp : p r
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [cnt_cons]; omega
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.map_cons,
        List.flatten_cons]
      rw [net_append, cnt_dropEv]; omega

theorem filter_expr_eq {rs : List (Run V)} (hnd : (rs.map (·.rid.expr)).Nodup) (j : Nat) :
    rs.filter (fun x => decide (x.rid.expr = j)) = (ownRun rs j).toList := by
  induction rs with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    have ih := ih hnd.2
    by_cases hx : x.rid.expr = j
    · have hn : l.filter (fun x => decide (x.rid.expr = j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simpa using fun h => hnd.1 y hy (h.trans hx.symm)
      simp [hx, hn, ownRun]
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      simp [ownRun, hx]

/-- Removing the run of `j` changes the count as the event of its removal does. -/
theorem cnt_remove (A : App V) (B : Nat) {rs : List (Run V)} (hnd : (rs.map (·.rid.expr)).Nodup) {j : Nat}
    {r : Run V} (hr : ownRun rs j = some r) :
    cnt A B (rs.filter (fun x => decide (x.rid.expr ≠ j))) = cnt A B rs + net A B (dropEv r) := by
  have h := cnt_filter A B (fun x => decide (x.rid.expr = j)) rs
  rw [filter_expr_eq hnd j, hr] at h
  simp only [Option.toList, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at h
  rw [← h]
  simp

section
variable [DecidableEq V] [Inhabited V]

/-- The validation of one expression of a batch changes the count as its events do
  (sec-createasyncexpression step 2). -/
theorem cnt_revalJ (A : App V) (B : Nat) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat)
    (hnd : (b.runs.map (·.rid.expr)).Nodup) :
    cnt A B (revalJ A st s sOwn b j).1.runs = cnt A B b.runs + net A B (jEv A st s sOwn b j) := by
  unfold revalJ jEv
  by_cases hact : A.pb j ∈ st.rev
  · simp only [hact, ↓reduceIte]
    cases hr : ownRun b.runs j with
    | some r =>
      simp only
      split
      · exact cnt_remove A B hnd hr
      · split
        · simp [net]
        · split
          · rename_i h
            rw [List.append_nil]
            exact cnt_remove A B hnd hr
          · simp only [addRun, dropJ]
            rw [cnt_append, net_append, cnt_remove A B hnd hr, cnt_startEv A B (mkRun_out A _ _)]
            omega
    | none =>
      simp only
      split
      · simp [net]
      · simp only [addRun]
        rw [cnt_append, cnt_startEv A B (mkRun_out A _ _)]
  · simp [hact, net]

theorem bEv_fst (A : App V) (st : St V) (b : Batch V) (n : Nat) :
    ((List.range n).foldl
      (fun (acc : Batch V × List (LEv V)) j => ((revalJ A st (view A st b) (ownView A st b) acc.1 j).1,
        acc.2 ++ jEv A st (view A st b) (ownView A st b) acc.1 j)) (b, [])).1 =
    ((List.range n).foldl
      (fun (acc : Batch V × List Ev) j =>
        let p := revalJ A st (view A st b) (ownView A st b) acc.1 j; (p.1, acc.2 ++ p.2)) (b, [])).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl]
    rw [ih]

theorem hEv_fst (A : App V) (st : St V) (n : Nat) :
    ((List.range n).foldl
      (fun (acc : (List (Run V) × Nat × List Ev) × List (LEv V)) j => (revalHJ A st acc.1 j, acc.2 ++ hjEv A st acc.1 j))
        ((st.held, st.hseq, []), [])).1 =
    (List.range n).foldl (revalHJ A st) (st.held, st.hseq, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl]
    rw [ih]

/-- The validation of a batch changes the count as its events do. -/
theorem cnt_revalB (A : App V) (B : Nat) (hA : A.WF) {st : St V} (h : Base A st) {b : Batch V} (hb : b ∈ st.bs) :
    cnt A B (revalB A st b).1.runs = cnt A B b.runs + net A B (bEv A st b).2 := by
  suffices hgen : ∀ n, cnt A B ((List.range n).foldl
      (fun (acc : Batch V × List (LEv V)) j => ((revalJ A st (view A st b) (ownView A st b) acc.1 j).1,
        acc.2 ++ jEv A st (view A st b) (ownView A st b) acc.1 j)) (b, [])).1.runs = cnt A B b.runs +
      net A B ((List.range n).foldl
      (fun (acc : Batch V × List (LEv V)) j => ((revalJ A st (view A st b) (ownView A st b) acc.1 j).1,
        acc.2 ++ jEv A st (view A st b) (ownView A st b) acc.1 j)) (b, [])).2 by
    have := hgen A.nA
    rw [bEv_fst] at this
    exact this
  intro n
  induction n with
  | zero => simp [net]
  | succ n ih =>
    have hnd := (revalB_fold A hA st (view A st b) (ownView A st b) h.shownWF n b (h.runs b hb) (h.nd b hb)).nd
    rw [← bEv_fst] at hnd
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    rw [cnt_revalJ A B _ _ _ _ _ hnd, net_append, ih]
    omega

/-- The validation of one expression of content that does not show yet changes the count as its
  events do (sec-createboundarycontent step 5). -/
theorem cnt_revalHJ (A : App V) (B : Nat) (st : St V) (acc : List (Run V) × Nat × List Ev) (j : Nat)
    (hnd : (acc.1.map (·.rid.expr)).Nodup) :
    cnt A B (revalHJ A st acc j).1 = cnt A B acc.1 + net A B (hjEv A st acc j) := by
  unfold revalHJ hjEv
  by_cases hact : A.pb j ∈ st.rev
  · simp [hact, net]
  · simp only [hact, ↓reduceIte]
    cases hr : ownRun acc.1 j with
    | some r =>
      simp only
      split
      · simp [net]
      · simp only
        rw [cnt_append, net_append, cnt_remove A B hnd hr, cnt_startEv A B (mkHeld_out A _ _)]
        omega
    | none =>
      simp only
      rw [cnt_append, cnt_startEv A B (mkHeld_out A _ _)]

theorem cnt_revalH (A : App V) (B : Nat) (hA : A.WF) {st : St V} (h : Base A st) :
    cnt A B (revalH A st).1 = cnt A B st.held + net A B (hEv A st).2 := by
  suffices hgen : ∀ n, cnt A B ((List.range n).foldl
      (fun (acc : (List (Run V) × Nat × List Ev) × List (LEv V)) j => (revalHJ A st acc.1 j, acc.2 ++ hjEv A st acc.1 j))
        ((st.held, st.hseq, []), [])).1.1 = cnt A B st.held + net A B ((List.range n).foldl
      (fun (acc : (List (Run V) × Nat × List Ev) × List (LEv V)) j => (revalHJ A st acc.1 j, acc.2 ++ hjEv A st acc.1 j))
        ((st.held, st.hseq, []), [])).2 by
    have := hgen A.nA
    rw [hEv_fst] at this
    exact this
  intro n
  induction n with
  | zero => simp [net]
  | succ n ih =>
    have hnd := (revalH_fold A hA st n (st.held, st.hseq, []) h.hruns h.hnd).nd
    rw [← hEv_fst] at hnd
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    rw [cnt_revalHJ A B _ _ _ hnd, net_append, ih]
    omega

theorem pendingIn_runs (A : App V) (st : St V) (B : Nat) : (pendingIn A st B : Int) = cnt A B (runsOf st) := by
  unfold runsOf
  rw [cnt_append]
  have : ∀ bs : List (Batch V), (((bs.map (fun b => (b.runs.filter (pendR A B)).length)).sum : Nat) : Int) =
      cnt A B (bs.map (·.runs)).flatten := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, cnt_append, ← ih, Int.natCast_add]
      rfl
  rw [← this]
  simp only [pendingIn, Int.natCast_add]
  rfl

/-- Validation changes the number of pending runs of a boundary as its events change the count. -/
theorem cnt_revalAll (A : App V) (B : Nat) (hA : A.WF) {st : St V} (h : Base A st) :
    cnt A B (runsOf (revalAll A st)) = cnt A B (runsOf st) + net A B (allEv A st) := by
  unfold runsOf allEv
  rw [cnt_append, cnt_append, net_append, revalAll_held, cnt_revalH A B hA h, revalAll_bs]
  have : ∀ bs : List (Batch V), (∀ b ∈ bs, b ∈ st.bs) →
      cnt A B ((bs.map (fun b => (revalB A st b).1)).map (·.runs)).flatten =
        cnt A B (bs.map (·.runs)).flatten + net A B (bs.map (fun b => (bEv A st b).2)).flatten := by
    intro bs
    induction bs with
    | nil => intro _; simp [cnt_nil, net]
    | cons b bs ih =>
      intro hs
      simp only [List.map_cons, List.flatten_cons, cnt_append, net_append]
      rw [ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)), cnt_revalB A B hA h (hs b List.mem_cons_self)]
      omega
  rw [this _ (fun _ h => h)]
  omega

/-! ## Operations of settlement -/

theorem cnt_ready (A : App V) (B : Nat) {l : List (Run V)} (h : ∀ r ∈ l, r.out.isSome = true) : cnt A B l = 0 := by
  unfold cnt
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro r hr
    have := h r hr
    cases ho : r.out <;> simp_all [pendR]

/-- The runs of the open batches, the batch with id `i` first. -/
theorem cnt_bs_split (A : App V) (B : Nat) {bs : List (Batch V)} (hnd : (bs.map (·.id)).Nodup) {c : Batch V}
    (hc : c ∈ bs) : cnt A B (bs.map (·.runs)).flatten =
      cnt A B c.runs + cnt A B ((bs.filter (fun x => decide (x.id ≠ c.id))).map (·.runs)).flatten := by
  induction bs with
  | nil => cases hc
  | cons b bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.1 hc with rfl | hc
    · have : bs.filter (fun x => decide (x.id ≠ c.id)) = bs := by
        rw [List.filter_eq_self]
        intro x hx
        simpa using hnd.1 x hx
      simp only [List.map_cons, List.flatten_cons, cnt_append, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [ne_eq] at this
      rw [this]
    · have hne : b.id ≠ c.id := fun he => hnd.1 c hc he.symm
      have ih := ih hnd.2 hc
      simp only [ne_eq] at ih
      simp only [List.map_cons, List.flatten_cons, cnt_append, List.filter_cons, ne_eq, hne, not_false_eq_true,
        decide_true, ↓reduceIte, ih]
      omega

theorem cnt_mergeInto (A : App V) (B : Nat) (a c : Batch V) :
    cnt A B (mergeInto a c).runs = cnt A B a.runs + cnt A B c.runs + net A B (mergeEv a c) := by
  simp only [mergeInto, mergeEv]
  rw [cnt_append, cnt_filter A B (fun r => c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)))]
  omega

theorem cnt_mergeSt (A : App V) (B : Nat) {st : St V} (h : Base A st) {a c : Batch V} (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (hac : a.id ≠ c.id) :
    cnt A B (runsOf (mergeSt A st a c)) = cnt A B (runsOf st) + net A B (mergeEv a c) := by
  unfold runsOf
  rw [cnt_append, cnt_append]
  have hh : (mergeSt A st a c).held = st.held := rfl
  rw [hh, cnt_bs_split A B h.ids hc]
  have hnd' : ((st.bs.filter (fun x => decide (x.id ≠ c.id))).map (·.id)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h.ids
  have ha' : a ∈ st.bs.filter (fun x => decide (x.id ≠ c.id)) := List.mem_filter.2 ⟨ha, by simpa using hac⟩
  rw [cnt_bs_split A B hnd' ha']
  have hbs : (mergeSt A st a c).bs = (st.bs.filter (fun x => decide (x.id ≠ c.id))).map
      (fun x => if x.id = a.id then mergeInto a c else x) := rfl
  have hm : mergeInto a c ∈ (mergeSt A st a c).bs := by
    rw [hbs]
    exact List.mem_map.2 ⟨a, ha', by simp⟩
  have hids : ((mergeSt A st a c).bs.map (·.id)).Nodup := (mergeSt_base A st a c h ha hc).ids
  rw [cnt_bs_split A B hids hm, cnt_mergeInto]
  have hrest : (mergeSt A st a c).bs.filter (fun x => decide (x.id ≠ (mergeInto a c).id)) =
      (st.bs.filter (fun x => decide (x.id ≠ c.id))).filter (fun x => decide (x.id ≠ a.id)) := by
    rw [hbs, List.filter_map]
    have h1 : (st.bs.filter (fun x => decide (x.id ≠ c.id))).filter
        ((fun x : Batch V => decide (x.id ≠ (mergeInto a c).id)) ∘ fun x => if x.id = a.id then mergeInto a c else x) =
        (st.bs.filter (fun x => decide (x.id ≠ c.id))).filter (fun x => decide (x.id ≠ a.id)) := by
      apply List.filter_congr
      intro x _
      simp only [Function.comp]
      by_cases hx : x.id = a.id
      · simp [hx]
      · simp [hx, mergeInto]
    rw [h1]
    conv => rhs; rw [← List.map_id ((st.bs.filter (fun x => decide (x.id ≠ c.id))).filter (fun x => decide (x.id ≠ a.id)))]
    apply List.map_congr_left
    intro x hx
    have := (List.mem_filter.1 hx).2
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    simp [this]
  rw [hrest]
  omega

theorem cnt_commitB (A : App V) (B : Nat) {st : St V} (h : Base A st) {c : Batch V} (hc : c ∈ st.bs)
    (hr : ready c = true) : cnt A B (runsOf (commitB st c)) = cnt A B (runsOf st) := by
  unfold runsOf
  rw [cnt_append, cnt_append, cnt_bs_split A B h.ids hc]
  have : cnt A B c.runs = 0 := cnt_ready A B (by simpa [ready, List.all_eq_true] using hr)
  have hh : (commitB st c).held = st.held := rfl
  have hb : (commitB st c).bs = st.bs.filter (fun a => decide (a.id ≠ c.id)) := rfl
  rw [this, hh, hb]
  omega

theorem cnt_revealB (A : App V) (B' : Nat) {st : St V} (h : Base A st) {B : Nat} (hr : readyB A st B = true) :
    cnt A B' (runsOf (revealB A st B)) = cnt A B' (runsOf st) := by
  unfold runsOf
  rw [cnt_append, cnt_append]
  have hh : (revealB A st B).held = st.held.filter (fun r => !decide (A.pb r.rid.expr = B)) := by
    simp [revealB]
  have hb : (revealB A st B).bs = st.bs := rfl
  rw [hh, hb]
  have h1 := cnt_filter A B' (fun r => decide (A.pb r.rid.expr = B)) st.held
  have h2 : net A B' ((st.held.filter (fun r => decide (A.pb r.rid.expr = B))).map dropEv).flatten = 0 := by
    have hz : ∀ l : List (Run V), (∀ r ∈ l, r.out.isSome = true) → net A B' (l.map dropEv).flatten = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons r l ih =>
        intro hl
        rw [List.map_cons, List.flatten_cons, net_append, cnt_dropEv, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
          cnt_ready A B' (l := [r]) (by simpa using hl r List.mem_cons_self)]
        rfl
    apply hz
    intro r hr'
    obtain ⟨hm, hp⟩ := List.mem_filter.1 hr'
    obtain ⟨_, _, _, _, hall⟩ := readyB_spec hr
    obtain ⟨r', hr'', ho⟩ := hall _ (h.hact r hm).1 (by simpa using hp)
    rw [ownRun_of_nodup h.hnd hm] at hr''
    cases hr''
    exact ho
  rw [h1, h2]
  omega

/-! ## The operations of `advOp` -/

theorem advance_advOp (A : App V) (st : St V) : advance A st = (advOp A st).map (fun p => revalAll A p.1) := by
  unfold advance advOp
  cases findConflict A st with
  | some p => rfl
  | none =>
    simp only
    cases st.bs.find? ready with
    | some c => simp only; cases nearest st.bs c <;> rfl
    | none =>
      simp only
      cases (List.range A.nB).find? (readyB A st) <;> rfl

/-- The operation that `advOp` performs, with what it needs, and its events (sec-commitbatch,
  sec-mergebatch, sec-createboundarycontent). -/
theorem advOp_cases {A : App V} {st st' : St V} {evs : List (LEv V)} (he : advOp A st = some (st', evs)) :
    (∃ a c, a ∈ st.bs ∧ c ∈ st.bs ∧ earlier c a = true ∧ st' = mergeSt A st a c ∧ evs = mergeEv a c) ∨
    (∃ c, c ∈ st.bs ∧ ready c = true ∧ folded st c = [] ∧ st' = commitB st c ∧ evs = []) ∨
    (∃ B, readyB A st B = true ∧ st' = revealB A st B ∧ evs = []) := by
  unfold advOp at he
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    simp only [hfc, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨hb, ha, hcf⟩ := findConflict_spec hfc
    simp only [conflict, Bool.and_eq_true] at hcf
    exact .inl ⟨a, b, ha, hb, hcf.1, he.1.symm, he.2.symm⟩
  | none =>
    simp only [hfc] at he
    cases hrd : st.bs.find? ready with
    | some c =>
      simp only [hrd] at he
      have hc := List.mem_of_find?_eq_some hrd
      have hcr := List.find?_some hrd
      cases hn : nearest st.bs c with
      | some a =>
        simp only [hn, Option.some.injEq, Prod.mk.injEq] at he
        have hm := List.mem_filter.1 (List.mem_of_getLast? hn)
        exact .inl ⟨a, c, hm.1, hc, hm.2, he.1.symm, he.2.symm⟩
      | none =>
        simp only [hn, Option.some.injEq, Prod.mk.injEq] at he
        have hf : folded st c = [] := by
          unfold nearest at hn
          rw [List.getLast?_eq_none_iff] at hn
          simp [folded, hn]
        exact .inr (.inl ⟨c, hc, hcr, hf, he.1.symm, he.2.symm⟩)
    | none =>
      simp only [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => simp [hrv] at he
      | some B =>
        simp only [hrv, Option.some.injEq, Prod.mk.injEq] at he
        exact .inr (.inr ⟨B, List.find?_some hrv, he.1.symm, he.2.symm⟩)

theorem earlier_lt {a c : Batch V} (h : earlier c a = true) : a.id < c.id := by
  simp only [earlier, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- An operation of settlement changes the number of pending runs of a boundary as its events change
  the count. -/
theorem cnt_advOp (A : App V) (B : Nat) {st st' : St V} {evs : List (LEv V)} (h : Base A st)
    (he : advOp A st = some (st', evs)) : cnt A B (runsOf st') = cnt A B (runsOf st) + net A B evs := by
  rcases advOp_cases he with ⟨a, c, ha, hc, hlt, rfl, rfl⟩ | ⟨c, hc, hr, _, rfl, rfl⟩ | ⟨U, hU, rfl, rfl⟩
  · exact cnt_mergeSt A B h ha hc (Nat.ne_of_lt (earlier_lt hlt))
  · rw [cnt_commitB A B h hc hr]; simp [net]
  · rw [cnt_revealB A B h hU]; simp [net]

/-! ## Inputs -/

/-- The settlement of a run changes the count as its event does (sec-settlerun step 1). -/
theorem cnt_resolve (A : App V) (B : Nat) (r : Rid) (v : V) : ∀ l : List (Run V),
    cnt A B (l.map (resolveRun r v)) =
      cnt A B l + net A B ((l.filter (hit r)).map (fun x => LEv.settle x.rid x.req v false))
  | [] => by simp [cnt_nil, net]
  | x :: l => by
    have ih := cnt_resolve A B r v l
    rw [List.map_cons, cnt_cons, cnt_cons A B x l, ih]
    by_cases hx : x.rid = r ∧ x.out = none ∧ x.blk = false
    · have hh : hit r x = true := by simp [hit, hx]
      simp only [List.filter_cons, hh, ↓reduceIte, List.map_cons, net]
      obtain ⟨h1, h2, h3⟩ := hx
      by_cases hn : A.nb x.rid.expr = B
      · simp [cnt, pendR, resolveRun, h1, h2, h3, LEv.delta, h1 ▸ hn]; omega
      · simp [cnt, pendR, resolveRun, h1, h2, h3, LEv.delta, h1 ▸ hn]
    · have hh : hit r x = false := by
        cases hh : hit r x
        · rfl
        · simp only [hit, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
            Option.isNone_iff_eq_none] at hh
          exact absurd ⟨hh.1.1, hh.2, hh.1.2⟩ hx
      have hr : resolveRun r v x = x := by simp [resolveRun, hx]
      simp only [List.filter_cons, hh, Bool.false_eq_true, ↓reduceIte, hr]
      omega

theorem pendingRid_iff (st : St V) (r : Rid) : pendingRid st r = true ↔ ∃ x ∈ runsOf st, hit r x = true := by
  simp only [pendingRid, runsOf, Bool.or_eq_true, List.any_eq_true, List.mem_append, List.mem_flatten, List.mem_map, hit]
  constructor
  · rintro (⟨b, hb, x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, .inl ⟨_, ⟨b, hb, rfl⟩, hx⟩, by simpa [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc] using h⟩
    · exact ⟨x, .inr hx, by simpa [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc] using h⟩
  · rintro ⟨x, ⟨_, ⟨b, hb, rfl⟩, hx⟩ | hx, h⟩
    · exact .inl ⟨b, hb, x, hx, by simpa [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc] using h⟩
    · exact .inr ⟨x, hx, by simpa [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc] using h⟩

theorem runsOf_resolveSt (st : St V) (r : Rid) (v : V) :
    runsOf (resolveSt st r v) = (runsOf st).map (resolveRun r v) := by
  simp only [runsOf, resolveSt, List.map_append, List.map_map]
  congr 1
  induction st.bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]; rfl

theorem cnt_pre (A : App V) (B : Nat) (op : Nat → V → Operand V) (c : Core V) (e : Event V) :
    cnt A B (runsOf (c.pre op e).st) - net A B (c.pre op e).led = cnt A B (runsOf c.st) - net A B c.led := by
  cases e with
  | update t ws =>
    simp only [Core.pre, Full.pre]
    split
    · simp [runsOf, addBatch, newBatch]
    · rfl
  | resolve r w =>
    simp only [Core.pre]
    rw [pre_resolve, net_append]
    split
    · rw [runsOf_resolveSt, cnt_resolve]; omega
    · rename_i hp
      have : (runsOf c.st).filter (hit r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hh
        exact hp ((pendingRid_iff _ _).2 ⟨x, hx, hh⟩)
      rw [this]
      simp [net]

end

end SvelteAsync.Full.Pkg08Async02
