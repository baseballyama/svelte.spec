/-
  Annex D.6 (SvelteRender), work package 12-events-02: event.delegate.managed-boundary,
  event.delegate.stop-managed and event.delegate.after-native, for `Pkg12Events01.dispatch`
  (sec-event-delegation-requirements).
-/
import SvelteRender.Pkg12Events02Stops

namespace SvelteRender.Pkg12Events02

open SvelteRender.BindEvents (Lis Call CallKind)
open SvelteRender.Pkg12Events01

variable {V : Type}

/-! ## The listener of AddManagedListener -/

/-- **One bubble-phase managed listener** (sec-addmanagedlistener step 1), in a state in which no
    delegated handler has stopped the event at its node: it runs the delegated handlers `walkCalls` of the
    entries from some `k` to its own, and then its handler, unless one of them threw or was the first to
    stop propagation. After its handler was called, the state is settled. -/
theorem invokeI_managed (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) (g : V) (hi : st.imm = false) (hs : ¬ (st.stop = true ∧ st.stoppedAt = some b)) :
    ∃ k, cstart E.path j ≤ k ∧ k ≤ j ∧ (NothingLeft E j b st → k = j) ∧
      (k = absStart E.path j st.handledAt ∨ k = j ∧ Skips E j b st) ∧
      let R := walkCalls E (tgtAt E.path j) b st.stop (seg E.path k j)
      let no := R.any (throwsB E.fx) || (!st.stop && R.any (stopsB E.fx))
      (invokeI E j b false st (.managed E.type false g)).log =
        st.log ++ (R ++ if no then [] else [⟨g, b, b, .managed, false⟩]) ∧
      (no = false → Settled E j b (invokeI E j b false st (.managed E.type false g))) := by
  obtain ⟨k, h1, h2, e, h3, h4, h5⟩ := ddel_eq E h hj { st with threw := false } hs
  refine ⟨k, h1, h2, h4, h5, ?_⟩
  have hsa := ddel_stoppedAt E j b { st with threw := false }
  have hthrew := e.threw
  have hstop := e.stop
  have hlog := e.log
  simp only [adds, Bool.false_or] at hthrew hstop hlog hsa
  generalize hR : walkCalls E (tgtAt E.path j) b st.stop (seg E.path k j) = R at *
  have hcond : ((ddel E j b { st with threw := false }).threw ||
      (ddel E j b { st with threw := false }).stoppedAt == some b) =
        (R.any (throwsB E.fx) || (!st.stop && R.any (stopsB E.fx))) := by
    rw [hthrew, hsa, hstop]
    cases hst : st.stop with
    | true =>
      have : st.stoppedAt ≠ some b := fun k => hs ⟨hst, k⟩
      simp [this]
    | false => cases R.any (stopsB E.fx) <;> simp
  have hinv : invokeI E j b false st (.managed E.type false g) =
      if (R.any (throwsB E.fx) || (!st.stop && R.any (stopsB E.fx))) = true then
        ddel E j b { st with threw := false }
      else call E (ddel E j b { st with threw := false }) ⟨g, b, b, .managed, false⟩ := by
    unfold invokeI
    rw [ite_eq_right (by simp [hi]), ← hcond]
    simp only [invoke, and_self, ite_true, Bool.false_eq_true, ite_false]
  simp only
  rw [hinv]
  cases hno : (R.any (throwsB E.fx) || (!st.stop && R.any (stopsB E.fx))) with
  | true => simp [hlog]
  | false =>
    refine ⟨by simp [call, hlog], fun _ => ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨h3, ?_⟩
    rw [hno] at hcond
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcond
    exact hcond.2

/-! ## event.delegate.managed-boundary -/

/-- The delegated calls made before the entry `j` are of entries before the one in the slot. -/
theorem before_order (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) (j : Nat) :
    OInv E.path j (before E bubbles s j) := by
  have key : ∀ (js : List Nat) (k : Nat) (st : St V), js.Pairwise (· < ·) → (∀ x ∈ js, k ≤ x ∧ x ≤ j) →
      k ≤ j → OInv E.path k st → OInv E.path j (js.foldl (invokeNode E false) st) := by
    intro js
    induction js with
    | nil => intro k st _ _ hk hi; exact hi.mono hk
    | cons x js ih =>
      intro k st hp hb hk hi
      rw [List.pairwise_cons] at hp
      exact ih x _ hp.2 (fun y hy => ⟨Nat.le_of_lt (hp.1 y hy), (hb y (List.mem_cons_of_mem _ hy)).2⟩)
        (hb x (by simp)).2 (invokeNode_order E h x st (hi.mono (hb x (by simp)).1))
  have h0 : OInv E.path 0 (afterCapture E s) :=
    ⟨0, Nat.le_refl _, by simp [afterCapture_dn E h s], .inl (afterCapture_dn E h s)⟩
  refine key _ 0 _ ?_ (fun x hx => ?_) (Nat.zero_le _) h0
  · exact (List.pairwise_lt_range.sublist List.filter_sublist).sublist List.filter_sublist
  · have := (List.mem_filter.mp hx).2; simp at this; omega

/-- Before any delegated handler stopped propagation, every entry that an earlier boundary was
    responsible for has been called, for a new event: the invariant `CInv` of `Pkg12Events01`, here with
    handlers that may stop propagation later. -/
theorem before_done (E : Env V) (h : PathOK E.path) (bubbles : Bool) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) (hb : isGlobal b = false) (hgo : (before E bubbles {} j).stop = false) :
    CInv E.quiet (· = none) (before E bubbles {} j) := by
  have hq : NoStop E.quiet := fun _ _ => ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  have hgrow : ∀ (E' : Env V), PathOK E'.path → ∀ (cap : Bool) (st : St V) (j : Nat),
      ∃ cs, (invokeNode E' cap st j).log = st.log ++ cs := fun E' h' cap st j => by
    obtain ⟨cs, e, _⟩ := invokeNode_log E' h' cap st j; exact ⟨cs, e⟩
  have hsim : Sim E (before E bubbles {} j) (before E.quiet bubbles {} j) := by
    unfold before
    refine fold_sim E _ _ (hgrow E h false) (hgrow E.quiet h false)
      (fun st j => invokeNode_sim E h false j) _ _ _ ?_
    exact fold_sim E _ _ (hgrow E h true) (hgrow E.quiet h true) (fun st j => invokeNode_sim E h true j)
      _ _ _ (.inl ⟨rfl, ⟨rfl, rfl⟩, fun _ hx => by cases hx⟩)
  have heq : before E.quiet bubbles {} j = before E bubbles {} j := by
    rcases hsim with ⟨e, _⟩ | ⟨p, c, q, q', e, _, hc, _⟩
    · exact e
    · exfalso
      have := (before_flags E h bubbles {} j).1
      rw [hgo, e] at this
      have hs : stopsB E.fx c = true := by
        simp only [stopsB, Bool.or_eq_true]; exact hc
      simp [hs] at this
  rw [← heq]
  refine foldN_new E.quiet h hq _ _ (fun i hi => ?_) ⟨afterCapture_ns E.quiet h hq {}, .inl
    (afterCapture_slot E.quiet {})⟩
  exact not_global_before h hj (.inl hb) (by simpa using (List.mem_filter.mp hi).2)

/-- **When a bubble-phase managed listener of a node `b` is invoked, the delegated handlers that have not
    run run first, and then its handler** (event.delegate.managed-boundary), for a new Event object. The
    listener is the first of the node that performs DispatchDelegated (`hf`); `managed_later` is about
    later ones. The entries from `k` to `b` are those that are left:

    * none of them has been called (`2`), and every handler of an entry before `k` that `b` sees and that
      runs at all has been (`3`), unless `b` is the global document or the Window;
    * for the global document and the Window, `k` is the first entry that they see, or, when a boundary
      that they see has handled the event (step 7.b of sec-dispatchdelegated), no entry is left (`4`).

    The calls between those before the listener and those after it (`1`) are the delegated handlers of the
    entries left, in the order of the path, up to the first that stops propagation; when propagation was
    already stopped (by a listener of `b` before this one, since `b` was reached), only the one of the
    innermost entry left, if it has one (`walkCalls`). Then the listener's handler is called, unless a
    delegated handler threw, or stopped propagation that was not stopped (event.delegate.stop-managed). -/
theorem managed_first (E : Env V) (h : PathOK E.path) {bubbles : Bool} {j b : Nat} {l1 l2 : List (Lis V)}
    {g : V} (hi : Invoked E bubbles {} j b l1 (.managed E.type false g) l2)
    (hf : ∀ l ∈ l1, ¬ isBoundary E.type l) :
    ∃ k post, cstart E.path j ≤ k ∧ k ≤ j ∧
      (let S := reached E bubbles {} j b l1
       let R := walkCalls E (tgtAt E.path j) b S.stop (seg E.path k j)
       (Pkg12Events01.dispatch E bubbles {}).log = S.log ++ (R ++
         if R.any (throwsB E.fx) || (!S.stop && R.any (stopsB E.fx)) then []
         else [⟨g, b, b, .managed, false⟩]) ++ post) ∧
      (∀ i x, k ≤ i → i < j → (nodesOf E.path)[i]? = some x →
        ¬ Called (reached E bubbles {} j b l1).log x) ∧
      (isGlobal b = false → ∀ i x, cstart E.path j ≤ i → i < k → (nodesOf E.path)[i]? = some x →
        Runs E x → Called (reached E bubbles {} j b l1).log x) ∧
      (isGlobal b = true → k = cstart E.path j ∨
        k = j ∧ Skips E j b (reached E bubbles {} j b l1)) := by
  have hj := hi.entry
  -- the listeners before it leave the slot and the delegated calls
  have hslot : (reached E bubbles {} j b l1).handledAt = (before E bubbles {} j).handledAt := by
    have key : ∀ (ls : List (Lis V)) (st : St V), (∀ l ∈ ls, ¬ isBoundary E.type l) →
        (ls.foldl (invokeI E j b false) st).handledAt = st.handledAt := by
      intro ls
      induction ls with
      | nil => exact fun _ _ => rfl
      | cons l ls ih =>
        intro st hl
        rw [List.foldl_cons, ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
          invokeI_slot E j b st (hl l (by simp))]
    exact key l1 _ hf
  obtain ⟨cs, hcs, hcalls⟩ := foldL_log E h hj false l1 (before E bubbles {} j)
  have hdn : dn (reached E bubbles {} j b l1).log = dn (before E bubbles {} j).log := by
    unfold reached
    rw [hcs, dn_append]
    have : dn cs = [] := by
      simp only [dn, dcalls, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro c hc k
      obtain ⟨_, ⟨l, hl, hbl⟩, _⟩ := (hcalls c hc).2 k
      exact hf l hl hbl
    rw [this, List.append_nil]
  -- no delegated handler has stopped the event at the node
  have hsb : ¬ ((reached E bubbles {} j b l1).stop = true ∧
      (reached E bubbles {} j b l1).stoppedAt = some b) := by
    rintro ⟨_, hsa⟩
    obtain ⟨_, _, h3⟩ := reached_stopper E h bubbles {} hj l1
    obtain ⟨d, hd, hk, _⟩ := h3 rfl b hsa
    have hfl := (before_flags E h bubbles {} j).1
    rw [hi.go] at hfl
    unfold reached at hd
    rw [hcs, List.find?_append, find_none hfl.symm, Option.none_or] at hd
    obtain ⟨_, ⟨l, hl, hbl⟩, _⟩ := (hcalls d (List.mem_of_find?_eq_some hd)).2 hk
    exact hf l hl hbl
  obtain ⟨k, k1, k2, k3, k4, k6, _⟩ := invokeI_managed E h hj _ g hi.imm hsb
  obtain ⟨p0, hd, _⟩ := dispatch_invoked E h hi
  obtain ⟨c2, e2, _⟩ := foldL_calls E h hj false l2
    (invokeI E j b false (reached E bubbles {} j b l1) (.managed E.type false g))
  refine ⟨k, c2 ++ p0, k1, k2, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [hd, e2, k6]; simp
  · intro i x h1 h2 hx hcl
    unfold Called at hcl
    rw [hdn] at hcl
    obtain ⟨r, hr, hsub, hor⟩ := before_order E h bubbles {} j
    rcases hor with hor | ⟨a, ha, hra⟩
    · rw [hor] at hcl; cases hcl
    · have hge : r ≤ k := by
        rcases k4 with rfl | ⟨rfl, _⟩
        · rw [hslot, ha]; exact absStart_ge_slot h.nodup hra hr
        · exact hr
      obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp (hsub.subset hcl)
      rw [List.getElem?_take] at hi'
      split at hi'
      · have := inj_of h.nodup hi' hx; omega
      · cases hi'
  · intro hb i x h1 h2 hx hr
    have hk := k4.resolve_right (fun e => by have := e.2.1; rw [hb] at this; cases this)
    obtain ⟨_, hc⟩ := before_done E h bubbles hj hb hi.go
    unfold Called
    rw [hdn]
    rcases hc with hc | ⟨a, r, ha, hra, _, _, hdone⟩
    · rw [hslot, hc] at hk; simp only [absStart] at hk; omega
    · rw [hslot, ha] at hk
      unfold absStart at hk
      simp only [idxOf_of h.nodup hra] at hk
      split at hk
      · rename_i hle
        subst hk
        exact hdone i x (Nat.le_trans (cstart_mono E.path hle.2) h1) h2 hx hr
      · omega
  · intro hb
    by_cases hv : Skips E j b (reached E bubbles {} j b l1)
    · exact .inr ⟨k3 (.inr hv), hv⟩
    · refine .inl ((k4.resolve_right (fun e => hv e.2)).trans ?_)
      cases ha : (reached E bubbles {} j b l1).handledAt with
      | none => rfl
      | some a =>
        unfold absStart
        simp only
        refine ite_eq_right (fun hle => hv ⟨hb, a, _, ha, ?_, hle.1⟩)
        have hlt : (nodesOf E.path).idxOf a < (nodesOf E.path).length := by
          have := lt_of_get hj; omega
        exact List.getElem?_eq_some_iff.mpr ⟨hlt, List.getElem_idxOf hlt⟩

/-- The part of the node `b` in DispatchDelegated is over: nothing is left, or a delegated handler stopped
    the event at `b`. -/
def PartOver (E : Env V) (j b : Nat) (st : St V) : Prop :=
  NothingLeft E j b st ∨ (st.stop = true ∧ st.stoppedAt = some b)

theorem ddel_partOver (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) : PartOver E j b (ddel E j b st) := by
  by_cases hs : st.stop = true ∧ st.stoppedAt = some b
  · rw [ddel_stopped E j b hs.1 hs.2]; exact .inr hs
  · obtain ⟨_, _, _, _, h3, _⟩ := ddel_eq E h hj st hs
    exact .inl h3

theorem invokeI_partOver (E : Env V) (h : PathOK E.path) {j b : Nat}
    (hj : (nodesOf E.path)[j]? = some b) {st : St V} (hi : st.imm = false) {l : Lis V}
    (ho : PartOver E j b st ∨ isBoundary E.type l) : PartOver E j b (invokeI E j b false st l) := by
  have hcall : ∀ (st : St V) (c : Call V), PartOver E j b st → PartOver E j b (call E st c) := by
    intro st c hp
    rcases hp with hp | hp
    · exact .inl hp
    · exact .inr ⟨by simp [call, hp.1], hp.2⟩
  unfold invokeI
  rw [ite_eq_right (by simp [hi])]
  cases l with
  | native t c g =>
    have ho := ho.resolve_right id
    simp only [invoke]; split
    · exact hcall _ _ ho
    · exact ho
  | root t =>
    simp only [invoke]; split
    · exact ddel_partOver E h hj st
    · rename_i hc; exact ho.resolve_right (fun e => hc ⟨e, trivial⟩)
  | managed t c g =>
    simp only [invoke]; split
    · rename_i hc
      simp only [hc.2, Bool.false_eq_true, ite_false]
      split
      · exact ddel_partOver E h hj _
      · exact hcall _ _ (ddel_partOver E h hj _)
    · rename_i hc; exact ho.resolve_right (fun e => hc e)

/-- After a listener of the node that performs DispatchDelegated was invoked, the part of the node is
    over. -/
theorem foldL_partOver (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b) :
    ∀ (ls : List (Lis V)) (st : St V), (ls.foldl (invokeI E j b false) st).imm = false →
      (PartOver E j b st ∨ ∃ l ∈ ls, isBoundary E.type l) →
      PartOver E j b (ls.foldl (invokeI E j b false) st)
  | [], _, _, ho => ho.resolve_right (by simp)
  | l :: ls, st, hi, ho => by
    have hback : ∀ (ls : List (Lis V)) (st : St V), (ls.foldl (invokeI E j b false) st).imm = false →
        st.imm = false := by
      intro ls st hf
      cases hs : st.imm with
      | false => rfl
      | true => rw [foldL_imm E j b false ls st hs, hs] at hf; cases hf
    have h1 := hback ls _ hi
    have h0 : st.imm = false := hback [l] st h1
    refine foldL_partOver E h hj ls _ hi ?_
    rcases ho with ho | ⟨x, hx, hbx⟩
    · exact .inl (invokeI_partOver E h hj h0 (.inl ho))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (invokeI_partOver E h hj h0 (.inr hbx))
      · exact .inr ⟨x, hx, hbx⟩

/-- **A later managed listener of the node** (event.delegate.managed-boundary,
    event.delegate.stop-managed), for a new Event object: when a delegation listener or a bubble-phase
    managed listener of the node was invoked before it, it runs no delegated handler. Its own handler
    runs, unless a delegated handler, run by one of these listeners, was the first to stop
    propagation. -/
theorem managed_later (E : Env V) (h : PathOK E.path) {bubbles : Bool} {j b : Nat} {l1 l2 : List (Lis V)}
    {g : V} (hi : Invoked E bubbles {} j b l1 (.managed E.type false g) l2)
    (hf : ∃ l ∈ l1, isBoundary E.type l) :
    let S := reached E bubbles {} j b l1
    (StoppedFor E S.log b ∧ (invokeI E j b false S (.managed E.type false g)).log = S.log) ∨
    (¬ StoppedFor E S.log b ∧ ∃ post, (Pkg12Events01.dispatch E bubbles {}).log =
      S.log ++ ⟨g, b, b, .managed, false⟩ :: post) := by
  have hj := hi.entry
  obtain ⟨hfl, hsa, hsa'⟩ := reached_stopper E h bubbles {} hj l1
  have hov : PartOver E j b (reached E bubbles {} j b l1) := foldL_partOver E h hj l1 _ hi.imm (.inr hf)
  simp only
  by_cases hsb : (reached E bubbles {} j b l1).stop = true ∧ (reached E bubbles {} j b l1).stoppedAt = some b
  · refine .inl ⟨hsa' rfl b hsb.2, ?_⟩
    unfold invokeI
    rw [ite_eq_right (by simp [hi.imm])]
    simp only [Bool.false_eq_true, ite_false, invoke, and_self, ite_true]
    rw [ddel_stopped E j b (st := { (reached E bubbles {} j b l1) with threw := false }) hsb.1 hsb.2]
    simp [hsb.2]
  · have hst : StoppedFor E (reached E bubbles {} j b l1).log b →
        (reached E bubbles {} j b l1).stop = true := by
      rintro ⟨d, hd, _⟩
      rw [hfl.1]
      exact List.any_eq_true.mpr ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩
    refine .inr ⟨fun hs => hsb ⟨hst hs, hsa b hs⟩, ?_⟩
    · obtain ⟨p0, hd, _⟩ := dispatch_invoked E h hi
      obtain ⟨c2, e2, _⟩ := foldL_calls E h hj false l2
        (invokeI E j b false (reached E bubbles {} j b l1) (.managed E.type false g))
      obtain ⟨_, e⟩ := invokeI_settled E h hj ⟨hov.resolve_right hsb,
        fun e => hsb ⟨hst (hsa' rfl b e), e⟩⟩ (.managed E.type false g)
      refine ⟨c2 ++ p0, ?_⟩
      rw [hd, e2, e.log, hi.imm]; simp [adds, ownCall]

/-! ## event.delegate.stop-managed -/

/-- What a call of a managed listener's handler in the bubble phase says: where it was made, that it is
    the last call of its listener, and the state after it. -/
theorem managed_call (E : Env V) (h : PathOK E.path) {bubbles : Bool} {s : Slots}
    {p q : List (Call V)} {c : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ c :: q)
    (hk : c.kind = .managed) (hc : c.capture = false) : ∃ j l1 l2 R,
      Invoked E bubbles s j c.at_ l1 (.managed E.type false c.h) l2 ∧
      p = (reached E bubbles s j c.at_ l1).log ++ R ∧
      (invokeI E j c.at_ false (reached E bubbles s j c.at_ l1) (.managed E.type false c.h)).log = p ++ [c] ∧
      Settled E j c.at_ (invokeI E j c.at_ false (reached E bubbles s j c.at_ l1)
        (.managed E.type false c.h)) ∧
      ¬ StoppedFor E (reached E bubbles s j c.at_ l1).log c.at_ ∧
      ((reached E bubbles s j c.at_ l1).stop = false → R.any (stopsB E.fx) = false) := by
  obtain ⟨j, b, l1, l, l2, p1, q1, q2, hi, hp, hq, hl, _⟩ := dispatch_locate E h bubbles s hlog hc
  have hj := hi.entry
  obtain ⟨R, M, e, hR, _, hM, _⟩ := invokeI_adds E h hj false (reached E bubbles s j b l1) l
  have e1 : R ++ M = p1 ++ c :: q1 := by
    have := e.log
    rw [hl] at this
    exact (List.append_cancel_left this).symm
  have hcR : c ∉ R := fun hm => by rw [(hR c hm).1] at hk; cases hk
  have hcM : c ∈ M := by
    have : c ∈ R ++ M := by rw [e1]; simp
    exact (List.mem_append.mp this).resolve_left hcR
  have hown : M = ownCall E b false l := by
    rcases hM with rfl | hM
    · cases hcM
    · exact hM
  rw [hown] at hcM
  obtain ⟨a1, _, _, a4⟩ := mem_ownCall hcM
  have hlm : l = .managed E.type false c.h := by
    rcases a4 with ⟨a4, _⟩ | ⟨_, a4⟩
    · rw [hk] at a4; cases a4
    · exact a4
  subst a1
  subst hlm
  have hM1 : M = [c] := by
    rw [hown] at *
    rcases ownCall_one E c.at_ false (.managed E.type false c.h) with e' | ⟨x, e'⟩
    · rw [e'] at hcM; cases hcM
    · rw [e'] at hcM ⊢; simp at hcM; rw [hcM]
  rw [hM1] at e1
  have hpR : p1 = R ∧ q1 = [] := by
    rcases List.eq_nil_or_concat q1 with rfl | ⟨q', x, rfl⟩
    · have := List.append_inj' e1 rfl; exact ⟨this.1.symm, rfl⟩
    · exfalso
      have : R ++ [c] = (p1 ++ c :: q') ++ [x] := by rw [e1]; simp
      have := (List.append_inj' this rfl).1
      exact hcR (by rw [this]; simp)
  obtain ⟨rfl, rfl⟩ := hpR
  obtain ⟨hfl, hsa, _⟩ := reached_stopper E h bubbles s hj l1
  have hsb : ¬ ((reached E bubbles s j c.at_ l1).stop = true ∧
      (reached E bubbles s j c.at_ l1).stoppedAt = some c.at_) := by
    intro hsb
    have : (invokeI E j c.at_ false (reached E bubbles s j c.at_ l1) (.managed E.type false c.h)).log =
        (reached E bubbles s j c.at_ l1).log := by
      unfold invokeI
      rw [ite_eq_right (by simp [hi.imm])]
      simp only [Bool.false_eq_true, ite_false, invoke, and_self, ite_true]
      rw [ddel_stopped E j c.at_ (st := { (reached E bubbles s j c.at_ l1) with threw := false }) hsb.1 hsb.2]
      simp [hsb.2]
    rw [this] at hl; simp at hl
  obtain ⟨k, _, _, _, _, e2, e3⟩ := invokeI_managed E h hj _ c.h hi.imm hsb
  have hdel : ∀ x ∈ walkCalls E (tgtAt E.path j) c.at_ (reached E bubbles s j c.at_ l1).stop
      (seg E.path k j), x.kind = .delegated := fun x hx => (mem_walkCalls hx).2.1
  generalize walkCalls E (tgtAt E.path j) c.at_ (reached E bubbles s j c.at_ l1).stop (seg E.path k j) = R'
    at e2 e3 hdel
  rw [hl] at e2
  have e4 := List.append_cancel_left e2
  cases hno : (R'.any (throwsB E.fx) || (!(reached E bubbles s j c.at_ l1).stop && R'.any (stopsB E.fx))) with
  | true =>
    exfalso
    rw [hno] at e4
    simp only [ite_true, List.append_nil] at e4
    have := hdel c (by rw [← e4]; simp)
    rw [hk] at this; cases this
  | false =>
    rw [hno] at e4
    simp only [Bool.false_eq_true, ite_false] at e4
    have hRR := (List.append_inj' e4 rfl).1
    subst hRR
    refine ⟨j, l1, l2, p1, hi, hp, by rw [hl, hp]; simp, e3 hno, fun hs => ?_, fun hst => ?_⟩
    · obtain ⟨d, hd, _⟩ := hs
      refine hsb ⟨?_, hsa _ ⟨d, hd, by assumption⟩⟩
      rw [hfl.1]
      exact List.any_eq_true.mpr ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩
    · rw [hst] at hno
      simp only [Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at hno
      exact hno.2

/-- The calls after a call of a managed listener's handler in the bubble phase: those of the later
    listeners of the node, in the order in which they were added, up to the first that calls
    `stopImmediatePropagation()`; then those of nodes further out, if propagation was not stopped. -/
theorem managed_call_after (E : Env V) (h : PathOK E.path) {bubbles : Bool} {s : Slots}
    {p q : List (Call V)} {c : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ c :: q)
    (hk : c.kind = .managed) (hc : c.capture = false) : ∃ j l1 l2 post,
      Invoked E bubbles s j c.at_ l1 (.managed E.type false c.h) l2 ∧
      q = (if (p ++ [c]).any (immB E.fx) then [] else
        upTo (immB E.fx) (l2.flatMap (ownCall E c.at_ false))) ++ post ∧
      (∀ x ∈ post, ∃ k, j < k ∧ (nodesOf E.path)[k]? = some x.at_) ∧
      ((p ++ [c]).any (stopsB E.fx) = true → post = []) := by
  obtain ⟨j, l1, l2, R, hi, hp, hl, hset, _⟩ := managed_call E h hlog hk hc
  have hj := hi.entry
  obtain ⟨post, hd, hpost, hstop⟩ := dispatch_invoked E h hi
  have hfl := invokeI_flags E h hj false _ (.managed E.type false c.h)
    (reached_stopper E h bubbles s hj l1).1
  have hfl2 := fold_keeps (P := Flags E) E false (fun st l => invokeI_flags E h hj false st l) l2 _ hfl
  have e := foldL_settled E h hj l2 hset
  rw [hl, hfl.2, hl] at e
  refine ⟨j, l1, l2, post, hi, ?_, fun x hx => (hpost x hx).1, fun hs => hstop ?_⟩
  · rw [hd, e, List.append_assoc, List.append_assoc] at hlog
    have := List.append_cancel_left hlog
    simp only [List.singleton_append, List.cons.injEq, true_and] at this
    exact this.symm
  · rw [hfl2.1, e, List.any_append, hs]; rfl

/-- **When a delegated handler stops propagation, no bubble-phase managed listener of the node that ran it
    calls its handler** (event.delegate.stop-managed, first sentence). `d` is the first call of the
    dispatch that stops propagation, so no earlier listener of the node had stopped it; it is the call of
    a delegated handler, made by a listener of `d.at_`: a managed listener, or the delegation listener of a
    mount target. It holds from any slots, so also for an Event object that is dispatched again. -/
theorem stop_managed_none (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {d : Call V}
    (hd : (Pkg12Events01.dispatch E bubbles s).log.find? (stopsB E.fx) = some d)
    (hk : d.kind = .delegated) :
    ∀ c ∈ (Pkg12Events01.dispatch E bubbles s).log, c.kind = .managed → c.capture = false →
      c.at_ ≠ d.at_ := by
  intro c hc hck hcc hat
  obtain ⟨p, q, hlog⟩ := List.append_of_mem hc
  obtain ⟨j, l1, l2, R, hi, hp, _, _, hns, hR⟩ := managed_call E h hlog hck hcc
  obtain ⟨j', _, l2', post, hi', hq, hpost, _⟩ := managed_call_after E h hlog hck hcc
  have hjj : j' = j := inj_of h.nodup hi'.entry hi.entry
  subst hjj
  have hj := hi.entry
  have hfl := (reached_stopper E h bubbles s hj l1).1
  have hd0 := hd
  rw [hlog, hp, List.append_assoc, List.find?_append] at hd
  cases hf : (reached E bubbles s j' c.at_ l1).log.find? (stopsB E.fx) with
  | some x =>
    rw [hf] at hd
    simp only [Option.some_or, Option.some.injEq] at hd
    subst hd
    exact hns ⟨x, hf, hk, hat.symm⟩
  | none =>
    rw [hf, Option.none_or] at hd
    have hst : (reached E bubbles s j' c.at_ l1).stop = false := by
      rw [hfl.1]
      rw [List.find?_eq_none] at hf
      exact List.any_eq_false.mpr hf
    rw [List.find?_append, find_none (hR hst), Option.none_or, List.find?_cons] at hd
    split at hd
    · cases hd; rw [hck] at hk; cases hk
    · -- the first stop is after the call
      have hm := List.mem_of_find?_eq_some hd
      rw [hq] at hm
      rcases List.mem_append.mp hm with hm | hm
      · split at hm
        · cases hm
        · obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp (mem_upTo hm)
          obtain ⟨_, _, _, a4⟩ := mem_ownCall hl
          rcases a4 with ⟨a4, _⟩ | ⟨a4, _⟩ <;> rw [hk] at a4 <;> cases a4
      · obtain ⟨k, hlt, hk'⟩ := hpost d hm
        rw [← hat] at hk'
        have := inj_of h.nodup hk' hj
        omega

/-- **When the handler of a managed listener stops propagation, the other listeners of its node still run,
    and nothing else** (event.delegate.stop-managed, second sentence), in the bubble phase and in the
    capture phase, as for native listeners. The calls after the call `c` of the handler are exactly those
    of the listeners of the node that were added later, for the type and the phase, native and managed, in
    their order, up to the first that calls `stopImmediatePropagation()`; there are none when the handler,
    or a call before it, called `stopImmediatePropagation()`. -/
theorem stop_managed_others (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots)
    {p q : List (Call V)} {c : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ c :: q)
    (hk : c.kind = .managed) (hs : stopsB E.fx c = true) : ∃ l1 l2,
      (E.nd c.at_).listeners = l1 ++ .managed E.type c.capture c.h :: l2 ∧
      q = if (p ++ [c]).any (immB E.fx) then [] else
        upTo (immB E.fx) (l2.flatMap (ownCall E c.at_ c.capture)) := by
  have hany : (p ++ [c]).any (stopsB E.fx) = true := by simp [hs]
  cases hc : c.capture with
  | false =>
    obtain ⟨j, l1, l2, post, hi, hq, _, hpost⟩ := managed_call_after E h hlog hk hc
    exact ⟨l1, l2, hi.lis, by rw [hq, hpost hany, List.append_nil]⟩
  | true =>
    -- the call is one of the capture phase
    obtain ⟨cs, e, hcs⟩ := foldN_calls E h false (bubbleEntries E.path bubbles) (afterCapture E s)
    have e' : (afterCapture E s).log ++ cs = p ++ c :: q := e.symm.trans hlog
    obtain ⟨q0, hcap, hq0⟩ : ∃ q0, (afterCapture E s).log = p ++ c :: q0 ∧ q = q0 ++ cs := by
      rcases List.append_eq_append_iff.mp e' with ⟨x, _, hx⟩ | ⟨x, hx, hy⟩
      · exfalso
        have := (hcs c (by rw [hx]; simp)).2.1
        rw [hc] at this; cases this
      · cases x with
        | nil =>
          exfalso
          have := (hcs c (by rw [← show c :: q = cs by simpa using hy]; simp)).2.1
          rw [hc] at this; cases this
        | cons y x =>
          simp only [List.cons_append, List.cons.injEq] at hy
          exact ⟨x, by rw [hx, hy.1], hy.2⟩
    have hfl : ∀ st, Flags E st → ∀ js : List Nat, Flags E (js.foldl (invokeNode E true) st) := fun st hf js =>
      nodes_keep (P := Flags E) E true (fun hj st l => invokeI_flags E h hj true st l) js st hf
    have hstart : Flags E (St.start s : St V) := ⟨rfl, rfl⟩
    -- the bubble phase does nothing
    have hcs0 : cs = [] := by
      have hst : (afterCapture E s).stop = true := by
        have := (hfl _ hstart (List.range E.path.length).reverse).1
        refine this.trans ?_
        show (afterCapture E s).log.any (stopsB E.fx) = true
        rw [hcap]; simp [hs]
      rw [foldN_stopped E false _ _ hst] at e
      simpa using e
    rw [hcs0, List.append_nil] at hq0
    subst hq0
    obtain ⟨a, j, r, p1, q1, q2, e1, e2, e3, e4, e5⟩ := fold_locate (invokeNode E true)
      (fun st j => by obtain ⟨cs, e, _⟩ := invokeNode_log E h true st j; exact ⟨cs, e⟩)
      (List.range E.path.length).reverse (St.start s) hcap (by simp [St.start])
    have hfa := hfl _ hstart a
    have h2 : (List.range E.path.length).reverse.foldl (invokeNode E true) (St.start s) =
        r.foldl (invokeNode E true) (invokeNode E true (a.foldl (invokeNode E true) (St.start s)) j) := by
      rw [e1, List.foldl_append]; rfl
    generalize a.foldl (invokeNode E true) (St.start s) = S at *
    have hstay : ∀ st' : St V, invokeNode E true S j = st' → st' ≠ S := by
      intro st' h1 h2
      rw [h1, h2] at e4; simp at e4
    cases hgo : S.stop with
    | true =>
      exact absurd (show invokeNode E true S j = S by unfold invokeNode; rw [hgo]; rfl) (hstay _ rfl)
    | false =>
      cases he : E.path[j]? with
      | none =>
        exact absurd (show invokeNode E true S j = S by unfold invokeNode; rw [he, hgo]; rfl) (hstay _ rfl)
      | some en =>
        have hj := node_at he
        have hnode : invokeNode E true S j = (E.nd en.node).listeners.foldl (invokeI E j en.node true) S := by
          unfold invokeNode; rw [he, hgo]; rfl
        rw [hnode, ← List.append_assoc] at e4
        obtain ⟨l1, l, l2, p2, q3, q4, f1, f2, f3, f4, f5⟩ := fold_locate (invokeI E j en.node true)
          (invokeI_grow E h hj true) _ _ e4 (by simp)
        have h3 : (E.nd en.node).listeners.foldl (invokeI E j en.node true) S =
            l2.foldl (invokeI E j en.node true)
              (invokeI E j en.node true (l1.foldl (invokeI E j en.node true) S) l) := by
          rw [f1, List.foldl_append]; rfl
        have hfT := fold_keeps (P := Flags E) E true (fun st l => invokeI_flags E h hj true st l) l1 S hfa
        generalize l1.foldl (invokeI E j en.node true) S = T at *
        have hTi : T.imm = false := by
          cases hi : T.imm with
          | false => rfl
          | true =>
            have : invokeI E j en.node true T l = T := by unfold invokeI; rw [hi]; rfl
            rw [this] at f4; simp at f4
        have hone := foldL_capture E h hj [l] T
        simp only [List.foldl_cons, List.foldl_nil, hTi, Bool.false_eq_true, ite_false, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hone
        have hown : upTo (immB E.fx) (ownCall E en.node true l) = p2 ++ c :: q3 := by
          rw [f4] at hone; exact (List.append_cancel_left hone).symm
        have hcown : c ∈ ownCall E en.node true l := mem_upTo (by rw [hown]; simp)
        obtain ⟨b1, _, _, b4⟩ := mem_ownCall hcown
        have hl : l = .managed E.type true c.h := by
          rcases b4 with ⟨b4, _⟩ | ⟨_, b4⟩
          · rw [hk] at b4; cases b4
          · exact b4
        have hsing : p2 = [] ∧ q3 = [] := by
          have hlen : (upTo (immB E.fx) (ownCall E en.node true l)).length ≤ 1 := by
            rcases ownCall_one E en.node true l with e' | ⟨x, e'⟩ <;> rw [e'] <;> simp [upTo]
          rw [hown] at hlen
          simp only [List.length_append, List.length_cons] at hlen
          exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
        obtain ⟨rfl, rfl⟩ := hsing
        have hfU := invokeI_flags E h hj true T l hfT
        have hp : p = T.log := by rw [e2, f2]; simp
        have hUlog : (invokeI E j en.node true T l).log = p ++ [c] := by rw [f4, hp]; simp
        -- the later nodes of the capture phase do nothing
        have hq2 : q2 = [] := by
          have hst : (invokeNode E true S j).stop = true := by
            have h1 := (nodes_keep (P := Flags E) E true
              (fun hj st l => invokeI_flags E h hj true st l) [j] S hfa).1
            refine h1.trans ?_
            show (invokeNode E true S j).log.any (stopsB E.fx) = true
            rw [hnode, f5, hUlog, List.any_append, hany]; rfl
          rw [h2, foldN_stopped E true r _ hst] at e5
          simpa using e5
        have hlater := foldL_capture E h hj l2 (invokeI E j en.node true T l)
        rw [hfU.2, hUlog] at hlater
        refine ⟨l1, l2, by rw [b1, f1, hl], ?_⟩
        rw [e3, hq2, List.append_nil, f3, List.nil_append, b1]
        rw [h3, hlater, hUlog] at f5
        exact (List.append_cancel_left f5).symm

/-! ## event.delegate.after-native -/

/-- The calls before the entry `j` in the bubble phase: those of the capture phase, and those of listeners
    of entries before `j`. A call that is not delegated is made on the node of its listener. -/
theorem before_calls (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) (j : Nat) :
    ∀ c ∈ (before E bubbles s j).log, (c.capture = true ∨ ∃ i < j, (nodesOf E.path)[i]? = some c.at_) ∧
      (c.kind ≠ .delegated → c.node = c.at_) := by
  obtain ⟨cs, e, hcs⟩ := foldN_calls E h false ((bubbleEntries E.path bubbles).filter (· < j))
    (afterCapture E s)
  intro c hc
  have hc' : c ∈ (afterCapture E s).log ++ cs := by rw [← e]; exact hc
  rcases List.mem_append.mp hc' with hc' | hc'
  · obtain ⟨a1, a2⟩ := afterCapture_calls E h s c hc'; exact ⟨.inl a1, a2⟩
  · obtain ⟨⟨i, hi, a1⟩, _, a3⟩ := hcs c hc'
    exact ⟨.inr ⟨i, by simpa using (List.mem_filter.mp hi).2, a1⟩, a3⟩

/-- **When a delegated handler runs, relative to the native listeners** (event.delegate.after-native). A
    delegated call `d` is made by a listener `l` of the node `d.at_`, the entry `k` of the path, further
    out than the node `d.node` whose handler it is; `l` is a delegation listener, or a bubble-phase
    managed listener. The native listeners that the dispatch calls before `d` are those of the capture
    phase, those of the nodes before `d.at_`, and those that `d.at_` has before `l`; the ones that it calls
    after `d` are bubble-phase listeners of nodes further out than `d.at_`, and those that `d.at_` has
    after `l`. -/
theorem after_native (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots)
    {p q : List (Call V)} {d : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ d :: q)
    (hk : d.kind = .delegated) : ∃ (k : Nat) (l1 : List (Lis V)) (l : Lis V) (l2 : List (Lis V)),
      (nodesOf E.path)[k]? = some d.at_ ∧
      (E.nd d.at_).listeners = l1 ++ l :: l2 ∧ isBoundary E.type l ∧
      (∃ i < k, (nodesOf E.path)[i]? = some d.node) ∧
      (∀ n ∈ p, n.kind = .native → n.capture = true ∨ (∃ i < k, (nodesOf E.path)[i]? = some n.node) ∨
        (n.node = d.at_ ∧ .native E.type false n.h ∈ l1)) ∧
      (∀ n ∈ q, n.kind = .native → n.capture = false ∧ ((∃ i : Nat, k < i ∧ (nodesOf E.path)[i]? = some n.node) ∨
        (n.node = d.at_ ∧ .native E.type false n.h ∈ l2))) := by
  have hdc : d.capture = false := by
    obtain ⟨c1, e1, p1⟩ := foldN_calls E h false (bubbleEntries E.path bubbles) (afterCapture E s)
    have hm : d ∈ (afterCapture E s).log ++ c1 := by
      rw [← e1]
      show d ∈ (Pkg12Events01.dispatch E bubbles s).log
      rw [hlog]; simp
    rcases List.mem_append.mp hm with hm | hm
    · exfalso
      have := afterCapture_dn E h s
      simp only [dn, dcalls, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq] at this
      exact this d hm hk
    · exact (p1 d hm).2.1
  obtain ⟨j, b, l1, l, l2, p1, q1, q2, hi, hp, hq, hl, hd⟩ := dispatch_locate E h bubbles s hlog hdc
  have hj := hi.entry
  obtain ⟨R, M, e, hR, hb, hM, _⟩ := invokeI_adds E h hj false (reached E bubbles s j b l1) l
  have e1 : R ++ M = p1 ++ d :: q1 := by
    have := e.log
    rw [hl] at this
    exact (List.append_cancel_left this).symm
  have hown : ∀ c ∈ M, c.kind ≠ .delegated ∧ (c.kind = .native → ∃ t c' g, l = .native t c' g) := by
    intro c hc
    rcases hM with rfl | rfl
    · cases hc
    · obtain ⟨_, _, _, a4⟩ := mem_ownCall hc
      rcases a4 with ⟨a4, a5⟩ | ⟨a4, a5⟩
      · exact ⟨by simp [a4], fun _ => ⟨_, _, _, a5⟩⟩
      · exact ⟨by simp [a4], fun k => by rw [a4] at k; cases k⟩
  have hdR : d ∈ R := by
    have : d ∈ R ++ M := by rw [e1]; simp
    exact (List.mem_append.mp this).resolve_right (fun hm => (hown d hm).1 hk)
  have hbl : isBoundary E.type l := by
    rcases hb with rfl | hb
    · cases hdR
    · exact hb.2
  obtain ⟨_, _, hat, _, hin⟩ := hR d hdR
  -- the listener itself calls no native handler
  have hnone : ∀ n ∈ p1 ++ d :: q1, n.kind ≠ .native := by
    intro n hn hnk
    rw [← e1] at hn
    rcases List.mem_append.mp hn with hn | hn
    · rw [(hR n hn).1] at hnk; cases hnk
    · obtain ⟨_, _, _, rfl⟩ := (hown n hn).2 hnk; exact hbl
  obtain ⟨post, hd', hpost, _⟩ := dispatch_invoked E h hi
  obtain ⟨c2, e2, hc2⟩ := foldL_calls E h hj false l2
    (invokeI E j b false (reached E bubbles s j b l1) l)
  obtain ⟨c1, e3, hc1⟩ := foldL_calls E h hj false l1 (before E bubbles s j)
  have hq2 : q2 = c2 ++ post := by
    rw [hd, e2, List.append_assoc] at hd'
    exact List.append_cancel_left hd'
  subst hat
  refine ⟨j, l1, l, l2, hj, hi.lis, hbl, hin, fun n hn hnk => ?_, fun n hn hnk => ?_⟩
  · have hnd : n.kind ≠ .delegated := by rw [hnk]; simp
    rw [hp] at hn
    rcases List.mem_append.mp hn with hn | hn
    · unfold reached at hn
      rw [e3] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨a1, a2⟩ := before_calls E h bubbles s j n hn
        rw [a2 hnd]
        exact a1.imp id .inl
      · obtain ⟨_, _, a3, a4⟩ := hc1 n hn
        exact .inr (.inr ⟨a3 hnd, a4 hnk⟩)
    · exact absurd hnk (hnone n (List.mem_append_left _ hn))
  · have hnd : n.kind ≠ .delegated := by rw [hnk]; simp
    rw [hq, hq2] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact absurd hnk (hnone n (by simp [hn]))
    · rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨_, a2, a3, a4⟩ := hc2 n hn
        exact ⟨a2, .inr ⟨a3 hnd, a4 hnk⟩⟩
      · obtain ⟨⟨k, hk1, hk2⟩, a2, a3⟩ := hpost n hn
        exact ⟨a2, .inl ⟨k, hk1, by rw [a3 hnd]; exact hk2⟩⟩

/-- **The delegated handlers of the nodes below a delegation root run after the native listeners of these
    nodes, in both phases** (event.delegate.after-native, first sentence): when no node before the entry
    `r` of the path has a bubble-phase managed listener or a delegation listener for the type, every native
    listener of an entry before `r` that the dispatch calls is called before every delegated handler. -/
theorem after_native_root (E : Env V) (h : PathOK E.path) (bubbles : Bool) (s : Slots) {r : Nat}
    (hr : ∀ i < r, ∀ x, (nodesOf E.path)[i]? = some x → ∀ l ∈ (E.nd x).listeners, ¬ isBoundary E.type l)
    {p q : List (Call V)} {d : Call V} (hlog : (Pkg12Events01.dispatch E bubbles s).log = p ++ d :: q)
    (hk : d.kind = .delegated) :
    ∀ n ∈ q, n.kind = .native → ∀ i < r, (nodesOf E.path)[i]? ≠ some n.node := by
  obtain ⟨k, l1, l, l2, h1, h2, h3, _, _, h6⟩ := after_native E h bubbles s hlog hk
  have hrk : r ≤ k := by
    rcases Nat.lt_or_ge k r with hlt | hge
    · exact absurd h3 (hr k hlt _ h1 l (by rw [h2]; simp))
    · exact hge
  intro n hn hnk i hi hx
  rcases (h6 n hn hnk).2 with ⟨m, hm, hx'⟩ | ⟨hx', _⟩
  · have := inj_of h.nodup hx hx'; omega
  · rw [hx'] at hx
    have := inj_of h.nodup hx h1; omega

end SvelteRender.Pkg12Events02
