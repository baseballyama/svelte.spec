/-
  Annex D.6 (SvelteRender), work package 12-events-01: `composedPath()` and DispatchDelegated on one
  event path (sec-dispatchdelegated).

  `composedPath_eq` computes `composedPath()` of the DOM on a path without a slot in a closed tree:
  the entries after the last closed shadow root before the current one (`cstart`). `ddel_cases` then
  describes one DispatchDelegated by indices of the whole path: nothing (steps 2 and 9), only the
  slot (step 7.b), or the walk from `absStart` to the boundary.
-/
import SvelteRender.Pkg12Events01

namespace SvelteRender.Pkg12Events01

open SvelteRender.BindEvents (Lis Call CallKind)

variable {V : Type}

/-- The facts about event paths that DispatchDelegated relies on: the nodes are distinct, no
    slottable is assigned to a slot of a closed shadow tree, only the Window follows the document,
    and the host of a ShadowRoot is neither. `eventPath_ok` proves them for every document. -/
structure PathOK (path : List PEntry) : Prop where
  nodup : (nodesOf path).Nodup
  noSlot : ∀ e ∈ path, e.closedSlot = false
  tail : ∀ {i j x y : Nat}, (nodesOf path)[i]? = some x → (nodesOf path)[j]? = some y → isGlobal x = true →
    i < j → y = 1
  closedNext : ∀ {i : Nat} {e : PEntry} {y : Nat}, path[i]? = some e → e.closedRoot = true →
    (nodesOf path)[i + 1]? = some y → isGlobal y = false

/-- The first entry of the path that a listener of the entry `j` sees: the one after the last closed
    shadow root before `j` (sec-dispatchdelegated step 4). -/
def cstart (path : List PEntry) : Nat → Nat
  | 0 => 0
  | j + 1 => if (path[j]?.map (·.closedRoot)).getD false then j + 1 else cstart path j

theorem cstart_le (path : List PEntry) : ∀ j, cstart path j ≤ j
  | 0 => Nat.le_refl _
  | j + 1 => by
    simp only [cstart]
    split
    · omega
    · have := cstart_le path j; omega

theorem cstart_mono (path : List PEntry) {i j : Nat} (h : i ≤ j) : cstart path i ≤ cstart path j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij; exact Nat.le_refl _
    · have := ih (by omega)
      simp only [cstart]
      split
      · have := cstart_le path i; omega
      · exact this

/-- Entries between which there is no closed shadow root see each other. -/
theorem cstart_le_of (path : List PEntry) {i : Nat} : ∀ {j : Nat}, i ≤ j →
    (∀ k e, i ≤ k → k < j → path[k]? = some e → e.closedRoot = false) → cstart path j ≤ i
  | 0, h, _ => by simp [cstart]
  | j + 1, h, hc => by
    by_cases hij : i = j + 1
    · subst hij; exact cstart_le ..
    · simp only [cstart]
      have hf : (path[j]?.map (·.closedRoot)).getD false = false := by
        cases he : path[j]? with
        | none => rfl
        | some e => simpa using hc j e (by omega) (by omega) he
      rw [hf]
      exact cstart_le_of path (by omega) (fun k e h1 h2 => hc k e h1 (by omega))

/-- The first visible entry is the first one or follows a closed shadow root. -/
theorem cstart_pred (path : List PEntry) : ∀ j, cstart path j = 0 ∨
    ∃ i e, cstart path j = i + 1 ∧ path[i]? = some e ∧ e.closedRoot = true
  | 0 => .inl rfl
  | j + 1 => by
    simp only [cstart]
    split
    · rename_i h
      cases he : path[j]? with
      | none => rw [he] at h; simp at h
      | some e => rw [he] at h; exact .inr ⟨j, e, rfl, he, by simpa using h⟩
    · exact cstart_pred path j

theorem visOut_all : ∀ (es : List PEntry) (l : Int), (∀ e ∈ es, e.closedSlot = false) →
    visOut l l es = nodesOf es
  | [], _, _ => rfl
  | e :: es, l, h => by
    have h0 := h e (List.mem_cons_self ..)
    have ih := fun l => visOut_all es l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hc : e.closedRoot
    · simp [visOut, h0, hc, ih, nodesOf]
    · have : l - 1 < l := by omega
      simp [visOut, h0, hc, ih, nodesOf, this]

theorem visIn_hidden : ∀ (es : List PEntry) (c m : Int), (∀ e ∈ es, e.closedSlot = false) → m < c →
    visIn c m es = []
  | [], _, _, _, _ => rfl
  | e :: es, c, m, h, hm => by
    have h0 := h e (List.mem_cons_self ..)
    simp only [visIn, h0, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [visIn_hidden es _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by split <;> omega)]
    rw [ite_eq_right (by split <;> omega)]
    rfl

theorem visIn_eq (path : List PEntry) (h : ∀ e ∈ path, e.closedSlot = false) (l : Int) :
    ∀ j, j ≤ path.length → visIn l l (path.take j).reverse = (nodesOf (path.take j)).drop (cstart path j)
  | 0, _ => by simp [visIn, nodesOf]
  | j + 1, hj => by
    have hjl : j < path.length := by omega
    have ih := visIn_eq path h l j (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem hjl]
    have h0 := h path[j] (List.getElem_mem hjl)
    simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, visIn, h0, Bool.false_and, Bool.false_eq_true, ite_false,
      cstart, List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
    cases hc : path[j].closedRoot
    · simp only [Bool.false_eq_true, ite_false, Int.le_refl, ite_true, ih]
      have := cstart_le path j
      simp only [nodesOf, List.map_append, List.map_cons, List.map_nil]
      rw [List.drop_append_of_le_length (by simp; omega)]
    · simp only [ite_true]
      rw [visIn_hidden _ _ _ (fun x hx => h x (List.mem_of_mem_take (List.mem_reverse.mp hx))) (by omega),
        ite_eq_right (by omega)]
      rw [List.drop_eq_nil_of_le (by simp [nodesOf]; omega)]
      rfl

/-- **`composedPath()` hides the closed shadow trees below the current node**
    (sec-dispatchdelegated step 4): on a path without a slot in a closed tree, it consists of the
    entries after the last closed shadow root before the current entry. -/
theorem composedPath_eq (path : List PEntry) (h : ∀ e ∈ path, e.closedSlot = false) (j : Nat)
    (hj : j < path.length) : composedPath path j = (nodesOf path).drop (cstart path j) := by
  unfold composedPath
  rw [visIn_eq path h 0 j (by omega),
    visOut_all _ 0 (fun x hx => h x (List.mem_of_mem_drop hx)), List.getElem?_eq_getElem hj]
  have hsplit : nodesOf path = nodesOf (path.take j) ++ (path[j].node :: nodesOf (path.drop (j + 1))) := by
    have := (List.take_append_drop j path).symm
    rw [List.drop_eq_getElem_cons hj] at this
    have h2 := congrArg nodesOf this
    simpa only [nodesOf, List.map_append, List.map_cons] using h2
  conv => rhs; rw [hsplit]
  have := cstart_le path j
  rw [List.drop_append_of_le_length (by simp [nodesOf]; omega)]
  simp

/-! ## Indices -/

theorem idxOf_of {N : List Nat} (hn : N.Nodup) {i x : Nat} (h : N[i]? = some x) : N.idxOf x = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact hn.idxOf_getElem i hi

theorem inj_of {N : List Nat} (hn : N.Nodup) {i j x : Nat} (h : N[i]? = some x) (h' : N[j]? = some x) :
    i = j := by rw [← idxOf_of hn h, idxOf_of hn h']

/-- The index of the whole path at which DispatchDelegated starts, for the boundary at the entry `j`
    and the value `h` of [[DelegationHandledAt]] (sec-dispatchdelegated, steps 5 to 7): that of the
    node in the slot when it is visible and not after the boundary, and otherwise the first visible
    entry. -/
def absStart (path : List PEntry) (j : Nat) (h : Option Nat) : Nat := match h with
  | none => cstart path j
  | some a => if cstart path j ≤ (nodesOf path).idxOf a ∧ (nodesOf path).idxOf a ≤ j then
      (nodesOf path).idxOf a else cstart path j

theorem absStart_ge (path : List PEntry) (j : Nat) (h : Option Nat) : cstart path j ≤ absStart path j h := by
  unfold absStart; split
  · exact Nat.le_refl _
  · split <;> omega

theorem absStart_le (path : List PEntry) (j : Nat) (h : Option Nat) : absStart path j h ≤ j := by
  have := cstart_le path j
  unfold absStart; split
  · exact this
  · split <;> omega

/-- The walk of step 13 without the test for the boundary, along the nodes before it. -/
def walkL (E : Env V) (tgt : Option Nat) (b : Nat) : List Nat → St V → St V
  | [], st => st
  | x :: xs, st =>
    if (dstep E tgt b x st).stop then dstep E tgt b x st else walkL E tgt b xs (dstep E tgt b x st)

theorem walk_eq (E : Env V) (tgt : Option Nat) (b : Nat) (rest : List Nat) :
    ∀ (l : List Nat) (st : St V), b ∉ l → walk E tgt b (l ++ b :: rest) st = walkL E tgt b l st
  | [], st, _ => by simp [walk, walkL]
  | x :: xs, st, h => by
    have hx : x ≠ b := fun e => h (by simp [e])
    have ih := walk_eq E tgt b rest xs (dstep E tgt b x st) (fun e => h (List.mem_cons_of_mem _ e))
    simp only [List.cons_append, walk, walkL, hx, ite_false, ih]

/-- Two states that differ at most in the slots. -/
structure Same (a b : St V) : Prop where
  log : a.log = b.log
  stop : a.stop = b.stop
  imm : a.imm = b.imm
  threw : a.threw = b.threw

theorem Same.rfl' {a : St V} : Same a a := ⟨rfl, rfl, rfl, rfl⟩

/-- The nodes that a walk from the entry `s` to the boundary at the entry `j` visits. -/
def seg (path : List PEntry) (s j : Nat) : List Nat := ((nodesOf path).take j).drop s

theorem mem_seg {path : List PEntry} {s j x : Nat} :
    x ∈ seg path s j ↔ ∃ i, s ≤ i ∧ i < j ∧ (nodesOf path)[i]? = some x := by
  unfold seg
  constructor
  · intro h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_drop, List.getElem?_take] at hk
    split at hk
    · exact ⟨s + k, by omega, by omega, hk⟩
    · simp at hk
  · rintro ⟨i, h1, h2, h3⟩
    refine List.mem_iff_getElem?.mpr ⟨i - s, ?_⟩
    rw [List.getElem?_drop, List.getElem?_take, show s + (i - s) = i by omega, ite_eq_left h2, h3]

/-- **DispatchDelegated by indices of the whole path** (sec-dispatchdelegated). It does one of three
    things: nothing, because the event was stopped at this boundary (step 2) or the start is the
    boundary (step 9); it only records the boundary, a global one, because the node of
    [[DelegationHandledAt]] is visible (step 7.b); or it walks from `absStart` to the boundary and
    records the boundary (steps 13 and 14). -/
theorem ddel_cases (E : Env V) (h : PathOK E.path) {j b : Nat} (hj : (nodesOf E.path)[j]? = some b)
    (st : St V) :
    (Same (ddel E j b st) st ∧ (ddel E j b st).handledAt = st.handledAt ∧
      ((st.stop = true ∧ st.stoppedAt = some b) ∨ absStart E.path j st.handledAt = j)) ∨
    (Same (ddel E j b st) st ∧ (ddel E j b st).handledAt = some b ∧ isGlobal b = true ∧
      ∃ a r, st.handledAt = some a ∧ (nodesOf E.path)[r]? = some a ∧ cstart E.path j ≤ r) ∨
    (∃ st0, Same st0 st ∧ absStart E.path j st.handledAt < j ∧
      Same (ddel E j b st) (walkL E (tgtAt E.path j) b (seg E.path (absStart E.path j st.handledAt) j) st0) ∧
      (ddel E j b st).handledAt = some b ∧
      (isGlobal b = true → ∀ a r, st.handledAt = some a → (nodesOf E.path)[r]? = some a →
        ¬ cstart E.path j ≤ r)) := by
  let N := nodesOf E.path
  have hjl : j < N.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjl' : j < E.path.length := by simpa [N, nodesOf] using hjl
  have hcp : composedPath E.path j = N.drop (cstart E.path j) := composedPath_eq E.path h.noSlot j hjl'
  have hcj := cstart_le E.path j
  -- the start of steps 8 to 14
  have hgo : ∀ (was : Bool) (st0 : St V) (s : Nat), Same st0 st → st0.handledAt = st.handledAt →
      cstart E.path j + s = absStart E.path j st.handledAt →
      ((Same (dgo E (tgtAt E.path j) (composedPath E.path j) b was st0 s) st ∧
        (dgo E (tgtAt E.path j) (composedPath E.path j) b was st0 s).handledAt = st.handledAt ∧
        absStart E.path j st.handledAt = j) ∨
      (absStart E.path j st.handledAt < j ∧
        Same (dgo E (tgtAt E.path j) (composedPath E.path j) b was st0 s)
          (walkL E (tgtAt E.path j) b (seg E.path (absStart E.path j st.handledAt) j) st0) ∧
        (dgo E (tgtAt E.path j) (composedPath E.path j) b was st0 s).handledAt = some b)) := by
    intro was st0 s hs hh hsum
    have hle := absStart_le E.path j st.handledAt
    have hget : (composedPath E.path j)[s]? = N[absStart E.path j st.handledAt]? := by
      rw [hcp, List.getElem?_drop, hsum]
    by_cases heq : absStart E.path j st.handledAt = j
    · left
      have : (composedPath E.path j)[s]? = some b := by rw [hget, heq]; exact hj
      unfold dgo; rw [ite_eq_left this]
      exact ⟨hs, hh, heq⟩
    · right
      have hne : ¬ (composedPath E.path j)[s]? = some b := by
        rw [hget]; intro e; exact heq (inj_of h.nodup e hj)
      have hdrop : (composedPath E.path j).drop s =
          seg E.path (absStart E.path j st.handledAt) j ++ b :: N.drop (j + 1) := by
        rw [hcp, List.drop_drop, hsum]
        have h1 : N = N.take j ++ (b :: N.drop (j + 1)) := by
          have := (List.take_append_drop j N).symm
          rw [List.drop_eq_getElem_cons hjl] at this
          rwa [(List.getElem?_eq_some_iff.mp hj).2] at this
        conv => lhs; rw [h1]
        rw [List.drop_append_of_le_length (by simp; omega)]
        rfl
      have hnb : b ∉ seg E.path (absStart E.path j st.handledAt) j := by
        intro hm
        obtain ⟨i, _, h2, h3⟩ := mem_seg.mp hm
        have := inj_of h.nodup h3 hj
        omega
      unfold dgo; rw [ite_eq_right hne, hdrop, walk_eq E _ b _ _ _ hnb]
      exact ⟨by omega, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  unfold ddel
  by_cases hsb : (st.stop && st.stoppedAt == some b) = true
  · rw [ite_eq_left hsb]
    simp only [Bool.and_eq_true, beq_iff_eq] at hsb
    exact .inl ⟨Same.rfl', rfl, .inl hsb⟩
  · rw [ite_eq_right hsb]
    have hs0 : Same (if st.stop = true then st else { st with stoppedAt := none }) st := by
      split
      · exact Same.rfl'
      · exact ⟨rfl, rfl, rfl, rfl⟩
    have hh0 : (if st.stop = true then st else { st with stoppedAt := none } : St V).handledAt = st.handledAt := by
      split <;> rfl
    generalize hst0 : (if st.stop = true then st else { st with stoppedAt := none } : St V) = st0 at hs0 hh0
  
    have hcb : (composedPath E.path j).contains b = true := by
      rw [hcp, List.contains_iff_mem]
      refine List.mem_iff_getElem?.mpr ⟨j - cstart E.path j, ?_⟩
      rw [List.getElem?_drop, show cstart E.path j + (j - cstart E.path j) = j by omega]; exact hj
    have hidx : ∀ r x, N[r]? = some x → cstart E.path j ≤ r →
        (composedPath E.path j).idxOf x = r - cstart E.path j := by
      intro r x hr hle
      apply idxOf_of (by rw [hcp]; exact h.nodup.sublist (List.drop_sublist ..))
      rw [hcp, List.getElem?_drop, show cstart E.path j + (r - cstart E.path j) = r by omega]; exact hr
    cases hha : st.handledAt with
    | none =>
      simp only
      rcases hgo st.stop st0 0 hs0 hh0 (by rw [hha]; rfl) with ⟨a, b', c⟩ | ⟨a, b', c⟩
      · rw [hha] at b' c; exact .inl ⟨a, b', .inr c⟩
      · rw [hha] at a b'
        exact .inr (.inr ⟨st0, hs0, a, b', c, by simp⟩)
    | some a =>
      simp only [hcb, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hvis : (composedPath E.path j).contains a = true
      · -- the node of the slot is visible
        have hm : a ∈ N.drop (cstart E.path j) := by rw [← hcp]; exact List.contains_iff_mem.mp hvis
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
        rw [List.getElem?_drop] at hk
        have hia : (nodesOf E.path).idxOf a = cstart E.path j + k := idxOf_of h.nodup hk
        by_cases hg : isGlobal b = true
        · rw [ite_eq_left (by rw [hvis, hg]; rfl)]
          exact .inr (.inl ⟨⟨hs0.log, hs0.stop, hs0.imm, hs0.threw⟩, rfl, hg, a, _, rfl, hk, by omega⟩)
        · rw [ite_eq_right (by simp [hg])]
          have hsi : cstart E.path j + startIndex (composedPath E.path j) b a =
              absStart E.path j st.handledAt := by
            rw [hha]
            unfold startIndex absStart
            simp only [hvis, Bool.true_and, hidx _ _ hk (by omega), hidx _ _ hj hcj, hia, decide_eq_true_eq]
            split
            · rw [ite_eq_left (by omega)]; omega
            · rw [ite_eq_right (by omega)]; omega
          rcases hgo st.stop st0 _ hs0 hh0 hsi with ⟨x, y, z⟩ | ⟨x, y, z⟩
          · rw [hha] at y z; exact .inl ⟨x, y, .inr z⟩
          · rw [hha] at x y
            exact .inr (.inr ⟨st0, hs0, x, y, z, fun e => absurd e hg⟩)
      · rw [ite_eq_right (by simp only [hvis, Bool.false_and]; simp)]
        have hnv : ∀ r, N[r]? = some a → ¬ cstart E.path j ≤ r := by
          intro r hr hle
          apply hvis
          rw [hcp, List.contains_iff_mem]
          refine List.mem_iff_getElem?.mpr ⟨r - cstart E.path j, ?_⟩
          rw [List.getElem?_drop, show cstart E.path j + (r - cstart E.path j) = r by omega]; exact hr
        have hsi : cstart E.path j + startIndex (composedPath E.path j) b a =
            absStart E.path j st.handledAt := by
          rw [hha]
          unfold startIndex absStart
          have hf : (composedPath E.path j).contains a = false := by simpa using hvis
          simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [ite_eq_right]
          rintro ⟨h1, h2⟩
          have hlt : N.idxOf a < N.length := by
            show (nodesOf E.path).idxOf a < N.length
            omega
          refine hnv _ (List.getElem?_eq_some_iff.mpr ⟨hlt, List.getElem_idxOf hlt⟩) h1
        rcases hgo st.stop st0 _ hs0 hh0 hsi with ⟨x, y, z⟩ | ⟨x, y, z⟩
        · rw [hha] at y z; exact .inl ⟨x, y, .inr z⟩
        · rw [hha] at x y
          refine .inr (.inr ⟨st0, hs0, x, y, z, ?_⟩)
          intro _ a' r e hr
          cases e
          exact hnv r hr

end SvelteRender.Pkg12Events01
