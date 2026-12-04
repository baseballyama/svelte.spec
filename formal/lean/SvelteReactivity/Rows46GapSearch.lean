/-
  Annex D.1, chapters 04 and 06 on the machine, second part (sec-annex-d-lean-rows-04-06-gaps): the
  equality warning of `includes`, `indexOf` and `lastIndexOf` with a `fromIndex`
  (state.dev.equality-array-methods, state.dev.equality-array-methods-range).

  `Rows46Dev.lean` proved the warning for `includes` without `fromIndex`; `indexOf` and
  `lastIndexOf` were covered only by `devSearch_result` (the result is unchanged) and by the
  definition of the scanned indices (`scanned`). Here each method is ECMA-262 over the proxy
  (`searchA`: the indices that the method itself visits, `methodRange`, ECMA-262 23.1.3.16, 23.1.3.17
  and 23.1.3.20), followed by the check over `scanned`. For an array state proxy whose indices hold
  state proxies and an item that is the target of a state proxy (`target_identity`):

  * `searchA_not_found`: the method itself returns `-1` (`includes`: `false`), reads only, and
    changes no source;
  * `search_target_iff`: the method returns `-1` (not found), changes no source, and the memory gets
    exactly one `state_proxy_equality_mismatch` exactly when an index of `scanned` holds a proxy whose
    target is the item: the two ranges are different, and the warning depends only on the second;
  * corollaries that show the difference: `indexOf(item, f)` with `f < 0` warns for an element that
    the method does not visit (`indexOf_negative_ranges`), `includes(item, f)` warns for an element
    before `f` (`includes_from_ranges`), `lastIndexOf(item, f)` never warns for an element after `f`
    (`lastIndexOf_after_ranges`), and `indexOf(item, f)` never warns for an element before `f ≥ 0`
    (`indexOf_before_ranges`), each with `search_target_warns` or `search_target_quiet`;
  * `treach_search_target`: the same for an event handler on the machine, in every state that
    programs reach with teardowns: the memory cell of the state it leaves holds the memory with the
    warning exactly in that case, and the other sources are unchanged.

  The values of the `length` and of the elements are those of their sources as the memory resolves
  them (`M.resolve`): a source that a first read created (step 4.a of sec-stateproxyget) and that no
  Set has written since holds its initial value, a state proxy of the element (sec-createsource).

  Simplifications: the elements are assumed to have sources (as after a first read, step 4.a of
  sec-stateproxyget) holding state proxies; `fromIndex` is an integer; whether a component has been
  mounted is a flag.

  Clause references: sec-state-dev-equality, sec-unwrap, sec-stateproxyget, sec-strictequals,
  state.dev.equality-array-methods, state.dev.equality-array-methods-range, state.proxy.identity.
-/
import SvelteReactivity.Rows46GapTop

namespace SvelteReactivity.StateExt.Rows46Gap

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.StateExt.TD
  SvelteReactivity.StateExt.Rows46

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P]

/-- The start index of `includes` and `indexOf` (ECMA-262 23.1.3.16 steps 4 to 10, 23.1.3.17 steps 4
  to 10): `fromIndex`, counted from the end when negative, and 0 when absent
  (state.dev.equality-array-methods-range). -/
def fromStart (n : Nat) (fi : Option Int) : Nat :=
  match fi with
  | none => 0
  | some f => if 0 ≤ f then f.toNat else ((n : Int) + f).toNat

/-- The indices that the method itself visits, in order (ECMA-262 23.1.3.16 `includes`, 23.1.3.17
  `indexOf`, 23.1.3.20 `lastIndexOf`), for the length `n` and an integer `fromIndex`; for
  `lastIndexOf`, an absent `fromIndex` is `n - 1`, as the reference passes it
  (state.dev.equality-array-methods). -/
def methodRange (m : Search) (n : Nat) (fi : Option Int) : List Nat :=
  match m with
  | .includes => List.range' (fromStart n fi) (n - fromStart n fi)
  | .indexOf => List.range' (fromStart n fi) (n - fromStart n fi)
  | .lastIndexOf =>
    let k : Int := match fi with
      | none => (n : Int) - 1
      | some f => if 0 ≤ f then min f ((n : Int) - 1) else (n : Int) + f
    if k < 0 then [] else (List.range (k.toNat + 1)).reverse

/-- The method over the array (ECMA-262 23.1.3.16, 23.1.3.17, 23.1.3.20): the length, the values of
  the indices it visits read with [[Get]] (sec-stateproxyget), and the first of them that is
  StrictEquals to the item (SameValueZero is the same for objects); the index found or `-1`
  (for `includes`, whether it is not `-1`), whether it found the item, and the length. -/
def searchA (E : Env P) (o item : XJ P) (m : Search) (fi : Option Int) : M P (Int × Bool × Nat) :=
  M.bind (aLen E o) (fun n => M.bind (readAll E o (methodRange m n fi)) (fun xs =>
    match ((methodRange m n fi).zip xs).find? (fun p => xjEq E.O p.2 item) with
    | some (j, _) => M.pure ((j : Int), true, n)
    | none => M.pure (-1, false, n)))

theorem fromStart_mem {n : Nat} {fi : Option Int} {j : Nat}
    (hj : j ∈ List.range' (fromStart n fi) (n - fromStart n fi)) : j < n := by
  rw [List.mem_range'_1] at hj; omega

/-- Every index that the method visits is below the length. -/
theorem methodRange_lt (m : Search) (n : Nat) (fi : Option Int) : ∀ j ∈ methodRange m n fi, j < n := by
  intro j hj
  cases m with
  | includes => exact fromStart_mem hj
  | indexOf => exact fromStart_mem hj
  | lastIndexOf =>
    unfold methodRange at hj
    cases fi with
    | none =>
      simp only at hj
      split at hj
      · simp at hj
      · rename_i hk; rw [List.mem_reverse, List.mem_range] at hj; omega
    | some f =>
      simp only at hj
      by_cases hf : 0 ≤ f
      · simp only [hf, ite_true] at hj
        split at hj
        · simp at hj
        · rename_i hk; rw [List.mem_reverse, List.mem_range] at hj; omega
      · simp only [hf, ite_false] at hj
        split at hj
        · simp at hj
        · rename_i hk; rw [List.mem_reverse, List.mem_range] at hj; omega

/-- Every scanned index is below the length (state.dev.equality-array-methods-range). -/
theorem scanned_lt (m : Search) (n : Nat) (fi : Option Int) : ∀ j ∈ scanned m n fi, j < n := by
  intro j hj
  cases m with
  | includes => simpa [scanned] using hj
  | indexOf => simp [scanned, List.mem_range'_1] at hj; omega
  | lastIndexOf =>
    cases fi with
    | none => simpa [scanned] using hj
    | some f =>
      simp only [scanned] at hj
      split at hj
      · simp at hj
      · rw [List.mem_range] at hj; omega

/-- **The method itself finds nothing (ECMA-262 23.1.3.16, 23.1.3.17, 23.1.3.20, state.proxy.identity).**
  Let a well-formed memory hold an array state proxy whose `length` and indices below it have
  sources, the indices holding state proxies of the memory (as the memory resolves them: the
  initial values that a first read gave them, step 4.a of sec-stateproxyget, sec-createsource), and
  let the item be the target of a state proxy of the memory. Then `includes`, `indexOf` or
  `lastIndexOf` with any integer `fromIndex`, as ECMA-262 defines it over the proxy, reads the
  length and the indices it visits, changes no source, and returns the index `-1` and `false`: so
  `indexOf` and `lastIndexOf` return `-1` and `includes` returns `false`. That no element equals the
  item is derived from the memory (a proxy is never the target of a proxy, `target_identity`). -/
theorem searchA_not_found (E : Env P) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : M.resolve h ls (σ ls) = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, M.resolve h (src j) (σ (src j)) = .js (.prx (el j)))
    (k0 : Nat) (r0 : PR P) (hr0 : prxAt h k0 = some r0) (m : Search) (fi : Option Int) :
    ((searchA E (.prx i) r0.target m fi h).exec eq σ).1 = .ok (-1, false, E.O.toU32 q) h ∧
      ((searchA E (.prx i) r0.target m fi h).exec eq σ).2.2 = σ := by
  obtain ⟨tne, _, _⟩ := target_identity E h hw k0 r0 hr0
  have hdj : ∀ j < E.O.toU32 q, decode (M.resolve h (src j) (σ (src j))) = .prx (el j) := by
    intro j hj; simp [hel j hj, decode]
  -- the length
  have hlen := vGet_src_exec E eq σ h i r hr PKey.length ls hls
  have hdec : decode (M.resolve h ls (σ ls)) = .prim q := by simp [hq, decode]
  rw [hdec] at hlen
  have haLen : ((aLen E (.prx i) h).exec eq σ).1 = .ok (E.O.toU32 q) h ∧ ((aLen E (.prx i) h).exec eq σ).2.2 = σ := by
    unfold aLen
    obtain ⟨b1, b2⟩ := exec_bind_ok _ (fun l => M.pure (P := P) (lenOfJ E l)) eq σ h _ hlen.1 hlen.2
    rw [b1, b2]; simp [M.pure, Prg.exec, lenOfJ]
  -- the values that the method reads
  have hread := readAll_exec E eq σ h i r hr src (methodRange m (E.O.toU32 q) fi)
    (fun j hj => hs j (methodRange_lt m _ fi j hj))
  have hmap : (methodRange m (E.O.toU32 q) fi).map (fun j => decode (M.resolve h (src j) (σ (src j)))) =
      (methodRange m (E.O.toU32 q) fi).map (fun j => XJ.prx (el j)) := by
    apply List.map_congr_left
    intro j hj; exact hdj j (methodRange_lt m _ fi j hj)
  rw [hmap] at hread
  have hfind : ((methodRange m (E.O.toU32 q) fi).zip ((methodRange m (E.O.toU32 q) fi).map (fun j => XJ.prx (el j)))).find?
      (fun p => xjEq E.O p.2 r0.target) = none :=
    by
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨a, b⟩ := x
      have hb := (List.of_mem_zip hx).2
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      simp [tne]
  unfold searchA
  obtain ⟨b1, b2⟩ := exec_bind_ok _ _ eq σ h _ haLen.1 haLen.2
  rw [b1, b2]
  obtain ⟨c1, c2⟩ := exec_bind_ok _ _ eq σ h _ hread.1 hread.2
  rw [c1, c2]
  rw [hfind]
  simp [M.pure, Prg.exec]

/-- **The search finds nothing and warns exactly when a scanned element is a proxy of the item
  (state.dev.equality-array-methods, state.dev.equality-array-methods-range, state.proxy.identity).**
  Let a well-formed memory hold an array state proxy whose `length` and indices below it have
  sources, the indices holding state proxies of the memory (as the memory resolves them, as after a
  first read), and let the item be the target of a state proxy of the memory. In development mode on the client after a mount, `includes`, `indexOf`
  or `lastIndexOf` with any integer `fromIndex` returns `-1` (not found), changes no source, and adds
  exactly one `state_proxy_equality_mismatch` to the memory exactly when an index of `scanned` holds
  a proxy whose Unwrap is the item, and nothing otherwise. That the method finds nothing is derived
  from the memory (a proxy is never the target of a proxy, `target_identity`). -/
theorem search_target_iff (E : Env P) (hd : E.dev = true) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : M.resolve h ls (σ ls) = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, M.resolve h (src j) (σ (src j)) = .js (.prx (el j)))
    (k0 : Nat) (r0 : PR P) (hr0 : prxAt h k0 = some r0) (m : Search) (fi : Option Int) :
    ((devSearch E true true (.prx i) r0.target m fi (searchA E (.prx i) r0.target m fi) h).exec eq σ).1 =
      .ok (-1) (if (scanned m (E.O.toU32 q) fi).any
          (fun j => xjEq E.O (unwrap E h (.prx (el j))) r0.target) then
        { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } else h) ∧
    ((devSearch E true true (.prx i) r0.target m fi (searchA E (.prx i) r0.target m fi) h).exec eq σ).2.2 = σ := by
  obtain ⟨tne, _, _⟩ := target_identity E h hw k0 r0 hr0
  have hdj : ∀ j < E.O.toU32 q, decode (M.resolve h (src j) (σ (src j))) = .prx (el j) := by
    intro j hj; simp [hel j hj, decode]
  have hsearch := searchA_not_found E eq σ h hw i r hr ls hls q hq src el hs hel k0 r0 hr0 m fi
  -- the check
  have hreadS := readAll_exec E eq σ h i r hr src (scanned m (E.O.toU32 q) fi)
    (fun j hj => hs j (scanned_lt m _ fi j hj))
  have hmapS : (scanned m (E.O.toU32 q) fi).map (fun j => decode (M.resolve h (src j) (σ (src j)))) =
      (scanned m (E.O.toU32 q) fi).map (fun j => XJ.prx (el j)) := by
    apply List.map_congr_left
    intro j hj; exact hdj j (scanned_lt m _ fi j hj)
  rw [hmapS] at hreadS
  have hchk : ((eqCheck E (.prx i) r0.target (scanned m (E.O.toU32 q) fi) h).exec eq σ).1 =
      .ok () (if (scanned m (E.O.toU32 q) fi).any
          (fun j => xjEq E.O (unwrap E h (.prx (el j))) r0.target) then
        { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } else h) ∧
      ((eqCheck E (.prx i) r0.target (scanned m (E.O.toU32 q) fi) h).exec eq σ).2.2 = σ := by
    unfold eqCheck
    obtain ⟨c1, c2⟩ := exec_bind_ok _ _ eq σ h _ hreadS.1 hreadS.2
    rw [c1, c2]
    have hany : ((List.map (fun j => XJ.prx (el j)) (scanned m (E.O.toU32 q) fi)).any fun x =>
        xjEq E.O (unwrap E h x) r0.target) =
        ((scanned m (E.O.toU32 q) fi).any fun j => xjEq E.O (unwrap E h (XJ.prx (el j))) r0.target) := by
      rw [List.any_map]; rfl
    rw [hany]
    split <;> simp [warn, M.pure, Prg.exec]
  unfold devSearch
  obtain ⟨d1, d2⟩ := exec_bind_ok _ _ eq σ h _ hsearch.1 hsearch.2
  rw [d1, d2]
  simp only [hd, Bool.true_and, Bool.and_true, Bool.not_false, ↓reduceIte]
  unfold M.bind
  rw [Prg.exec_bind]
  revert hchk
  generalize (eqCheck E (.prx i) r0.target (scanned m (E.O.toU32 q) fi) h).exec eq σ = q2
  obtain ⟨res2, acts2, σ2⟩ := q2
  intro hchk
  simp only at hchk
  obtain ⟨rfl, rfl⟩ := hchk
  simp [M.pure, Prg.exec]

/-- The warning of `search_target_iff` when the item is the target of the element at a scanned
  index (sec-unwrap: Unwrap of that element is the item). -/
theorem search_target_warns (E : Env P) (hd : E.dev = true) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : M.resolve h ls (σ ls) = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, M.resolve h (src j) (σ (src j)) = .js (.prx (el j)))
    (j0 : Nat) (r0 : PR P) (hr0 : prxAt h (el j0) = some r0) (m : Search) (fi : Option Int)
    (hj0 : j0 ∈ scanned m (E.O.toU32 q) fi) :
    ((devSearch E true true (.prx i) r0.target m fi (searchA E (.prx i) r0.target m fi) h).exec eq σ).1 =
      .ok (-1) { h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } := by
  obtain ⟨_, tun, trefl⟩ := target_identity E h hw (el j0) r0 hr0
  rw [(search_target_iff E hd eq σ h hw i r hr ls hls q hq src el hs hel (el j0) r0 hr0 m fi).1]
  have : (scanned m (E.O.toU32 q) fi).any (fun j => xjEq E.O (unwrap E h (.prx (el j))) r0.target) = true :=
    List.any_eq_true.mpr ⟨j0, hj0, by rw [tun]; exact trefl⟩
  rw [this]; rfl

/-- The absence of warning of `search_target_iff` when no scanned element has the item as its
  target. -/
theorem search_target_quiet (E : Env P) (hd : E.dev = true) (eq : Nat → SV P → SV P → Bool)
    (σ : Nat → SV P) (h : H P) (hw : WF E h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P) (hq : M.resolve h ls (σ ls) = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, M.resolve h (src j) (σ (src j)) = .js (.prx (el j)))
    (k0 : Nat) (r0 : PR P) (hr0 : prxAt h k0 = some r0) (m : Search) (fi : Option Int)
    (hno : ∀ j ∈ scanned m (E.O.toU32 q) fi, xjEq E.O (unwrap E h (.prx (el j))) r0.target = false) :
    ((devSearch E true true (.prx i) r0.target m fi (searchA E (.prx i) r0.target m fi) h).exec eq σ).1 =
      .ok (-1) h := by
  rw [(search_target_iff E hd eq σ h hw i r hr ls hls q hq src el hs hel k0 r0 hr0 m fi).1]
  have : (scanned m (E.O.toU32 q) fi).any (fun j => xjEq E.O (unwrap E h (.prx (el j))) r0.target) = false := by
    rw [List.any_eq_false]; intro j hj; simp [hno j hj]
  rw [this]; rfl

/-! ### The two ranges differ -/

/-- **`indexOf` with a negative `fromIndex` warns for an element that it does not visit
  (state.dev.equality-array-methods-range).** For `indexOf(item, f)` with `f < 0`, the method visits
  the indices from `n + f`, but the check scans every index from 0: an element before `n + f` whose
  target is the item is not visited by the method, and is scanned. -/
theorem indexOf_negative_ranges (n j0 : Nat) (f : Int) (hf : f < 0) (hj : j0 < n) (hb : (j0 : Int) < n + f) :
    j0 ∉ methodRange .indexOf n (some f) ∧ j0 ∈ scanned .indexOf n (some f) := by
  constructor
  · simp only [methodRange, fromStart, List.mem_range'_1]
    have : ¬ (0 ≤ f) := by omega
    simp only [this, ite_false]
    omega
  · simp only [scanned, Option.getD, List.mem_range'_1]
    omega

/-- **`includes` with a `fromIndex` warns for an element before it
  (state.dev.equality-array-methods-range).** `includes(item, f)` visits the indices from
  `fromStart`, and the check scans all indices. -/
theorem includes_from_ranges (n j0 : Nat) (f : Int) (hj : j0 < n) (hb : j0 < fromStart n (some f)) :
    j0 ∉ methodRange .includes n (some f) ∧ j0 ∈ scanned .includes n (some f) := by
  constructor
  · simp only [methodRange, List.mem_range'_1]; omega
  · simpa [scanned] using hj

/-- **`lastIndexOf` with `fromIndex` scans no element after it
  (state.dev.equality-array-methods-range).** -/
theorem lastIndexOf_after_ranges (n j0 : Nat) (f : Int) (hf : 0 ≤ f) (hb : f < (j0 : Int)) :
    j0 ∉ scanned .lastIndexOf n (some f) := by
  simp only [scanned]
  have : ¬ f < 0 := by omega
  simp only [this, ite_false, List.mem_range]
  omega

/-- **`indexOf` with a non-negative `fromIndex` scans no element before it
  (state.dev.equality-array-methods-range).** -/
theorem indexOf_before_ranges (n j0 : Nat) (f : Int) (hf : 0 ≤ f) (hb : (j0 : Int) < f) :
    j0 ∉ scanned .indexOf n (some f) := by
  simp only [scanned, Option.getD, List.mem_range'_1]
  omega

/-! ### On the machine -/

/-- The event handler that calls the method and discards its result (sec-reactivity-agent-state). -/
def searchTop (E : Env P) (i : Nat) (item : XJ P) (m : Search) (fi : Option Int) : M P Unit :=
  M.bind (devSearch E true true (.prx i) item m fi (searchA E (.prx i) item m fi)) (fun _ => M.pure ())

/-- **The equality warning on the machine (state.dev.equality-array-methods,
  state.dev.equality-array-methods-range).** In every state that programs reach with teardowns, an
  event handler (development mode, client, after a mount) that calls `includes`, `indexOf` or
  `lastIndexOf` with any integer `fromIndex`, on an array state proxy of the memory whose `length`
  and indices below it have sources holding state proxies (as the memory resolves them: after a
  first read of each index, step 4.a of sec-stateproxyget), for the target of a state proxy of the
  memory, leaves the other sources unchanged and in the memory cell the memory with exactly one
  `state_proxy_equality_mismatch` more exactly when a scanned element is a proxy of the item. -/
theorem treach_search_target {E : Env P} {n0 : Nat} {g : Graph (SV P)} (hg : TGraph E n0 g)
    (hd : E.dev = true) {st : St (SV P)} (hreach : TReach E n0 g st) {h : H P}
    (hm : st.src.val cell = .mem h) (i : Nat) (r : PR P) (hr : prxAt h i = some r) (ls : Nat)
    (hls : srcOf r.sources PKey.length = some ls) (q : P)
    (hq : M.resolve h ls (st.src.val ls) = .js (.prim q))
    (src el : Nat → Nat) (hs : ∀ j < E.O.toU32 q, srcOf r.sources (.idx j) = some (src j))
    (hel : ∀ j < E.O.toU32 q, M.resolve h (src j) (st.src.val (src j)) = .js (.prx (el j)))
    (k0 : Nat) (r0 : PR P) (hr0 : prxAt h k0 = some r0) (m : Search) (fi : Option Int) :
    (topRun g (top (searchTop E i r0.target m fi)) st).src.val cell =
      .mem (endRun (if (scanned m (E.O.toU32 q) fi).any
          (fun j => xjEq E.O (unwrap E h (.prx (el j))) r0.target) then
        { endRun h with warns := h.warns ++ ["state_proxy_equality_mismatch"] } else endRun h)) ∧
    ∀ x, x ≠ cell → (topRun g (top (searchTop E i r0.target m fi)) st).src.val x = st.src.val x := by
  obtain ⟨⟨h0, hm0, hw, _, _⟩, _⟩ := treach_inv hg hreach
  rw [hm] at hm0; cases hm0
  have hwe : WF E (endRun h) := ⟨hw.pos, hw.prx, hw.srcs, hw.nodup⟩
  obtain ⟨e1, e2⟩ := search_target_iff E hd g.srcEquals st.src.val (endRun h) hwe i r hr ls hls q hq src el hs hel
    k0 r0 hr0 m fi
  have hex : ((searchTop E i r0.target m fi (endRun h)).exec g.srcEquals st.src.val).1.mem =
      (if (scanned m (E.O.toU32 q) fi).any (fun j => xjEq E.O (unwrap E (endRun h) (.prx (el j))) r0.target) then
        { endRun h with warns := (endRun h).warns ++ ["state_proxy_equality_mismatch"] } else endRun h) ∧
      ((searchTop E i r0.target m fi (endRun h)).exec g.srcEquals st.src.val).2.2 = st.src.val := by
    unfold searchTop M.bind
    rw [Prg.exec_bind]
    revert e1 e2
    generalize (devSearch E true true (.prx i) r0.target m fi (searchA E (.prx i) r0.target m fi) (endRun h)).exec
      g.srcEquals st.src.val = q3
    obtain ⟨res, acts, σ3⟩ := q3
    intro e1 e2
    simp only at e1 e2
    subst e1; subst e2
    simp [M.pure, Prg.exec, Res.mem]
  obtain ⟨c1, c2⟩ := top_cell g hg.cell (searchTop E i r0.target m fi) st h hm
  refine ⟨?_, fun x hx => by rw [c2 x hx, hex.2]⟩
  rw [c1, hex.1]
  rfl

/-! ### The ranges that the generated tests read (checked by `lake build`)

  `tools/gen-lean-rows46-gap-tests.js` reads these lines: for an array of length 3, the indices that
  each method visits (`methodRange`) and the indices that the check scans (`scanned`), for the
  `fromIndex` values of the tests. -/

#guard methodRange .includes 3 none = [0, 1, 2]
#guard scanned .includes 3 none = [0, 1, 2]
#guard methodRange .includes 3 (some (-4)) = [0, 1, 2]
#guard scanned .includes 3 (some (-4)) = [0, 1, 2]
#guard methodRange .includes 3 (some (-1)) = [2]
#guard scanned .includes 3 (some (-1)) = [0, 1, 2]
#guard methodRange .includes 3 (some 0) = [0, 1, 2]
#guard scanned .includes 3 (some 0) = [0, 1, 2]
#guard methodRange .includes 3 (some 1) = [1, 2]
#guard scanned .includes 3 (some 1) = [0, 1, 2]
#guard methodRange .includes 3 (some 2) = [2]
#guard scanned .includes 3 (some 2) = [0, 1, 2]
#guard methodRange .includes 3 (some 4) = ([] : List Nat)
#guard scanned .includes 3 (some 4) = [0, 1, 2]
#guard methodRange .indexOf 3 none = [0, 1, 2]
#guard scanned .indexOf 3 none = [0, 1, 2]
#guard methodRange .indexOf 3 (some (-4)) = [0, 1, 2]
#guard scanned .indexOf 3 (some (-4)) = [0, 1, 2]
#guard methodRange .indexOf 3 (some (-1)) = [2]
#guard scanned .indexOf 3 (some (-1)) = [0, 1, 2]
#guard methodRange .indexOf 3 (some 0) = [0, 1, 2]
#guard scanned .indexOf 3 (some 0) = [0, 1, 2]
#guard methodRange .indexOf 3 (some 1) = [1, 2]
#guard scanned .indexOf 3 (some 1) = [1, 2]
#guard methodRange .indexOf 3 (some 2) = [2]
#guard scanned .indexOf 3 (some 2) = [2]
#guard methodRange .indexOf 3 (some 4) = ([] : List Nat)
#guard scanned .indexOf 3 (some 4) = ([] : List Nat)
#guard methodRange .lastIndexOf 3 none = [2, 1, 0]
#guard scanned .lastIndexOf 3 none = [0, 1, 2]
#guard methodRange .lastIndexOf 3 (some (-4)) = ([] : List Nat)
#guard scanned .lastIndexOf 3 (some (-4)) = ([] : List Nat)
#guard methodRange .lastIndexOf 3 (some (-1)) = [2, 1, 0]
#guard scanned .lastIndexOf 3 (some (-1)) = ([] : List Nat)
#guard methodRange .lastIndexOf 3 (some 0) = [0]
#guard scanned .lastIndexOf 3 (some 0) = [0]
#guard methodRange .lastIndexOf 3 (some 1) = [1, 0]
#guard scanned .lastIndexOf 3 (some 1) = [0, 1]
#guard methodRange .lastIndexOf 3 (some 2) = [2, 1, 0]
#guard scanned .lastIndexOf 3 (some 2) = [0, 1, 2]
#guard methodRange .lastIndexOf 3 (some 4) = [2, 1, 0]
#guard scanned .lastIndexOf 3 (some 4) = [0, 1, 2]

end SvelteReactivity.StateExt.Rows46Gap
