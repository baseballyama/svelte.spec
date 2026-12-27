/-
  Annex D.1, package 04-state-13: the diagnostics of development mode, for every expression, context and state.

  * `equality_operator`, `strict_equality`, `strict_equality_target`: state.dev.equality-operator.
  * `array_method`, `array_method_expression`, `array_method_elements`, `elements_ordinary`, `elements_proxy`: state.dev.equality-array-methods; `scanned_iff`: state.dev.equality-array-methods-range.
  * `console_call`, `isConsoleCall_iff`, `console_no_proxy`, `console_not_syntactic`, `console_indirect`: state.dev.console-log, state.dev.console-log-no-proxy, state.dev.console-log-syntactic.
  * `assignment_value_stale`: state.dev.assignment-value-stale.

  The statements are about runs: `Runs eq m h σ a h' σ'` says that the operation `m`, from the memory `h` and the values `σ` of the sources, completes with the value `a`, the memory `h'` and the values `σ'`; `Ends` is the same for
  every result, also an exception. A run is unique (`Ends.det`).

  Clause references: sec-state-dev-equality, sec-unwrap, sec-state-dev-console, sec-state-dev-assignment-value-stale, sec-isstateproxy, sec-stateproxyget.
-/
import SvelteReactivity.Pkg04State13Emits

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SvelteReactivity.Pkg04State13

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State05 SvelteReactivity.Pkg06Props06
open SvelteReactivity.StateExt.Rows46 (Callee MemProp isConsoleCall consoleMethods Search scanned aLen)

variable {P : Type} [DecidableEq P]

/-! ### Runs -/

section runs
variable {α β : Type} {eq : Nat → SV P → SV P → Bool}

/-- The operation ends with the result `r` (a value or an exception, with the memory) and the values `σ'` of the sources. -/
def Ends (eq : Nat → SV P → SV P → Bool) (m : M P α) (h : H P) (σ : Nat → SV P) (r : Res P α) (σ' : Nat → SV P) : Prop :=
  ((m h).exec eq σ).1 = r ∧ ((m h).exec eq σ).2.2 = σ'

/-- The operation completes with the value `a`. -/
abbrev Runs (eq : Nat → SV P → SV P → Bool) (m : M P α) (h : H P) (σ : Nat → SV P) (a : α) (h' : H P) (σ' : Nat → SV P) : Prop := Ends eq m h σ (.ok a h') σ'

theorem Ends.det {m : M P α} {h : H P} {σ σ1 σ2 : Nat → SV P} {r1 r2 : Res P α} (a : Ends eq m h σ r1 σ1) (b : Ends eq m h σ r2 σ2) : r1 = r2 ∧ σ1 = σ2 :=
  ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

theorem ends (eq : Nat → SV P → SV P → Bool) (m : M P α) (h : H P) (σ : Nat → SV P) : ∃ r σ', Ends eq m h σ r σ' := ⟨_, _, rfl, rfl⟩

theorem Runs.exec {m : M P α} {h h' : H P} {σ σ' : Nat → SV P} {a : α} (r : Runs eq m h σ a h' σ') :
    (m h).exec eq σ = (.ok a h', ((m h).exec eq σ).2.1, σ') := by rw [← r.1, ← r.2]

theorem Runs.of_exec {m : M P α} {h h' : H P} {σ σ' : Nat → SV P} {a : α} {A : List (Prg.Act (SV P))} (r : (m h).exec eq σ = (.ok a h', A, σ')) : Runs eq m h σ a h' σ' := by
  constructor <;> rw [r]

theorem Runs.pure (a : α) (h : H P) (σ : Nat → SV P) : Runs eq (M.pure a) h σ a h σ := ⟨rfl, rfl⟩

theorem Runs.bind {m : M P α} {f : α → M P β} {h h1 : H P} {σ σ1 σ2 : Nat → SV P} {a : α} {r : Res P β} (hm : Runs eq m h σ a h1 σ1) (hf : Ends eq (f a) h1 σ1 r σ2) :
    Ends eq (M.bind m f) h σ r σ2 := by
  unfold Ends at hf ⊢
  rw [bind_ok hm.exec]; exact hf

theorem runs_attempt (m : M P α) (h : H P) (σ : Nat → SV P) :
    ∃ o h' σ', Runs eq (attempt m) h σ o h' σ' ∧ ∀ a, o = some a ↔ ∃ h1 σ1, Runs eq m h σ a h1 σ1 := by
  unfold Runs Ends attempt
  rw [Prg.exec_bind]
  cases hm : (m h).exec eq σ with
  | mk r q =>
    cases r with
    | ok a h' => exact ⟨some a, h', q.2, ⟨rfl, rfl⟩, fun b => ⟨fun e => by cases e; exact ⟨_, _, rfl, rfl⟩, fun ⟨_, _, e, _⟩ => by cases e; rfl⟩⟩
    | err x h' => exact ⟨none, h', q.2, ⟨rfl, rfl⟩, fun b => ⟨fun e => (nomatch e), fun ⟨_, _, e, _⟩ => (nomatch e)⟩⟩

/-- When the operation completes, its attempt ends in the same state. -/
theorem runs_attempt_ok {m : M P α} {h h1 : H P} {σ σ1 : Nat → SV P} {a : α} (r : Runs eq m h σ a h1 σ1) : Runs eq (attempt m) h σ (some a) h1 σ1 := by
  unfold Runs Ends attempt
  rw [Prg.exec_bind, r.exec]; exact ⟨rfl, rfl⟩

theorem runs_warnIf (b : Bool) (code : String) (h : H P) (σ : Nat → SV P) :
    Runs eq (warnIf b code) h σ () (if b then { h with warns := h.warns ++ [code] } else h) σ := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem keepW_runs {m : M P α} (hm : KeepW m) {h h1 : H P} {σ σ1 : Nat → SV P} {a : α} (r : Runs eq m h σ a h1 σ1) : h1.warns = h.warns := hm.run r.1

end runs

/-- The memory `h'` has the warnings of `h` and, exactly if `c` holds, one more. -/
def Adds (c : Prop) (code : String) (h h' : H P) : Prop := (c → h'.warns = h.warns ++ [code]) ∧ (¬ c → h'.warns = h.warns)

theorem adds_warnIf {c : Prop} {b : Bool} (hb : b = true ↔ c) (code : String) {h h' : H P} (hw : h'.warns = h.warns) :
    Adds c code h (if b then { h' with warns := h'.warns ++ [code] } else h') := by
  cases b with
  | true => exact ⟨fun _ => by simp [hw], fun hn => absurd (hb.mp rfl) hn⟩
  | false => exact ⟨fun hc => absurd (hb.mpr hc) (by simp), fun _ => hw⟩

variable {C : Ctx P} {eq : Nat → SV P → SV P → Bool}

theorem checks_iff : C.checks = true ↔ C.E.dev = true ∧ C.client = true ∧ C.svelte = true := by
  unfold Ctx.checks; simp [Bool.and_eq_true, and_assoc]

/-! ### Equality operators -/

/-- The operator applied to `Unwrap(x)` and `Unwrap(y)`, from this state, gives another result than `r`. -/
def UnwrappedDiffers (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (op : EqOp) (x y : XJ P) (r : Bool) (h : H P) (σ : Nat → SV P) : Prop :=
  ∃ r' h' σ', Runs eq (applyEq C op (unwrap C.E h x) (unwrap C.E h y)) h σ r' h' σ' ∧ r' ≠ r

/-- **The equality operators** (state.dev.equality-operator). `a op b` is evaluated in any context and state: `a` gives `x`, `b` gives `y`, and the operator gives `r` for them. The value of the expression is `r`, in every
  mode. Exactly one `state_proxy_equality_mismatch` is added if the code is compiled by Svelte in development mode and runs on the client, and the same operator applied to `Unwrap(x)` and `Unwrap(y)` gives the other result;
  otherwise none is. -/
theorem equality_operator (hq : Quiet C) (op : EqOp) (a b : Ex P) (used : Bool) {x y : XJ P} {r : Bool} {h h1 h2 h3 : H P} {σ σ1 σ2 σ3 : Nat → SV P}
    (ha : Runs eq (eval C true a) h σ x h1 σ1) (hb : Runs eq (eval C true b) h1 σ1 y h2 σ2) (hr : Runs eq (applyEq C op x y) h2 σ2 r h3 σ3) :
    ∃ h4 σ4, Runs eq (eval C used (.eq op a b)) h σ (C.J.bool r) h4 σ4 ∧
      Adds ((C.E.dev = true ∧ C.client = true ∧ C.svelte = true) ∧ UnwrappedDiffers C eq op x y r h3 σ3) "state_proxy_equality_mismatch" h3 h4 := by
  have key : ∃ h4 σ4, Runs eq (eqCheck C op x y r) h3 σ3 () h4 σ4 ∧
      Adds ((C.E.dev = true ∧ C.client = true ∧ C.svelte = true) ∧ UnwrappedDiffers C eq op x y r h3 σ3) "state_proxy_equality_mismatch" h3 h4 := by
    unfold eqCheck
    split
    · rename_i hc
      obtain ⟨o, h', σ', ho, hi⟩ := runs_attempt (eq := eq) (fun h => applyEq C op (unwrap C.E h x) (unwrap C.E h y) h) h3 σ3
      refine ⟨_, _, ho.bind (runs_warnIf _ _ h' σ'), adds_warnIf ?_ _ (keepW_runs (keepW_attempt (KeepW.of_mem (F := fun h => applyEq C op (unwrap C.E h x) (unwrap C.E h y)) (fun _ => keepW_applyEq hq _ _ _))) ho)⟩
      rw [beq_iff_eq, hi]
      constructor
      · rintro ⟨h5, σ5, h6⟩; exact ⟨checks_iff.mp hc, !r, h5, σ5, h6, by cases r <;> simp⟩
      · rintro ⟨_, r', h5, σ5, h6, hne⟩
        have : r' = !r := by cases r <;> cases r' <;> simp_all
        exact ⟨h5, σ5, this ▸ h6⟩
    · rename_i hc
      exact ⟨h3, σ3, Runs.pure _ _ _, fun hd => absurd (checks_iff.mpr hd.1) hc, fun _ => rfl⟩
  obtain ⟨h4, σ4, k1, k2⟩ := key
  refine ⟨h4, σ4, ?_, k2⟩
  rw [eval]
  exact ha.bind (hb.bind (hr.bind (k1.bind (Runs.pure _ _ _))))

theorem runs_strict (op : EqOp) (hs : op.loose = false) (x y : XJ P) (h : H P) (σ : Nat → SV P) : Runs eq (applyEq C op x y) h σ (xjEq C.E.O x y != op.negated) h σ := by
  unfold applyEq; rw [hs]; exact ⟨rfl, rfl⟩

/-- Objects are StrictEquals exactly if they are the same. -/
theorem xjEq_object (O : POracle P) {x y : XJ P} (hx : ∀ p, x ≠ .prim p) (h : xjEq O x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [xjEq]

theorem xjEq_refl (O : POracle P) {x : XJ P} (hx : ∀ p, x ≠ .prim p) : xjEq O x x = true := by
  cases x <;> simp_all [xjEq]

theorem unwrap_equal {h : H P} (hw : WF C.E h) {x y : XJ P} (he : xjEq C.E.O x y = true) : xjEq C.E.O (unwrap C.E h x) (unwrap C.E h y) = true := by
  by_cases hx : ∃ p, x = .prim p
  · obtain ⟨p, rfl⟩ := hx
    cases y <;> simp_all [xjEq, unwrap, proxyOf]
  · have hx : ∀ p, x ≠ .prim p := fun p e => hx ⟨p, e⟩
    have := xjEq_object _ hx he
    subst this
    refine xjEq_refl _ (fun p e => ?_)
    unfold unwrap at e
    split at e
    · split at e
      · rename_i r hr
        have := hw.prx _ _ hr
        rw [e] at this; cases this
      · exact hx p e
    · exact hx p e

/-- **`===` and `!==`, in terms of the values** (state.dev.equality-operator): in a well-formed memory, the warning is emitted exactly if the two values are not StrictEquals and `Unwrap` of them are: one of them is a state
  proxy and the other its target, or they are two state proxies of one target. -/
theorem strict_equality (hq : Quiet C) (op : EqOp) (hs : op.loose = false) (a b : Ex P) (used : Bool) {x y : XJ P} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P}
    (ha : Runs eq (eval C true a) h σ x h1 σ1) (hb : Runs eq (eval C true b) h1 σ1 y h2 σ2) (hw : WF C.E h2) :
    ∃ h4 σ4, Runs eq (eval C used (.eq op a b)) h σ (C.J.bool (xjEq C.E.O x y != op.negated)) h4 σ4 ∧
      Adds ((C.E.dev = true ∧ C.client = true ∧ C.svelte = true) ∧ xjEq C.E.O x y = false ∧ xjEq C.E.O (unwrap C.E h2 x) (unwrap C.E h2 y) = true) "state_proxy_equality_mismatch" h2 h4 := by
  obtain ⟨h4, σ4, k1, k2⟩ := equality_operator (eq := eq) hq op a b used ha hb (runs_strict op hs x y h2 σ2)
  refine ⟨h4, σ4, k1, ?_⟩
  have : UnwrappedDiffers C eq op x y (xjEq C.E.O x y != op.negated) h2 σ2 ↔ (xjEq C.E.O x y = false ∧ xjEq C.E.O (unwrap C.E h2 x) (unwrap C.E h2 y) = true) := by
    have he := @unwrap_equal P _ C h2 hw x y
    constructor
    · rintro ⟨r', h', σ', hr, hne⟩
      have := (hr.det (runs_strict op hs _ _ h2 σ2)).1
      cases this
      cases h5 : xjEq C.E.O x y <;> cases h6 : xjEq C.E.O (unwrap C.E h2 x) (unwrap C.E h2 y) <;> simp_all
    · rintro ⟨h5, h6⟩
      exact ⟨_, _, _, runs_strict op hs _ _ h2 σ2, by rw [h5, h6]; cases op.negated <;> simp⟩
  unfold Adds at k2 ⊢
  rw [this] at k2; exact k2

/-- **A state proxy compared with its target** (state.dev.equality-operator, state.proxy.identity): `===` is false, `!==` is true, and the expression warns. -/
theorem strict_equality_target (hq : Quiet C) (hd : C.E.dev = true) (hc : C.client = true) (hv : C.svelte = true) (op : EqOp) (hs : op.loose = false) (a b : Ex P) (used : Bool) {i : Nat} {r : PR P} {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P}
    (ha : Runs eq (eval C true a) h σ (.prx i) h1 σ1) (hb : Runs eq (eval C true b) h1 σ1 r.target h2 σ2) (hw : WF C.E h2) (hr : prxAt h2 i = some r) (hu : proxyOf C.E r.target = none) :
    ∃ h4 σ4, Runs eq (eval C used (.eq op a b)) h σ (C.J.bool op.negated) h4 σ4 ∧ h4.warns = h2.warns ++ ["state_proxy_equality_mismatch"] := by
  obtain ⟨h4, σ4, k1, k2⟩ := strict_equality (eq := eq) hq op hs a b used ha hb hw
  have hk := hw.prx _ _ hr
  have h5 : xjEq C.E.O (.prx i) r.target = false := by
    cases ht : r.target <;> simp only [ht, kindOf, reduceCtorEq, proxyOf] at hk hu <;> rfl
  have h6 : unwrap C.E h2 (.prx i) = r.target := by simp [unwrap, proxyOf, hr]
  have h7 : unwrap C.E h2 r.target = r.target := by simp [unwrap, hu]
  refine ⟨h4, σ4, by rw [h5] at k1; simpa using k1, k2.1 ⟨⟨hd, hc, hv⟩, h5, ?_⟩⟩
  rw [h6, h7]
  refine xjEq_refl _ (fun p e => ?_)
  rw [e] at hk; cases hk

/-! ### The searching methods of arrays -/

/-- **The scanned indices** (state.dev.equality-array-methods-range), for the length `n` and an integer `fromIndex` or none: for `includes` every index below `n`; for `indexOf` every index from `fromIndex` (default 0), used as
  given, so a negative one starts at 0; for `lastIndexOf` every index up to `fromIndex` (default `n - 1`), used as given, so a negative one gives none. The indices are in ascending order, without repetition. -/
theorem scanned_iff (m : Search) (n : Nat) (fi : Option Int) (j : Nat) :
    j ∈ scanned m n fi ↔ j < n ∧ match m with
      | .includes => True
      | .indexOf => fi.getD 0 ≤ (j : Int)
      | .lastIndexOf => (j : Int) ≤ fi.getD ((n : Int) - 1) := by
  cases m with
  | includes => simp [scanned]
  | indexOf => simp only [scanned, List.mem_range'_1]; omega
  | lastIndexOf =>
    cases fi with
    | none => simp only [scanned, List.mem_range, Option.getD_none]; omega
    | some f =>
      simp only [scanned, Option.getD_some]
      split
      · simp only [List.not_mem_nil, false_iff]; omega
      · rw [List.mem_range]; omega

/-- The indices are scanned in ascending order (state.dev.equality-array-methods-range). -/
theorem scanned_ascending (m : Search) (n : Nat) (fi : Option Int) : (scanned m n fi).Pairwise (· < ·) := by
  cases m with
  | includes => exact List.pairwise_lt_range
  | indexOf => exact List.pairwise_lt_range'
  | lastIndexOf =>
    cases fi with
    | none => exact List.pairwise_lt_range
    | some f => simp only [scanned]; split <;> first | exact .nil | exact List.pairwise_lt_range

/-- An element at one of the indices unwraps to the item: `Unwrap(a[i]) === item`, where the elements are read with [[Get]] in the order of the list, each read from the state that the one before left. -/
inductive Finds (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (a item : XJ P) : H P → (Nat → SV P) → List Nat → Prop
  | here {h h1 : H P} {σ σ1 : Nat → SV P} {i : Nat} {l : List Nat} {x : XJ P} : Runs eq (vGet C.E a (.idx i)) h σ x h1 σ1 →
      xjEq C.E.O (unwrap C.E h1 x) item = true → Finds C eq a item h σ (i :: l)
  | next {h h1 : H P} {σ σ1 : Nat → SV P} {i : Nat} {l : List Nat} {o : Option (XJ P)} : Runs eq (attempt (vGet C.E a (.idx i))) h σ o h1 σ1 →
      Finds C eq a item h1 σ1 l → Finds C eq a item h σ (i :: l)

theorem runs_scan (hq : Quiet C) (a item : XJ P) : ∀ (l : List Nat) (h : H P) (σ : Nat → SV P),
    ∃ b h' σ', Runs eq (scan C a item l) h σ b h' σ' ∧ h'.warns = h.warns ∧ (b = true ↔ Finds C eq a item h σ l)
  | [], h, σ => ⟨false, h, σ, Runs.pure _ _ _, rfl, by simp, fun hf => nomatch hf⟩
  | i :: l, h, σ => by
    obtain ⟨o, h1, σ1, ho, hi⟩ := runs_attempt (eq := eq) (vGet C.E a (.idx i)) h σ
    have hk := keepW_runs (keepW_attempt (KeepW.vGet hq.fns a (.idx i))) ho
    unfold scan
    by_cases hc : o.any (fun x => xjEq C.E.O (unwrap C.E h1 x) item) = true
    · refine ⟨true, h1, σ1, ho.bind (by unfold Ends; dsimp only; rw [ite_eq_left hc]; exact ⟨rfl, rfl⟩), hk, fun _ => ?_, fun _ => rfl⟩
      cases o with
      | none => cases hc
      | some x =>
        obtain ⟨h2, σ2, hx⟩ := (hi x).mp rfl
        have := (runs_attempt_ok hx).det ho
        obtain ⟨e1, e2⟩ := this
        cases e1; cases e2
        exact .here hx hc
    · obtain ⟨b, h2, σ2, k1, k2, k3⟩ := runs_scan hq a item l h1 σ1
      refine ⟨b, h2, σ2, ho.bind (by unfold Ends; dsimp only; rw [ite_eq_right hc]; exact k1), k2.trans hk, fun hb => .next ho (k3.mp hb), fun hf => ?_⟩
      cases hf with
      | here hx he =>
        obtain ⟨e1, e2⟩ := (runs_attempt_ok hx).det ho
        cases e1; exact absurd he hc
      | next ho' hf' =>
        obtain ⟨e1, e2⟩ := ho'.det ho
        cases e1; cases e2
        exact k3.mpr hf'

/-- When a searching method that found `r` warns (state.dev.equality-array-methods): development mode, on the client, a component has been mounted, the method found nothing, and an element at a scanned index of the array, of
  its current length `n`, unwraps to the item. -/
structure SearchWarns (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (m : Search) (a item : XJ P) (fi : Option (XJ P)) (r : Option Nat) (h : H P) (σ : Nat → SV P) : Prop where
  dev : C.E.dev = true
  client : C.client = true
  mounted : C.mounted = true
  notFound : r = none
  element : ∃ n h' σ', Runs eq (attempt (aLen C.E a)) h σ n h' σ' ∧ Finds C eq a item h' σ' (scanned m (n.getD 0) (fromIndex C fi))

/-- **A call of `indexOf`, `lastIndexOf` or `includes`** (state.dev.equality-array-methods), for any array, item, `fromIndex` and state, by any code, compiled by Svelte or not: when the method itself completes with the result `r`, the
  call returns the value for `r`, in every mode, and exactly one `state_proxy_equality_mismatch` is added if `SearchWarns` holds, none otherwise. -/
theorem array_method (hq : Quiet C) {f a : XJ P} {l : List (XJ P)} {m : Search} (hf : C.J.native f = some (.search m)) {r : Option Nat} {h h1 : H P} {σ σ1 : Nat → SV P}
    (hr : Runs eq (C.J.search m a (l[0]?.getD .undef) l[1]?) h σ r h1 σ1) :
    ∃ h2 σ2, Runs eq (callValue C f a l) h σ (C.J.found m r) h2 σ2 ∧
      Adds (SearchWarns C eq m a (l[0]?.getD .undef) l[1]? r h1 σ1) "state_proxy_equality_mismatch" h1 h2 := by
  have key : ∃ h2 σ2, Runs eq (searchCheck C m a (l[0]?.getD .undef) l[1]? r) h1 σ1 () h2 σ2 ∧
      Adds (SearchWarns C eq m a (l[0]?.getD .undef) l[1]? r h1 σ1) "state_proxy_equality_mismatch" h1 h2 := by
    unfold searchCheck
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨n, h2, σ2, hn, _⟩ := runs_attempt (eq := eq) (aLen C.E a) h1 σ1
      obtain ⟨b, h3, σ3, k1, k2, k3⟩ := runs_scan (eq := eq) hq a (l[0]?.getD .undef) (scanned m (n.getD 0) (fromIndex C l[1]?)) h2 σ2
      refine ⟨_, _, hn.bind (k1.bind (runs_warnIf _ _ h3 σ3)), adds_warnIf ?_ _ (k2.trans (keepW_runs (keepW_attempt (keepW_aLen hq a)) hn))⟩
      rw [k3]
      refine ⟨fun hx => ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, n, h2, σ2, hn, hx⟩, fun hx => ?_⟩
      obtain ⟨n', h', σ', hn', hx'⟩ := hx.element
      obtain ⟨e1, e2⟩ := hn'.det hn
      cases e1; cases e2; exact hx'
    · rename_i hc
      exact ⟨h1, σ1, Runs.pure _ _ _, fun hx => absurd (by simp [hx.dev, hx.client, hx.mounted, hx.notFound]) hc, fun _ => rfl⟩
  obtain ⟨h2, σ2, k1, k2⟩ := key
  refine ⟨h2, σ2, ?_, k2⟩
  unfold callValue; rw [hf]
  exact hr.bind (k1.bind (Runs.pure _ _ _))

/-- Every read of an index below `n` gives the element `v i` and changes nothing, from this state: the elements of the array exist. -/
def Elements (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (a : XJ P) (n : Nat) (v : Nat → XJ P) (h : H P) (σ : Nat → SV P) : Prop :=
  Runs eq (aLen C.E a) h σ n h σ ∧ ∀ i < n, Runs eq (vGet C.E a (.idx i)) h σ (v i) h σ

theorem finds_elements {a item : XJ P} {n : Nat} {v : Nat → XJ P} {h : H P} {σ : Nat → SV P} (he : Elements C eq a n v h σ) : ∀ l : List Nat, (∀ i ∈ l, i < n) →
    (Finds C eq a item h σ l ↔ ∃ i ∈ l, xjEq C.E.O (unwrap C.E h (v i)) item = true)
  | [], _ => ⟨fun hf => (nomatch hf), fun ⟨_, hi, _⟩ => (nomatch hi)⟩
  | i :: l, hl => by
    have hi := he.2 i (hl i List.mem_cons_self)
    have ih := finds_elements (item := item) he l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    constructor
    · intro hf
      cases hf with
      | here hx hu => cases (hx.det hi).1; exact ⟨i, List.mem_cons_self, hu⟩
      | next ho hf' =>
        obtain ⟨e1, e2⟩ := ho.det (runs_attempt_ok hi)
        cases e1; cases e2
        obtain ⟨j, hj, hu⟩ := ih.mp hf'
        exact ⟨j, List.mem_cons_of_mem _ hj, hu⟩
    · rintro ⟨j, hj, hu⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact .here hi hu
      · exact .next (runs_attempt_ok hi) (ih.mpr ⟨j, hj, hu⟩)

/-- **The warning in terms of the elements** (state.dev.equality-array-methods, state.dev.equality-array-methods-range): for an array with the elements `v 0`, ..., `v (n - 1)`, a method that found nothing in development mode on the client,
  after a mount, warns exactly if there is an index `i` in the range of the text with `Unwrap(v i) === item`. -/
theorem array_method_elements {m : Search} {a item : XJ P} {fi : Option (XJ P)} {n : Nat} {v : Nat → XJ P} {h : H P} {σ : Nat → SV P} (he : Elements C eq a n v h σ) (r : Option Nat) :
    SearchWarns C eq m a item fi r h σ ↔ (C.E.dev = true ∧ C.client = true ∧ C.mounted = true ∧ r = none ∧
      ∃ i, i < n ∧ (match m with
        | .includes => True
        | .indexOf => (fromIndex C fi).getD 0 ≤ (i : Int)
        | .lastIndexOf => (i : Int) ≤ (fromIndex C fi).getD ((n : Int) - 1)) ∧ xjEq C.E.O (unwrap C.E h (v i)) item = true) := by
  have hiff : (∃ n' h' σ', Runs eq (attempt (aLen C.E a)) h σ n' h' σ' ∧ Finds C eq a item h' σ' (scanned m (n'.getD 0) (fromIndex C fi))) ↔
      ∃ i ∈ scanned m n (fromIndex C fi), xjEq C.E.O (unwrap C.E h (v i)) item = true := by
    rw [← finds_elements he _ (fun i hi => ((scanned_iff _ _ _ _).mp hi).1)]
    constructor
    · rintro ⟨n', h', σ', h1, h2⟩
      obtain ⟨e1, e2⟩ := h1.det (runs_attempt_ok he.1)
      cases e1; cases e2; exact h2
    · exact fun h2 => ⟨some n, h, σ, runs_attempt_ok he.1, h2⟩
  constructor
  · intro hw
    obtain ⟨i, hi, hu⟩ := hiff.mp hw.element
    exact ⟨hw.dev, hw.client, hw.mounted, hw.notFound, i, ((scanned_iff _ _ _ _).mp hi).1, ((scanned_iff _ _ _ _).mp hi).2, hu⟩
  · rintro ⟨h1, h2, h3, h4, i, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, hiff.mpr ⟨i, (scanned_iff _ _ _ _).mpr ⟨h5, h6⟩, h7⟩⟩

/-- An ordinary array has its elements. -/
theorem elements_ordinary {i : Nat} {ps : List (PKey × XJ P)} {n : Nat} {h : H P} (ho : h.objs[i]? = some (.ord true ps n)) (hn : C.E.O.toU32 (C.E.O.ofNat n) = n)
    {v : Nat → XJ P} (hv : ∀ j < n, propOf ps (.idx j) = some (v j)) (σ : Nat → SV P) : Elements C eq (.ho i) n v h σ := by
  constructor
  · refine Runs.bind (a := .prim (C.E.O.ofNat n)) (h1 := h) (σ1 := σ) ?_ ?_
    · unfold Runs Ends
      simp [vGet, proxyOf, tGet, tGop, ho, M.pure, Prg.exec]
    · show Ends eq (M.pure _) h σ _ _
      simp only [Rows46.lenOfJ, hn]; exact Runs.pure _ _ _
  · intro j hj
    unfold Runs Ends
    simp [vGet, proxyOf, tGet, tGop, ho, M.pure, Prg.exec, hv j hj, PKey.length]

/-- An array state proxy whose length and indices have been read, for example by the method itself, has as its elements the values of their sources. -/
theorem elements_proxy {i : Nat} {r : PR P} {n ls : Nat} {src : Nat → Nat} {h : H P} {σ : Nat → SV P} (hr : prxAt h i = some r) (hl : srcOf r.sources PKey.length = some ls)
    (hn : Rows46.lenOfJ C.E (decode (M.resolve h ls (σ ls))) = n) (hs : ∀ j < n, srcOf r.sources (.idx j) = some (src j)) :
    Elements C eq (.prx i) n (fun j => decode (M.resolve h (src j) (σ (src j)))) h σ := by
  have hg := fun k s hk => Rows46.vGet_src_exec C.E eq σ h i r hr k s hk
  refine ⟨?_, fun j hj => hg _ _ (hs j hj)⟩
  refine Runs.bind (a := decode (M.resolve h ls (σ ls))) (h1 := h) (σ1 := σ) (hg _ _ hl) ?_
  show Ends eq (M.pure _) h σ _ _
  rw [hn]; exact Runs.pure _ _ _

/-! ### Calls -/

/-- The run of a call `o.k(args)` up to the call itself: `o` gives `a`, the key is `key`, the property is the function `f`, and the arguments are `l`; it ends with the memory `h'` and the values `σ'`. -/
def CallRuns (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (o : Ex P) (k : Key P) (args : Args P) (h : H P) (σ : Nat → SV P) (a : XJ P) (f : XJ P) (l : List (XJ P)) (h' : H P) (σ' : Nat → SV P) : Prop :=
  ∃ key h1 σ1 h2 σ2 h3 σ3, Runs eq (eval C true o) h σ a h1 σ1 ∧ Runs eq (evalKey C k) h1 σ1 key h2 σ2 ∧ Runs eq (getMember C.E a key) h2 σ2 f h3 σ3 ∧ Runs eq (evalArgs C args) h3 σ3 l h' σ'

/-- The callee is one of a console call (sec-state-dev-console): a member expression whose object is the identifier `console`, which resolves to no binding, and whose property is an identifier, after a dot or in brackets, that is one of the listed names. A comment before the object is not a part of the expression (`Ex.core`). -/
def ConsoleCallee (C : Ctx P) (o : Ex P) (k : Key P) : Prop :=
  o.core = .ident "console" ∧ C.binding "console" = none ∧
    ∃ n ∈ ["debug", "dir", "error", "group", "groupCollapsed", "info", "log", "trace", "warn"], k = .name n ∨ k = .identifier n

/-- The model finds exactly the console calls (state.dev.console-log-syntactic). -/
theorem isConsoleCall_iff (o : Ex P) (k : Key P) : isConsoleCall (fun x => (C.binding x).isSome) (calleeOf o k) = true ↔ ConsoleCallee C o k := by
  unfold ConsoleCallee
  have hb : ∀ x, ((!(C.binding x).isSome) = true) ↔ C.binding x = none := fun x => by cases C.binding x <;> simp
  unfold calleeOf
  cases o.core with
  | ident x =>
    cases k <;> simp only [ isConsoleCall, Bool.and_eq_true, beq_iff_eq, hb, Ex.ident.injEq, Key.name.injEq, Key.identifier.injEq, reduceCtorEq, or_false, false_or,
      List.contains_iff_mem, and_false, exists_const, exists_eq_right', and_assoc]
    all_goals
      constructor
      · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
      · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
  | _ => cases k <;> simp [isConsoleCall]

theorem warns_eq {h h' : H P} (e : h' = { h with warns := h'.warns }) (w : h'.warns = h.warns) : h' = h := by
  cases h; cases h'; simp_all

/-- **A call with a member expression as its callee** (state.dev.console-log), in any context and state: after the function and the arguments are evaluated, exactly one `console_log_state` is added if the code is compiled by Svelte in development
  mode and runs on the client, the call is a console call, and an argument is a state proxy; none is otherwise. Then the original call happens, with the original arguments `l`, from that memory: the expression ends as the call
  does, with the same value or exception and the same writes. -/
theorem console_call {o : Ex P} {k : Key P} {args : Args P} (used : Bool) {a f : XJ P} {l : List (XJ P)} {h h1 : H P} {σ σ1 : Nat → SV P} (hr : CallRuns C eq o k args h σ a f l h1 σ1) :
    ∃ h2 : H P, h2 = { h1 with warns := h2.warns } ∧ Adds ((C.E.dev = true ∧ C.client = true ∧ C.svelte = true) ∧ ConsoleCallee C o k ∧ ∃ v ∈ l, isStateProxy C.E v = true) "console_log_state" h1 h2 ∧
      ∀ r σ2, Ends eq (callValue C f a l) h2 σ1 r σ2 → Ends eq (eval C used (.callMember o k args)) h σ r σ2 := by
  obtain ⟨key, h3, σ3, h4, σ4, h5, σ5, r1, r2, r3, r4⟩ := hr
  refine ⟨_, ?_, adds_warnIf (b := C.checks && isConsoleCall (fun x => (C.binding x).isSome) (calleeOf o k) && l.any (isStateProxy C.E)) ?_ _ rfl, fun r σ2 he => ?_⟩
  · cases h1; split <;> rfl
  · rw [Bool.and_eq_true, Bool.and_eq_true, checks_iff, isConsoleCall_iff, List.any_eq_true, and_assoc]
  · rw [eval]
    exact r1.bind (r2.bind (r3.bind (r4.bind ((runs_warnIf _ _ h1 σ1).bind he))))

/-- **No warning without a state proxy** (state.dev.console-log-no-proxy): when no argument is a state proxy, for example when the arguments are snapshots or objects that only contain a state proxy, the call is the original call, from the state in which its arguments were evaluated. -/
theorem console_no_proxy {o : Ex P} {k : Key P} {args : Args P} (used : Bool) {a f : XJ P} {l : List (XJ P)} {h h1 : H P} {σ σ1 : Nat → SV P} (hr : CallRuns C eq o k args h σ a f l h1 σ1)
    (hn : ∀ v ∈ l, isStateProxy C.E v = false) {r : Res P (XJ P)} {σ2 : Nat → SV P} (he : Ends eq (callValue C f a l) h1 σ1 r σ2) : Ends eq (eval C used (.callMember o k args)) h σ r σ2 := by
  obtain ⟨h2, e, h3, h4⟩ := console_call used hr
  have : h2.warns = h1.warns := h3.2 (fun ⟨_, _, v, hv, hp⟩ => by rw [hn v hv] at hp; cases hp)
  have e : h2 = h1 := warns_eq e this; rw [e] at h4
  exact h4 r σ2 he

/-- A call of a method of `console` emits no warning itself. -/
theorem console_method_quiet (hq : Quiet C) {f : XJ P} {m : String} (hf : C.J.native f = some (.console m)) (this : XJ P) (l : List (XJ P)) : KeepW (callValue C f this l) := by
  unfold callValue; rw [hf]; exact .bind (hq.console _ _) (fun _ => .pure _)

/-- **A call of a method of `console` that is not a console call never warns** (state.dev.console-log-syntactic), whatever its arguments are: `console['log'](p)`, `other.log(p)`, a method that is not listed, or `console.log(p)` where `console` is a binding of the
  program. The whole call, after its arguments are evaluated, adds no warning, and it is the original call. -/
theorem console_not_syntactic (hq : Quiet C) {o : Ex P} {k : Key P} (hc : ¬ ConsoleCallee C o k) {args : Args P} (used : Bool) {a f : XJ P} {m : String} (hf : C.J.native f = some (.console m)) {l : List (XJ P)}
    {h h1 : H P} {σ σ1 : Nat → SV P} (hr : CallRuns C eq o k args h σ a f l h1 σ1) {r : Res P (XJ P)} {σ2 : Nat → SV P} (he : Ends eq (callValue C f a l) h1 σ1 r σ2) :
    Ends eq (eval C used (.callMember o k args)) h σ r σ2 ∧ r.mem.warns = h1.warns := by
  obtain ⟨h2, e, h3, h4⟩ := console_call used hr
  have : h2.warns = h1.warns := h3.2 (fun hx => hc hx.2.1)
  have e : h2 = h1 := warns_eq e this; rw [e] at h4
  refine ⟨h4 r σ2 he, ?_⟩
  have := Prg.All.exec eq σ1 _ (console_method_quiet hq hf a l h1)
  rw [he.1] at this; exact this

/-- **A call through another name never warns** (state.dev.console-log-syntactic): `log(p)` after `const log = console.log`, for every callee that is not a member expression (`Ex.call` stands for these calls only). -/
theorem console_indirect (hq : Quiet C) {g : Ex P} (hm : ∀ o k, g.core ≠ .member o k) {args : Args P} (used : Bool) {f : XJ P} {m : String} (hf : C.J.native f = some (.console m)) {l : List (XJ P)}
    {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} (hg : Runs eq (eval C true g) h σ f h1 σ1) (hl : Runs eq (evalArgs C args) h1 σ1 l h2 σ2) {r : Res P (XJ P)} {σ3 : Nat → SV P}
    (he : Ends eq (callValue C f .undef l) h2 σ2 r σ3) : Ends eq (eval C used (.call g args)) h σ r σ3 ∧ r.mem.warns = h2.warns := by
  constructor
  · rw [eval]
    refine hg.bind (hl.bind (Runs.bind (a := ()) (h1 := h2) (σ1 := σ2) ?_ he))
    have hw : consoleWarn C (.ident "") l = (M.pure () : M P Unit) := by simp [consoleWarn, isConsoleCall, warnIf]
    rw [hw]; exact Runs.pure _ _ _
  · have := Prg.All.exec eq σ2 _ (console_method_quiet hq hf .undef l h2)
    rw [he.1] at this; exact this

/-- A searching method that is called as a member of any expression (state.dev.equality-array-methods): the call is not a console call, so the expression has the value and the warning of `array_method`. -/
theorem array_method_expression (hq : Quiet C) {o : Ex P} {k : Key P} {args : Args P} (used : Bool) {a f : XJ P} {l : List (XJ P)} {m : Search} (hf : C.J.native f = some (.search m))
    (hc : ¬ ConsoleCallee C o k) {h h1 h2 : H P} {σ σ1 σ2 : Nat → SV P} (hr : CallRuns C eq o k args h σ a f l h1 σ1) {r : Option Nat}
    (hs : Runs eq (C.J.search m a (l[0]?.getD .undef) l[1]?) h1 σ1 r h2 σ2) :
    ∃ h3 σ3, Runs eq (eval C used (.callMember o k args)) h σ (C.J.found m r) h3 σ3 ∧
      Adds (SearchWarns C eq m a (l[0]?.getD .undef) l[1]? r h2 σ2) "state_proxy_equality_mismatch" h2 h3 := by
  obtain ⟨h3, σ3, k1, k2⟩ := array_method (eq := eq) hq hf hs
  refine ⟨h3, σ3, ?_, k2⟩
  obtain ⟨h4, e, h5, h6⟩ := console_call used hr
  have : h4.warns = h1.warns := h5.2 (fun hx => hc hx.2.1)
  have e : h4 = h1 := warns_eq e this; rw [e] at h6
  exact h6 _ _ k1

/-! ### Stale assignment values -/

/-- When an assignment expression with the value `w` warns (state.dev.assignment-value-stale): compiled code in development mode on the client; the value is used; the operator is `=`, `&&=`, `||=` or `??=`; and the value that the property has after the assignment is a
  state proxy that is not `w`. -/
structure Stale (C : Ctx P) (eq : Nat → SV P → SV P → Bool) (used : Bool) (op : AsgOp) (a : XJ P) (k : PKey) (w : XJ P) (h : H P) (σ : Nat → SV P) : Prop where
  compiled : C.E.dev = true ∧ C.client = true ∧ C.svelte = true
  used : used = true
  operator : op = .assign ∨ op = .and ∨ op = .or ∨ op = .nullish
  value : ∃ b h' σ', Runs eq (untrack (getMember C.E a k)) h σ b h' σ' ∧ isStateProxy C.E b = true ∧ xjEq C.E.O w b = false

theorem runs_staleCheck (hq : Quiet C) (used : Bool) (op : AsgOp) (a : XJ P) (k : PKey) (w : XJ P) (h : H P) (σ : Nat → SV P) :
    ∃ h1 σ1, Runs eq (staleCheck C used op a k w) h σ () h1 σ1 ∧ Adds (Stale C eq used op a k w h σ) "assignment_value_stale" h h1 := by
  unfold staleCheck
  have hop : op.keepsValue = true ↔ op = .assign ∨ op = .and ∨ op = .or ∨ op = .nullish := by cases op <;> simp [AsgOp.keepsValue]
  split
  · rename_i hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨o, h', σ', ho, hi⟩ := runs_attempt (eq := eq) (untrack (getMember C.E a k)) h σ
    refine ⟨_, _, ho.bind (runs_warnIf _ _ h' σ'), adds_warnIf ?_ _ (keepW_runs (keepW_attempt (keepW_untrack (KeepW.getMember hq.fns _ _))) ho)⟩
    constructor
    · intro hb
      cases o with
      | none => cases hb
      | some b =>
        simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at hb
        obtain ⟨h1, σ1, hx⟩ := (hi b).mp rfl
        exact ⟨checks_iff.mp hc.1.1, hc.1.2, hop.mp hc.2, b, h1, σ1, hx, hb.1, hb.2⟩
    · intro hs
      obtain ⟨b, h1, σ1, hx, h2, h3⟩ := hs.value
      rw [(hi b).mpr ⟨h1, σ1, hx⟩]; simp [h2, h3]
  · rename_i hc
    refine ⟨h, σ, Runs.pure _ _ _, fun hs => absurd ?_ hc, fun _ => rfl⟩
    rw [checks_iff.mpr hs.compiled, hs.used, hop.mpr hs.operator]; rfl

/-- The evaluation of an assignment expression up to the ownership check: the object, the key, the assignment, and the check of its value. -/
def assignChecked (C : Ctx P) (used : Bool) (op : AsgOp) (o : Ex P) (k : Key P) (v : Ex P) : M P (XJ P) :=
  M.bind (eval C true o) (fun a => M.bind (evalKey C k) (fun key => M.bind (assignTo C op a key (eval C true v)) (fun w => M.bind (staleCheck C used op a key w) (fun _ => M.pure w))))

theorem eval_assign (used : Bool) (op : AsgOp) (o : Ex P) (k : Key P) (v : Ex P) :
    eval C used (.assign op o k v) = M.bind (assignChecked C used op o k v) (fun w => M.bind (ownCheck C o k) (fun _ => M.pure w)) := by
  rw [eval, assignChecked]
  simp only [Pkg06Props06.bind_assoc]
  rfl

/-- **The value of an assignment expression** (state.dev.assignment-value-stale), for every operator, target, right operand, context and state. The object of the target gives `a`, its key `key`, and the assignment itself the value `w`. The expression has the value `w`,
  in every mode, and exactly one `assignment_value_stale` is added if `Stale` holds after the assignment, none otherwise (the other warnings that can follow are those of the ownership check, `ownership_mutation`). -/
theorem assignment_value_stale (hq : Quiet C) (used : Bool) (op : AsgOp) (o : Ex P) (k : Key P) (v : Ex P) {a w : XJ P} {key : PKey} {h h1 h2 h3 : H P} {σ σ1 σ2 σ3 : Nat → SV P}
    (ho : Runs eq (eval C true o) h σ a h1 σ1) (hk : Runs eq (evalKey C k) h1 σ1 key h2 σ2) (ha : Runs eq (assignTo C op a key (eval C true v)) h2 σ2 w h3 σ3) :
    ∃ h4 σ4 h5 σ5, Runs eq (assignChecked C used op o k v) h σ w h4 σ4 ∧ Adds (Stale C eq used op a key w h3 σ3) "assignment_value_stale" h3 h4 ∧
      Runs eq (eval C used (.assign op o k v)) h σ w h5 σ5 ∧ ∃ l, h5.warns = h4.warns ++ l ∧ ∀ c ∈ l, c = "ownership_invalid_mutation" := by
  obtain ⟨h4, σ4, k1, k2⟩ := runs_staleCheck (eq := eq) hq used op a key w h3 σ3
  have hc : Runs eq (assignChecked C used op o k v) h σ w h4 σ4 := ho.bind (hk.bind (ha.bind (k1.bind (Runs.pure _ _ _))))
  have ho : ∃ h5 σ5, Runs eq (ownCheck C o k) h4 σ4 () h5 σ5 := by
    unfold ownCheck
    split
    · exact ⟨_, _, Runs.pure _ _ _⟩
    · split
      · split
        · obtain ⟨b, h', σ', hb, _⟩ := runs_attempt (eq := eq) (M.bind _ (fun ks => M.bind (propGet C.args _) (fun v => follow C.E v ks))) h4 σ4
          exact ⟨_, _, hb.bind (runs_warnIf _ _ h' σ')⟩
        · exact ⟨_, _, Runs.pure _ _ _⟩
      · exact ⟨_, _, Runs.pure _ _ _⟩
  obtain ⟨h5, σ5, h6⟩ := ho
  refine ⟨h4, σ4, h5, σ5, hc, k2, ?_, ?_⟩
  · rw [eval_assign]; exact hc.bind (h6.bind (Runs.pure _ _ _))
  · have he : Emits (fun c => c = "ownership_invalid_mutation") (ownCheck C o k) := by
      unfold ownCheck
      split
      · exact .pure _
      · split
        · rename_i keys _ _ hks _
          split
          · exact .bind (.of_keepW (keepW_attempt (.bind (keepW_staticKeys hq _ _ hks) (fun _ => .bind (hq.args _) (fun _ => KeepW.follow hq.fns _ _))))) (fun _ => .warnIf (fun _ => rfl))
          · exact .pure _
        · exact .pure _
    obtain ⟨l, e1, e2⟩ := he.run eq σ4 h4
    rw [h6.1] at e1; exact ⟨l, e1, e2⟩

/-- A statement `o.k = v;` never warns: its value is not used (state.dev.assignment-value-stale). -/
theorem assignment_statement (op : AsgOp) (a : XJ P) (k : PKey) (w : XJ P) (h : H P) (σ : Nat → SV P) : ¬ Stale C eq false op a k w h σ := fun hs => nomatch hs.used

end SvelteReactivity.Pkg04State13
