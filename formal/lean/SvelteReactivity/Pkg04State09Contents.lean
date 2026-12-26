/-
  Annex D.1, package 04-state-09: what the mutating methods do to an ordinary array (ECMA-262 23.1.3).

  Together with `run_sim`, these are the contents of a state proxy after a call: `push_eq`, `pop_eq`, `shift_eq`, `unshift_eq`, `splice_eq`, `fill_eq`, `copyWithin_eq`, `reverse_eq` and `sort_eq`, for all
  contents (with holes) and all arguments, when the resulting length is below 2³².

  Clause references: sec-state-proxy-arrays; ECMA-262 23.1.3.
-/
import SvelteReactivity.Pkg04State09Sim

namespace SvelteReactivity.Pkg04State09

open SvelteReactivity SvelteReactivity.StateExt SvelteReactivity.Pkg04State08

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {P : Type} [DecidableEq P] {le : XJ P → XJ P → Bool}

/-- An array has no elements at or beyond its length. -/
def Arr.Wf {V : Type} (A : Arr V) : Prop := ∀ n, A.len ≤ n → A.el n = none

theorem run_bind {V α β : Type} {q : OM V α} {g : α → OM V β} {A A' : Arr V} {a : α} (h : q A = some (a, A')) : (q >>= g) A = g a A' := by rw [om_bind, h]

theorem each_append (f : Nat → OM (XJ P) Unit) : ∀ (l1 l2 : List Nat) (A : Arr (XJ P)), each f (l1 ++ l2) A = (each f l1 >>= fun _ => each f l2) A
  | [], l2, A => (run_bind (q := each f []) (g := fun _ => each f l2) (a := ()) (A' := A) rfl).symm
  | n :: l1, l2, A => by
    show (f n >>= fun _ => each f (l1 ++ l2)) A = ((f n >>= fun _ => each f l1) >>= fun _ => each f l2) A
    simp only [om_bind]
    cases h : f n A with
    | none => rfl
    | some p =>
      obtain ⟨u, B⟩ := p
      have := each_append f l1 l2 B
      rw [om_bind] at this
      exact this

/-- The elements `el`, with a length between that of `A` and the bound `b`. -/
def Upd {α : Type} (res : Option (α × Arr (XJ P))) (a : α) (A : Arr (XJ P)) (b : Nat) (el : Nat → Option (XJ P)) : Prop := ∃ L, A.len ≤ L ∧ L ≤ max A.len b ∧ res = some (a, ⟨L, el⟩)

theorem move_upd (A : Arr (XJ P)) {fr to : Nat} (h : to + 1 < 2 ^ 32) : Upd (move (valOps le) fr to A) () A (to + 1) (fun x => if x = to then A.el fr else A.el x) := by
  have e : move (valOps le) fr to A = (if (A.el fr).isSome then ((valOps le).get fr >>= fun x => (valOps le).set to x) else (valOps le).del to) A := run_bind (q := (valOps le).has fr) rfl
  rw [e]
  cases hf : A.el fr with
  | none => exact ⟨A.len, Nat.le_refl _, Nat.le_max_left _ _, rfl⟩
  | some v =>
    refine ⟨max A.len (to + 1), Nat.le_max_left _ _, Nat.le_refl _, ?_⟩
    refine (run_bind (q := (valOps le).get fr) (a := v) (A' := A) (by show some ((A.el fr).getD _, A) = _; rw [hf]; rfl)).trans ?_
    show (if to + 1 < 2 ^ 32 then some ((), A.set to v) else none) = _
    rw [ite_eq_left h]; rfl

/-- A block moves to a lower index, or to a place that it does not overlap, in ascending order. -/
theorem up_upd (A : Arr (XJ P)) (s c d : Nat) : ∀ m, (c ≤ d ∨ d + m ≤ c) → s + c + m < 2 ^ 32 →
    Upd (each (fun k => move (valOps le) (k + d) (k + c)) (List.range' s m) A) () A (s + c + m) (fun x => if s + c ≤ x ∧ x < s + c + m then A.el (x - c + d) else A.el x)
  | 0, _, _ => ⟨A.len, Nat.le_refl _, Nat.le_max_left _ _, by
      show some ((), A) = _
      refine congrArg (fun f => some ((), (⟨A.len, f⟩ : Arr (XJ P)))) (funext fun x => ?_)
      rw [ite_eq_right (by omega)]⟩
  | m + 1, hd, hb => by
    obtain ⟨L, h1, h2, h3⟩ := up_upd A s c d m (by omega) (by omega)
    obtain ⟨L', h4, h5, h6⟩ := move_upd (le := le) ⟨L, fun x => if s + c ≤ x ∧ x < s + c + m then A.el (x - c + d) else A.el x⟩ (fr := s + m + d) (to := s + m + c) (by omega)
    dsimp only at h4 h5
    refine ⟨L', by omega, by omega, ?_⟩
    rw [List.range'_concat, each_append, run_bind h3, Nat.one_mul]
    show (move (valOps le) (s + m + d) (s + m + c) >>= fun _ => pure ()) _ = _
    rw [run_bind h6]
    refine congrArg (fun f => some ((), (⟨L', f⟩ : Arr (XJ P)))) (funext fun x => ?_)
    dsimp only
    by_cases hx : x = s + m + c
    · subst hx
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right hx]
      by_cases hy : s + c ≤ x ∧ x < s + c + m
      · rw [ite_eq_left hy, ite_eq_left (by omega)]
      · rw [ite_eq_right hy, ite_eq_right (by omega)]

/-- A block moves to a higher index in descending order. -/
theorem down_upd (s c d : Nat) (hd : d ≤ c) : ∀ (m : Nat) (A : Arr (XJ P)), s + c + m < 2 ^ 32 →
    Upd (each (fun k => move (valOps le) (k + d) (k + c)) (List.range' s m).reverse A) () A (s + c + m) (fun x => if s + c ≤ x ∧ x < s + c + m then A.el (x - c + d) else A.el x)
  | 0, A, _ => ⟨A.len, Nat.le_refl _, Nat.le_max_left _ _, by
      show some ((), A) = _
      refine congrArg (fun f => some ((), (⟨A.len, f⟩ : Arr (XJ P)))) (funext fun x => ?_)
      rw [ite_eq_right (by omega)]⟩
  | m + 1, A, hb => by
    obtain ⟨L', h4, h5, h6⟩ := move_upd (le := le) A (fr := s + m + d) (to := s + m + c) (by omega)
    obtain ⟨L, h1, h2, h3⟩ := down_upd s c d hd m ⟨L', fun x => if x = s + m + c then A.el (s + m + d) else A.el x⟩ (by omega)
    dsimp only at h1 h2 h3
    refine ⟨L, by omega, by omega, ?_⟩
    rw [List.range'_concat, List.reverse_append, Nat.one_mul]
    show (move (valOps le) (s + m + d) (s + m + c) >>= fun _ => each _ (List.range' s m).reverse) A = _
    rw [run_bind h6, h3]
    refine congrArg (fun f => some ((), (⟨L, f⟩ : Arr (XJ P)))) (funext fun x => ?_)
    by_cases hx : x = s + m + c
    · subst hx
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
      congr 1; omega
    · by_cases hy : s + c ≤ x ∧ x < s + c + m
      · rw [ite_eq_left hy, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right (by omega)]

theorem set_run' (A : Arr (XJ P)) {n : Nat} (h : n + 1 < 2 ^ 32) (v : XJ P) : (valOps le).set n v A = some ((), A.set n v) := by
  show (if n + 1 < 2 ^ 32 then some ((), A.set n v) else none) = _
  rw [ite_eq_left h]

theorem setLen_run (A : Arr (XJ P)) {n : Nat} (h : n < 2 ^ 32) : (valOps le).setLen n A = some ((), A.setLen n) := by
  show (if n < 2 ^ 32 then some ((), A.setLen n) else none) = _
  rw [ite_eq_left h]

theorem setAll_upd : ∀ (l : List (XJ P)) (s : Nat) (A : Arr (XJ P)), s + l.length < 2 ^ 32 →
    Upd (setAll (valOps le) s l A) () A (s + l.length) (fun x => if s ≤ x ∧ x < s + l.length then l[x - s]? else A.el x)
  | [], s, A, _ => ⟨A.len, Nat.le_refl _, Nat.le_max_left _ _, by
      show some ((), A) = _
      refine congrArg (fun f => some ((), (⟨A.len, f⟩ : Arr (XJ P)))) (funext fun x => ?_)
      rw [ite_eq_right (by simp only [List.length_nil]; omega)]⟩
  | v :: l, s, A, h => by
    simp only [List.length_cons] at h ⊢
    obtain ⟨L, h1, h2, h3⟩ := setAll_upd l (s + 1) (A.set s v) (by omega)
    simp only [Arr.set] at h1 h2 h3
    refine ⟨L, by omega, by omega, ?_⟩
    refine (run_bind (q := (valOps le).set s v) (set_run' A (by omega) v)).trans (h3.trans ?_)
    refine congrArg (fun f => some ((), (⟨L, f⟩ : Arr (XJ P)))) (funext fun x => ?_)
    by_cases hx : x = s
    · subst hx
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; rfl
    · by_cases hy : s + 1 ≤ x ∧ x < s + 1 + l.length
      · rw [ite_eq_left hy, ite_eq_left (by omega), show x - s = (x - (s + 1)) + 1 by omega]; rfl
      · rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right (by omega)]

/-- [[Delete]] of the indices of a list. -/
theorem delAll_run : ∀ (ns : List Nat) (A : Arr (XJ P)), each (valOps le).del ns A = some ((), ⟨A.len, fun x => if x ∈ ns then none else A.el x⟩)
  | [], A => by
    show some ((), A) = _
    exact congrArg (fun f => some ((), (⟨A.len, f⟩ : Arr (XJ P)))) (funext fun x => (ite_eq_right List.not_mem_nil).symm)
  | n :: ns, A => by
    refine (run_bind (q := (valOps le).del n) (a := ()) (A' := A.del n) rfl).trans ((delAll_run ns _).trans ?_)
    refine congrArg (fun f => some ((), (⟨A.len, f⟩ : Arr (XJ P)))) (funext fun x => ?_)
    simp only [Arr.del, List.mem_cons]
    by_cases hx : x = n <;> by_cases hy : x ∈ ns <;> simp [hx, hy]

/-! ### The methods -/

variable {A : Arr (XJ P)}

theorem out_congr {α : Type} {a : α} {n : Nat} {f g : Nat → Option (XJ P)} (h : ∀ x, f x = g x) : some (a, (⟨n, f⟩ : Arr (XJ P))) = some (a, ⟨n, g⟩) := by rw [funext h]

/-- **`push`** appends its arguments and returns the new length. -/
theorem push_eq (hA : A.Wf) (l : List (XJ P)) (h : A.len + l.length < 2 ^ 32) :
    Pkg04State09.push (valOps le) l A = some (.num (A.len + l.length), ⟨A.len + l.length, fun k => if k < A.len then A.el k else l[k - A.len]?⟩) := by
  obtain ⟨L, h1, h2, h3⟩ := setAll_upd (le := le) l A.len A h
  refine (run_bind (q := (valOps le).len) rfl).trans ((run_bind h3).trans ((run_bind (setLen_run _ h)).trans ?_))
  refine out_congr (fun x => ?_)
  dsimp only
  by_cases hx : x < A.len + l.length
  · rw [ite_eq_left hx]
    by_cases hy : x < A.len
    · rw [ite_eq_right (by omega), ite_eq_left hy]
    · rw [ite_eq_left (by omega), ite_eq_right hy]
  · rw [ite_eq_right hx, ite_eq_right (by omega), List.getElem?_eq_none (by omega)]

/-- **`pop`** removes the last element and returns it. -/
theorem pop_eq {n : Nat} (hn : A.len = n + 1) (h : A.len < 2 ^ 32) : Pkg04State09.pop (valOps le) A = some (.val ((A.el n).getD .undef), ⟨n, fun k => if k < n then A.el k else none⟩) := by
  refine (run_bind (q := (valOps le).len) rfl).trans ?_
  rw [ite_eq_right (by omega)]
  simp only [hn, Nat.add_sub_cancel]
  refine (run_bind (q := (valOps le).get n) rfl).trans ((run_bind (q := (valOps le).del n) (a := ()) rfl).trans ((run_bind (setLen_run _ (by omega))).trans ?_))
  refine out_congr (fun x => ?_)
  by_cases hx : x < n
  · simp only [Arr.del, hx, ite_true]; rw [ite_eq_right (by omega)]
  · simp only [hx, ite_false]

/-- `pop` and `shift` of an empty array. -/
theorem empty_eq (hA : A.Wf) (hn : A.len = 0) : Pkg04State09.pop (valOps le) A = some (.val .undef, A) ∧ Pkg04State09.shift (valOps le) A = some (.val .undef, A) := by
  have e : A.setLen 0 = A := by
    obtain ⟨n, f⟩ := A
    cases hn
    exact congrArg (Arr.mk 0) (funext fun x => (ite_eq_right (Nat.not_lt_zero x)).trans (hA x (Nat.zero_le _)).symm)
  have : (do (valOps le).setLen 0; pure (Out.val (XJ.undef : XJ P)) : OM (XJ P) (Out (XJ P))) A = some (.val .undef, A) := by
    refine (run_bind (setLen_run A (by decide))).trans ?_
    rw [e]; rfl
  constructor <;> refine (run_bind (q := (valOps le).len) rfl).trans ?_ <;> rw [ite_eq_left hn] <;> exact this

/-- **`shift`** removes the first element, returns it, and moves the others, with the holes. -/
theorem shift_eq (hA : A.Wf) (hn : A.len ≠ 0) (h : A.len < 2 ^ 32) : Pkg04State09.shift (valOps le) A = some (.val ((A.el 0).getD .undef), ⟨A.len - 1, fun k => A.el (k + 1)⟩) := by
  obtain ⟨L, h1, h2, h3⟩ := up_upd (le := le) A 0 0 1 (A.len - 1) (.inl (by omega)) (by omega)
  refine (run_bind (q := (valOps le).len) rfl).trans ?_
  rw [ite_eq_right hn, List.range_eq_range']
  refine (run_bind (q := (valOps le).get 0) rfl).trans ((run_bind h3).trans ((run_bind (q := (valOps le).del (A.len - 1)) (a := ()) rfl).trans ((run_bind (setLen_run _ (by omega))).trans ?_)))
  refine out_congr (fun x => ?_)
  simp only [Arr.del]
  by_cases hx : x < A.len - 1
  · rw [ite_eq_left hx, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right hx, hA _ (by omega)]

/-- **`unshift`** inserts its arguments at the start and returns the new length. -/
theorem unshift_eq (hA : A.Wf) (l : List (XJ P)) (h : A.len + l.length < 2 ^ 32) :
    Pkg04State09.unshift (valOps le) l A = some (.num (A.len + l.length), ⟨A.len + l.length, fun k => if k < l.length then l[k]? else A.el (k - l.length)⟩) := by
  refine (run_bind (q := (valOps le).len) rfl).trans ?_
  dsimp only
  split
  · rename_i h0
    refine (run_bind (setLen_run _ h)).trans (out_congr (fun x => ?_))
    rw [h0, ite_eq_right (Nat.not_lt_zero x)]
    by_cases hx : x < A.len
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), hA _ (by omega)]
  · obtain ⟨L, h1, h2, h3⟩ := down_upd (le := le) 0 l.length 0 (Nat.zero_le _) A.len A (by omega)
    rw [List.range_eq_range']
    refine (run_bind h3).trans ?_
    obtain ⟨L', h4, h5, h6⟩ := setAll_upd (le := le) l 0 ⟨L, fun x => if 0 + l.length ≤ x ∧ x < 0 + l.length + A.len then A.el (x - l.length + 0) else A.el x⟩ (by omega)
    refine (run_bind h6).trans ((run_bind (setLen_run _ h)).trans (out_congr (fun x => ?_)))
    dsimp only
    by_cases hx : x < A.len + l.length
    · rw [ite_eq_left hx]
      by_cases hy : x < l.length
      · rw [ite_eq_left (by omega), ite_eq_left hy]; rfl
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right hy]; rfl
    · rw [ite_eq_right hx, ite_eq_right (by omega), hA _ (by omega)]

theorem gets_run : ∀ (ns : List Nat) (A : Arr (XJ P)), gets (valOps le) ns A = some (ns.map A.el, A)
  | [], _ => rfl
  | n :: ns, A => by
    refine (run_bind (q := (valOps le).has n) rfl).trans ?_
    cases h : A.el n with
    | none => refine (run_bind (gets_run ns A)).trans ?_; simp only [List.map_cons, h]; rfl
    | some v =>
      refine (run_bind (q := (valOps le).get n) (a := v) (A' := A) (by show some ((A.el n).getD _, A) = _; rw [h]; rfl)).trans ((run_bind (gets_run ns A)).trans ?_)
      simp only [List.map_cons, h]; rfl

/-- **`splice`** removes `dc` elements from the index `s`, inserts its arguments there, and returns the removed elements with their holes (`s` and `dc` are the clamped arguments). -/
theorem splice_eq (hA : A.Wf) (start del : Option Int) (l : List (XJ P)) {s dc : Nat} (hs : s = rel A.len (start.getD 0)) (hd : dc = spliceCount start del A.len s) (h1 : A.len + l.length < 2 ^ 32) :
    s + dc ≤ A.len ∧ Pkg04State09.splice (valOps le) start del l A = some (.list ((List.range' s dc).map A.el),
      ⟨A.len - dc + l.length, fun k => if k < s then A.el k else if k < s + l.length then l[k - s]? else A.el (k - l.length + dc)⟩) := by
  have hsl : s ≤ A.len := by rw [hs]; unfold rel; split <;> omega
  have hdl : dc ≤ A.len - s := by rw [hd]; unfold spliceCount; split <;> omega
  refine ⟨by omega, ?_⟩
  refine (run_bind (q := (valOps le).len) rfl).trans ?_
  dsimp only
  rw [← hs, ← hd]
  refine (run_bind (gets_run _ A)).trans ?_
  -- the last steps, after the block behind the removed elements was moved
  have rest : ∀ (B : Arr (XJ P)), (∀ x, x < A.len - dc + l.length → ¬ (s ≤ x ∧ x < s + l.length) → B.el x = if x < s then A.el x else A.el (x - l.length + dc)) →
      (do setAll (valOps le) s l; (valOps le).setLen (A.len - dc + l.length); pure (Out.list ((List.range' s dc).map A.el)) : OM (XJ P) (Out (XJ P))) B =
        some (.list ((List.range' s dc).map A.el), ⟨A.len - dc + l.length, fun k => if k < s then A.el k else if k < s + l.length then l[k - s]? else A.el (k - l.length + dc)⟩) := by
    intro B hB
    obtain ⟨L, _, _, h6⟩ := setAll_upd (le := le) l s B (by omega)
    refine (run_bind h6).trans ((run_bind (setLen_run _ (by omega))).trans (out_congr (fun x => ?_)))
    dsimp only
    by_cases hx : x < A.len - dc + l.length
    · rw [ite_eq_left hx]
      by_cases hy : s ≤ x ∧ x < s + l.length
      · rw [ite_eq_left hy, ite_eq_right (by omega), ite_eq_left hy.2]
      · rw [ite_eq_right hy, hB x hx hy]
        by_cases hz : x < s
        · rw [ite_eq_left hz, ite_eq_left hz]
        · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right (by omega)]
    · rw [ite_eq_right hx, ite_eq_right (by omega), ite_eq_right (by omega), hA _ (by omega)]
  have moved : ∀ x, x < A.len - dc + l.length → ¬ (s ≤ x ∧ x < s + l.length) →
      (if s + l.length ≤ x ∧ x < s + l.length + (A.len - dc - s) then A.el (x - l.length + dc) else A.el x) = if x < s then A.el x else A.el (x - l.length + dc) := by
    intro x hx hy
    by_cases hz : x < s
    · rw [ite_eq_right (by omega), ite_eq_left hz]
    · rw [ite_eq_left (by omega), ite_eq_right hz]
  split
  · obtain ⟨L, _, _, h6⟩ := up_upd (le := le) A s l.length dc (A.len - dc - s) (.inl (by omega)) (by omega)
    refine (run_bind h6).trans ((run_bind (delAll_run _ _)).trans (rest _ (fun x hx hy => ?_)))
    dsimp only
    rw [ite_eq_right (by simp only [List.mem_reverse, List.mem_range'_1]; omega)]
    exact moved x hx hy
  · split
    · obtain ⟨L, _, _, h6⟩ := down_upd (le := le) s l.length dc (by omega) (A.len - dc - s) A (by omega)
      exact (run_bind h6).trans (rest _ moved)
    · refine rest _ (fun x hx hy => ?_)
      split
      · rfl
      · congr 1; omega

/-- **`fill`** assigns its value to the indices of the range. -/
theorem fill_eq (v : XJ P) (start : Int) (fin : Option Int) (h : A.len < 2 ^ 32) :
    Pkg04State09.fill (valOps le) v start fin A = some (.self, ⟨A.len, fun k => if rel A.len start ≤ k ∧ k < relEnd A.len fin then some v else A.el k⟩) := by
  have he : relEnd A.len fin ≤ A.len := by unfold relEnd; split; exact Nat.le_refl _; unfold rel; split <;> omega
  have go : ∀ (m s : Nat) (B : Arr (XJ P)), s + m ≤ B.len → B.len < 2 ^ 32 → each (fun k => (valOps le).set k v) (List.range' s m) B = some ((), ⟨B.len, fun k => if s ≤ k ∧ k < s + m then some v else B.el k⟩) := by
    intro m
    induction m with
    | zero => intro s B _ _; exact out_congr (α := Unit) (f := B.el) (fun x => by rw [ite_eq_right (by omega)])
    | succ m ih =>
      intro s B h1 h2
      have e : (B.set s v).len = B.len := by simp only [Arr.set]; omega
      refine (run_bind (q := (valOps le).set s v) (set_run' B (by omega) v)).trans ((ih (s + 1) _ (by omega) (by omega)).trans ?_)
      rw [e]
      refine out_congr (fun x => ?_)
      simp only [Arr.set]
      by_cases hx : x = s
      · rw [ite_eq_right (by omega), ite_eq_left hx, ite_eq_left (by omega)]
      · by_cases hy : s + 1 ≤ x ∧ x < s + 1 + m
        · rw [ite_eq_left hy, ite_eq_left (by omega)]
        · rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right (by omega)]
  refine (run_bind (q := (valOps le).len) rfl).trans ?_
  by_cases hr : rel A.len start ≤ relEnd A.len fin
  · refine (run_bind (go _ _ A (by omega) h)).trans (out_congr (fun x => ?_))
    rw [show rel A.len start + (relEnd A.len fin - rel A.len start) = relEnd A.len fin by omega]
  · rw [show relEnd A.len fin - rel A.len start = 0 by omega]
    exact (run_bind (q := each _ (List.range' _ 0)) (a := ()) (A' := A) rfl).trans (out_congr (fun x => by rw [ite_eq_right (by omega)]))

/-- **`copyWithin`** copies the elements and the holes of the source range to the target, also when they overlap. -/
theorem copyWithin_eq (target start : Int) (fin : Option Int) (h : A.len < 2 ^ 32) {to fr count : Nat} (ht : to = rel A.len target) (hf : fr = rel A.len start) (hc : count = min (relEnd A.len fin - fr) (A.len - to)) :
    Pkg04State09.copyWithin (valOps le) target start fin A = some (.self, ⟨A.len, fun k => if to ≤ k ∧ k < to + count then A.el (k - to + fr) else A.el k⟩) := by
  have hto : to ≤ A.len := by rw [ht]; unfold rel; split <;> omega
  refine (run_bind (q := (valOps le).len) rfl).trans ?_
  rw [← ht, ← hf, ← hc, List.range_eq_range']
  have e : (fun j => move (valOps le) (fr + j) (to + j)) = (fun j => move (valOps le) (j + fr) (j + to)) := by funext j; rw [Nat.add_comm fr, Nat.add_comm to]
  rw [e]
  have fin' : ∀ {res : Option (Unit × Arr (XJ P))}, Upd res () A (0 + to + count) (fun x => if 0 + to ≤ x ∧ x < 0 + to + count then A.el (x - to + fr) else A.el x) →
      res = some ((), ⟨A.len, fun k => if to ≤ k ∧ k < to + count then A.el (k - to + fr) else A.el k⟩) := by
    rintro res ⟨L, h1, h2, rfl⟩
    have : L = A.len := by omega
    subst this
    simp only [Nat.zero_add]
  split
  · refine (run_bind (fin' (down_upd (le := le) 0 to fr (by omega) count A (by omega)))).trans rfl
  · refine (run_bind (fin' (up_upd (le := le) A 0 to fr count (by omega) (by omega)))).trans rfl

/-- One step of `reverse` exchanges two elements, or an element and a hole. -/
theorem revStep_run (B : Arr (XJ P)) {lo hi : Nat} (h1 : lo < hi) (h2 : hi < B.len) (h : B.len < 2 ^ 32) :
    revStep (valOps le) lo hi B = some ((), ⟨B.len, fun k => if k = lo then B.el hi else if k = hi then B.el lo else B.el k⟩) := by
  have e1 : ∀ (n : Nat) (v : XJ P) (C : Arr (XJ P)), n < B.len → C.len = B.len → (valOps le).set n v C = some ((), ⟨B.len, fun k => if k = n then some v else C.el k⟩) := by
    intro n v C hn hC
    rw [set_run' C (by omega) v]
    simp only [Arr.set, hC, Nat.max_eq_left (show n + 1 ≤ B.len by omega)]
  have e2 : ∀ (n : Nat) (C : Arr (XJ P)), C.len = B.len → (valOps le).del n C = some ((), ⟨B.len, fun k => if k = n then none else C.el k⟩) := by
    intro n C hC; rw [← hC]; rfl
  refine (run_bind (q := (valOps le).has lo) rfl).trans ?_
  cases hl : B.el lo with
  | none =>
    refine (run_bind (q := pure _) rfl).trans ((run_bind (q := (valOps le).has hi) rfl).trans ?_)
    cases hu : B.el hi with
    | none => exact (run_bind (q := pure _) rfl).trans (out_congr (α := Unit) (f := B.el) (fun x => by
        by_cases hx : x = lo
        · rw [ite_eq_left hx, hx, hl]
        · rw [ite_eq_right hx]; by_cases hy : x = hi
          · rw [ite_eq_left hy, hy, hu]
          · rw [ite_eq_right hy]))
    | some u =>
      refine (run_bind (q := (valOps le).get hi) (a := u) (A' := B) (by show some ((B.el hi).getD _, B) = _; rw [hu]; rfl)).trans ((run_bind (e1 lo u B (by omega) rfl)).trans ((e2 hi _ (by rfl)).trans (out_congr (fun x => ?_))))
      dsimp only
      by_cases hx : x = lo
      · rw [ite_eq_right (by omega), ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
  | some v =>
    refine (run_bind (q := (valOps le).get lo) (a := v) (A' := B) (by show some ((B.el lo).getD _, B) = _; rw [hl]; rfl)).trans ((run_bind (q := (valOps le).has hi) rfl).trans ?_)
    cases hu : B.el hi with
    | none =>
      refine (run_bind (q := pure _) rfl).trans ((run_bind (e2 lo B rfl)).trans ((e1 hi v _ (by omega) (by rfl)).trans (out_congr (fun x => ?_))))
      dsimp only
      by_cases hx : x = lo
      · rw [ite_eq_right (by omega), ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
    | some u =>
      refine (run_bind (q := (valOps le).get hi) (a := u) (A' := B) (by show some ((B.el hi).getD _, B) = _; rw [hu]; rfl)).trans ((run_bind (e1 lo u B (by omega) rfl)).trans ((e1 hi v _ (by omega) (by rfl)).trans (out_congr (fun x => ?_))))
      dsimp only
      by_cases hx : x = lo
      · rw [ite_eq_right (by omega), ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]

/-- **`reverse`** puts the element, or the hole, at `n - 1 - k` at the index `k`. -/
theorem reverse_eq (hA : A.Wf) (h : A.len < 2 ^ 32) : Pkg04State09.reverse (valOps le) A = some (.self, ⟨A.len, fun k => if k < A.len then A.el (A.len - 1 - k) else none⟩) := by
  have go : ∀ m, m ≤ A.len / 2 → each (fun lo => revStep (valOps le) lo (A.len - 1 - lo)) (List.range m) A =
      some ((), ⟨A.len, fun k => if k < A.len ∧ (k < m ∨ A.len - 1 - k < m) then A.el (A.len - 1 - k) else A.el k⟩) := by
    intro m
    induction m with
    | zero => intro _; exact out_congr (α := Unit) (f := A.el) (fun x => by rw [ite_eq_right (by omega)])
    | succ m ih =>
      intro hm
      rw [List.range_succ, each_append, run_bind (ih (by omega))]
      refine (run_bind (revStep_run (le := le) _ (by omega) (by dsimp only; omega) (by exact h))).trans (out_congr (α := Unit) (fun x => ?_))
      dsimp only
      by_cases hx : x = m
      · subst hx
        rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right hx]
        by_cases hy : x = A.len - 1 - m
        · rw [ite_eq_left hy, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right hy]
          by_cases hz : x < A.len ∧ (x < m ∨ A.len - 1 - x < m)
          · rw [ite_eq_left hz, ite_eq_left (by omega)]
          · rw [ite_eq_right hz, ite_eq_right (by omega)]
  refine (run_bind (q := (valOps le).len) rfl).trans ((run_bind (go _ (Nat.le_refl _))).trans (out_congr (fun x => ?_)))
  by_cases hx : x < A.len
  · rw [ite_eq_left hx]
    by_cases hy : x < A.len / 2 ∨ A.len - 1 - x < A.len / 2
    · rw [ite_eq_left ⟨hx, hy⟩]
    · rw [ite_eq_right (by omega)]; congr 1; omega
  · rw [ite_eq_right hx, ite_eq_right (by omega), hA x (by omega)]

/-- The insertion of `insertM`, for a comparison without effects. -/
def ins {V : Type} (le : V → V → Bool) (x : V) : List V → List V
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: ins le x ys
/-- The sort of `sortM`, for a comparison without effects. -/
def isort {V : Type} (le : V → V → Bool) : List V → List V
  | [] => []
  | x :: xs => ins le x (isort le xs)

theorem insertM_run (x : XJ P) : ∀ (l : List (XJ P)) (A : Arr (XJ P)), insertM (valOps le) x l A = some (ins le x l, A)
  | [], _ => rfl
  | y :: ys, A => by
    refine (run_bind (q := (valOps le).le x y) rfl).trans ?_
    unfold ins
    split
    · rfl
    · exact (run_bind (insertM_run x ys A)).trans rfl

theorem sortM_run : ∀ (l : List (XJ P)) (A : Arr (XJ P)), sortM (valOps le) l A = some (isort le l, A)
  | [], _ => rfl
  | x :: xs, A => (run_bind (sortM_run xs A)).trans (insertM_run x _ A)

theorem ins_perm {V : Type} (le : V → V → Bool) (x : V) : ∀ l : List V, (ins le x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold ins; split
    · exact .refl _
    · exact ((ins_perm le x ys).cons y).trans (.swap x y ys)

theorem isort_perm {V : Type} (le : V → V → Bool) : ∀ l : List V, (isort le l).Perm l
  | [] => .refl _
  | x :: xs => (ins_perm le x _).trans ((isort_perm le xs).cons x)

/-- For a comparison that is total and transitive on the values of the list, the result is in order. -/
theorem isort_sorted {V : Type} {le : V → V → Bool} : ∀ l : List V, (∀ a b, a ∈ l → b ∈ l → le a b = true ∨ le b a = true) →
    (∀ a b c, a ∈ l → b ∈ l → c ∈ l → le a b = true → le b c = true → le a c = true) → (isort le l).Pairwise (fun a b => le a b = true)
  | [], _, _ => .nil
  | x :: xs, tot, tr => by
    have go : ∀ l : List V, (∀ y ∈ l, y ∈ xs) → l.Pairwise (fun a b => le a b = true) → (ins le x l).Pairwise (fun a b => le a b = true) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.pairwise_singleton _ _
      | cons y ys ih =>
        intro hm h
        have h' := List.pairwise_cons.1 h
        have hy := List.mem_cons_of_mem x (hm y List.mem_cons_self)
        unfold ins; split
        · rename_i hx
          refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
          rcases List.mem_cons.1 hz with rfl | hz
          · exact hx
          · exact tr _ _ _ List.mem_cons_self hy (List.mem_cons_of_mem x (hm z (List.mem_cons_of_mem _ hz))) hx (h'.1 z hz)
        · rename_i hx
          refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih (fun z hz => hm z (List.mem_cons_of_mem _ hz)) h'.2⟩
          rcases List.mem_cons.1 ((ins_perm le x ys).mem_iff.1 hz) with rfl | hz
          · exact (tot _ _ List.mem_cons_self hy).resolve_left hx
          · exact h'.1 z hz
    exact go _ (fun y hy => (isort_perm le xs).mem_iff.1 hy) (isort_sorted xs (fun a b ha hb => tot a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
      (fun a b c ha hb hc => tr a b c (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc)))

/-- The sort is stable: values that compare equal keep their order, that is, the values of any set of values that compare equal with each other are in the order of the list. -/
theorem isort_stable {V : Type} {le : V → V → Bool} {p : V → Bool} (hp : ∀ a b, p a = true → p b = true → le a b = true) : ∀ l : List V, (isort le l).filter p = l.filter p
  | [] => rfl
  | x :: xs => by
    have go : ∀ l : List V, (ins le x l).filter p = (x :: l).filter p := by
      intro l
      induction l with
      | nil => rfl
      | cons y ys ih =>
        unfold ins; split
        · rfl
        · rename_i hx
          rw [List.filter_cons, ih]
          cases hpx : p x <;> cases hpy : p y <;> simp [hpx, hpy]
          exact absurd (hp x y hpx hpy) hx
    show (ins le x (isort le xs)).filter p = _
    rw [go, List.filter_cons, List.filter_cons, isort_stable hp xs]

/-- **`sort`**: the elements that are present, sorted with the comparison, then the undefined ones, then the holes. The sorted list is a permutation (`isort_perm`), it is in order (`isort_sorted`), and equal elements keep their
  order (`isort_stable`). -/
theorem sort_eq (hA : A.Wf) (h : A.len < 2 ^ 32) {xs : List (XJ P)} (hx : xs = ((List.range A.len).map A.el).filterMap id) :
    Pkg04State09.sort (valOps le) A = some (.self, ⟨A.len, fun k => (isort le (xs.filter (fun x => !isU x)) ++ xs.filter isU)[k]?⟩) := by
  have hlen : (isort le (xs.filter (fun x => !isU x)) ++ xs.filter isU).length = xs.length := by
    rw [List.length_append, (isort_perm le _).length_eq]
    induction xs with
    | nil => rfl
    | cons a l ih => clear ih hx; induction (a :: l) with
      | nil => rfl
      | cons a l ih => cases ha : isU a <;> simp only [List.filter_cons, ha, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, List.length_cons] <;> omega
  have hle : xs.length ≤ A.len := by
    rw [hx]; refine Nat.le_trans (List.length_filterMap_le _ _) ?_; simp
  refine (run_bind (q := (valOps le).len) rfl).trans ((run_bind (gets_run _ A)).trans ?_)
  dsimp only
  rw [← hx]
  refine (run_bind (sortM_run _ A)).trans ?_
  obtain ⟨L, h1, h2, h3⟩ := setAll_upd (le := le) (isort le (xs.filter (fun x => !isU x)) ++ xs.filter isU) 0 A (by omega)
  have hL : L = A.len := by rw [hlen] at h2; omega
  subst hL
  refine (run_bind h3).trans ((run_bind (delAll_run _ _)).trans (out_congr (fun x => ?_)))
  dsimp only
  rw [hlen]
  by_cases hx1 : x < xs.length
  · rw [ite_eq_right (by rw [List.mem_range'_1]; omega), ite_eq_left (by omega)]; rfl
  · rw [List.getElem?_eq_none (i := x) (by omega)]
    by_cases hx2 : x < A.len
    · rw [ite_eq_left (by rw [List.mem_range'_1]; omega)]
    · rw [ite_eq_right (by rw [List.mem_range'_1]; omega), ite_eq_right (by omega), hA x (by omega)]

end SvelteReactivity.Pkg04State09
