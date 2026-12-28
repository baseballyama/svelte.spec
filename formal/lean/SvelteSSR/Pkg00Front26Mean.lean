/-
  Annex D.7 (SvelteSSR), work package 00-front-26: what exceptions, boundaries, `{#await}` and hydration mean for the source
  text (conformance.runtime.client, conformance.profile.hydration).

  * `throws_ok`: the translation of an expression throws what the expression throws, and otherwise has its value.
  * `nearest_some`, `nearest_none`, `raise_uncaught`: an exception goes to the innermost boundary around it that has `onerror` or
    `failed`, and leaves the operation exactly if there is none. `scan_*`: the same for exceptions while content is created.
  * `await_stale`, `await_gone`, `await_shown`, `boundary_shown`: a promise that is not the last one, or whose block is destroyed, changes
    nothing; and what an `{#await}` and a boundary mean for their state.
  * `batch_sees`: the document that user effects see.
  * `event_source`: what a handler does if it calls no `reset()`.
  * `hydrate_mount`: hydration of the HTML of `render` leaves the state and the side effects of `mountE true`.
-/
import SvelteSSR.Pkg00Front26Run

namespace SvelteSSR.Pkg00Front26

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## Expressions that throw -/

/-- What an expression of the translation says about an exception: `none` if there is none. -/
def thOf (S : Sto) (env : Env) (x : Option Exp) : Option Val := x.bind fun e => thrown (pv S (e.close env)).v

/-- Such an expression has the value `undefined`, or codes an exception. -/
def Tidy (S : Sto) (env : Env) (x : Option Exp) : Prop := ∀ e, x = some e → (pv S (e.close env)).v = .undef ∨ ∃ v : Val, (pv S (e.close env)).v = .list [v.code]

/-- The variables of the scope that say what a derived, a prop or a parameter throws are tidy. -/
def RhoOk (S : Sto) (env : Env) (r : Rho) : Prop := ∀ (i : Nat) (x : VarT), r[i]? = some x → Tidy S env (x.er.map .var)

/-- **The value of an expression of the source text**, evaluated as JavaScript does: from the left, up to the first exception. A variable
    throws if its declaration does. The signals say which identity a new array gets, as in `pv`. -/
def evE (S : Sto) (env : Env) (r : Rho) : Exp → Except Val V
  | .lit v => .ok ⟨v, none⟩
  | .var i => match r[i]? with
    | none => .ok ⟨.undef, none⟩
    | some x => match thOf S env (x.er.map .var) with
      | some v => .error v
      | none => .ok (pv S ((Exp.var x.ix).close env))
  | .add a b => do let x ← evE S env r a; let y ← evE S env r b; .ok ⟨x.v.add y.v, none⟩
  | .cat a b => do let x ← evE S env r a; let y ← evE S env r b; .ok ⟨.str (x.v.text ++ y.v.text), none⟩
  | .eq a b => do let x ← evE S env r a; let y ← evE S env r b; .ok ⟨.bool (x.same y), none⟩
  | .cond c a b => do let x ← evE S env r c; if x.v.truthy then evE S env r a else evE S env r b
  | .un .throw e => do let x ← evE S env r e; .error x.v
  | .un f e => do let x ← evE S env r e; .ok (unV f (newest ((sigs S ((vl r e).close env)).map S.ver)) x)

theorem thrown_code (v : Val) : thrown (.list [v.code]) = some v := by simp only [thrown, ofCode_code]

theorem tidy_none (S : Sto) (env : Env) : Tidy S env none := fun _ h => by cases h

theorem tidy_true {S : Sto} {env : Env} {e : Exp} (h : Tidy S env (some e)) :
    ((pv S (e.close env)).v.truthy = false ∧ thOf S env (some e) = none) ∨
      ((pv S (e.close env)).v.truthy = true ∧ ∃ v, thOf S env (some e) = some v) := by
  rcases h e rfl with h | ⟨v, h⟩
  · exact .inl (by simp only [thOf, Option.bind_some, h]; exact ⟨rfl, rfl⟩)
  · exact .inr (by simp only [thOf, Option.bind_some, h, thrown_code]; exact ⟨rfl, v, rfl⟩)

theorem pv_cond (S : Sto) (env : Env) (c a b : Exp) : pv S ((Exp.cond c a b).close env) =
    if (pv S (c.close env)).v.truthy then pv S (a.close env) else pv S (b.close env) := rfl

theorem andThen_ok {S : Sto} {env : Env} {x y : Option Exp} (hx : Tidy S env x) (hy : Tidy S env y) :
    Tidy S env (andThen x y) ∧ thOf S env (andThen x y) = (thOf S env x).or (thOf S env y) := by
  cases x with
  | none => exact ⟨hy, rfl⟩
  | some x =>
    cases y with
    | none => exact ⟨hx, by simp [andThen, thOf]⟩
    | some y =>
      rcases tidy_true hx with ⟨h, h'⟩ | ⟨h, v, h'⟩
      · refine ⟨fun e he => ?_, ?_⟩
        · cases he; rw [pv_cond]; simp only [h, Bool.false_eq_true, ite_false]; exact hy y rfl
        · rw [h']; simp only [andThen, thOf, Option.bind_some, pv_cond, h, Bool.false_eq_true, ite_false, Option.none_or]
      · refine ⟨fun e he => ?_, ?_⟩
        · cases he; rw [pv_cond]; simp only [h, ite_true]; exact hx x rfl
        · rw [h']
          simp only [andThen, thOf, Option.bind_some, pv_cond, h, ite_true] at h' ⊢
          rw [h']; rfl

/-- The result of an expression, from what the translation has for it. -/
def res (x : Option Val) (v : V) : Except Val V := match x with
  | some e => .error e
  | none => .ok v

theorem undef_tidy {S : Sto} {env : Env} {x : Option Exp} (h : Tidy S env x) :
    ((pv S ((x.getD (.lit .undef)).close env)).v = .undef ∨ ∃ v : Val, (pv S ((x.getD (.lit .undef)).close env)).v = .list [v.code]) ∧
      thrown (pv S ((x.getD (.lit .undef)).close env)).v = thOf S env x := by
  cases x with
  | none => exact ⟨.inl rfl, rfl⟩
  | some e => exact ⟨h e rfl, rfl⟩

theorem either_ok {S : Sto} {env : Env} (c : Exp) {x y : Option Exp} (hx : Tidy S env x) (hy : Tidy S env y) : Tidy S env (either c x y) ∧
    thOf S env (either c x y) = if (pv S (c.close env)).v.truthy then thOf S env x else thOf S env y := by
  have g1 := undef_tidy hx
  have g2 := undef_tidy hy
  have : (x = none ∧ y = none ∧ either c x y = none) ∨ either c x y = some (.cond c (x.getD (.lit .undef)) (y.getD (.lit .undef))) := by
    cases x <;> cases y <;> simp [either]
  rcases this with ⟨rfl, rfl, h⟩ | h
  · rw [h]; exact ⟨tidy_none _ _, by split <;> rfl⟩
  · rw [h]
    refine ⟨fun e he => ?_, ?_⟩
    · cases he; rw [pv_cond]; split
      · exact g1.1
      · exact g2.1
    · simp only [thOf, Option.bind_some, pv_cond]; split
      · exact g1.2
      · exact g2.2

/-- **An expression that throws** (sec-svelte-boundary, conformance.runtime.client): the two expressions that the translation has for an
    expression say together what JavaScript gives: the exception that is thrown first, or the value. -/
theorem throws_ok {S : Sto} {env : Env} {r : Rho} (h : RhoOk S env r) : ∀ e : Exp, Tidy S env (er r e) ∧
    evE S env r e = res (thOf S env (er r e)) (pv S ((vl r e).close env))
  | .lit v => ⟨tidy_none _ _, rfl⟩
  | .var i => by
    cases hr : r[i]? with
    | none => simp only [er, hr, Option.bind_none, Option.map_none, evE, vl]; exact ⟨tidy_none _ _, rfl⟩
    | some x =>
      have := h i x hr
      simp only [er, hr, Option.bind_some, evE, vl]
      exact ⟨this, rfl⟩
  | .add a b | .cat a b | .eq a b => by
    obtain ⟨a1, a2⟩ := throws_ok h a
    obtain ⟨b1, b2⟩ := throws_ok h b
    obtain ⟨c1, c2⟩ := andThen_ok a1 b1
    refine ⟨c1, ?_⟩
    simp only [evE, er, a2, b2, c2]
    cases thOf S env (er r a) <;> cases thOf S env (er r b) <;> rfl
  | .cond c a b => by
    obtain ⟨c1, c2⟩ := throws_ok h c
    obtain ⟨a1, a2⟩ := throws_ok h a
    obtain ⟨b1, b2⟩ := throws_ok h b
    obtain ⟨k1, k2⟩ := either_ok (vl r c) a1 b1
    obtain ⟨d1, d2⟩ := andThen_ok c1 k1
    refine ⟨d1, ?_⟩
    simp only [evE, er, c2, a2, b2]
    rw [d2, k2]
    simp only [vl, pv_cond]
    cases thOf S env (er r c) with
    | some v => rfl
    | none =>
      simp only [res, Option.none_or]
      by_cases ht : (pv S ((vl r c).close env)).v.truthy = true
      · simp only [ht, ite_true]; exact ite_eq_left ht
      · simp only [ht]; exact ite_eq_right ht
  | .un f e => by
    obtain ⟨e1, e2⟩ := throws_ok h e
    by_cases hf : f = .throw
    · subst hf
      have t1 : Tidy S env (some (.un .throw (vl r e))) := fun x hx => by
        cases hx; exact .inr ⟨(pv S ((vl r e).close env)).v, rfl⟩
      obtain ⟨d1, d2⟩ := andThen_ok e1 t1
      refine ⟨d1, ?_⟩
      have t2 : thOf S env (some (.un .throw (vl r e))) = some (pv S ((vl r e).close env)).v := thrown_code _
      simp only [evE, er, e2, d2, t2]
      cases thOf S env (er r e) <;> rfl
    · have h1 : er r (.un f e) = er r e := by cases f <;> first | rfl | exact absurd rfl hf
      have h2 : vl r (.un f e) = .un f (vl r e) := by cases f <;> first | rfl | exact absurd rfl hf
      have h3 : evE S env r (.un f e) = (do let x ← evE S env r e; .ok (unV f (newest ((sigs S ((vl r e).close env)).map S.ver)) x)) := by
        cases f <;> first | rfl | exact absurd rfl hf
      rw [h1, h2, h3, e2]
      refine ⟨e1, ?_⟩
      cases thOf S env (er r e) <;> rfl

/-! ## The boundary that takes an exception -/

/-- Whether the boundary `b` can take an exception of `P` (steps 2.a and 2.b of sec-invokeerrorboundary): it is around `P`, it has `onerror`
    or `failed` (svelte-boundary.able), and it is not the one that passes the exception on. -/
def Takes (no : Option Path) (P : Path) (b : Bnd) : Prop := b.able = true ∧ under b.L P = true ∧ no ≠ some b.L

/-- **The boundary that handles an exception** (sec-invokeerrorboundary, svelte-boundary.nested): it can take it, and no other one that can is
    further inside. -/
theorem nearest_some {no : Option Path} {P : Path} : ∀ {bs : List Bnd} {b : Bnd}, nearest no P bs = some b →
    b ∈ bs ∧ Takes no P b ∧ ∀ c ∈ bs, Takes no P c → c.L.length ≤ b.L.length
  | [], _, h => by cases h
  | x :: bs, b, h => by
    have ih := fun b h => nearest_some (no := no) (P := P) (bs := bs) (b := b) h
    simp only [nearest] at h
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
      split at h
      · rename_i hr
        cases h
        refine ⟨List.mem_cons_self, ⟨hx.1.1, hx.1.2, hx.2⟩, fun c hc ht => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · exact absurd ht (nearest_none_of hr c hc)
      · rename_i c hr
        obtain ⟨g1, g2, g3⟩ := ih c hr
        split at h
        · rename_i hl
          cases h
          refine ⟨List.mem_cons_self, ⟨hx.1.1, hx.1.2, hx.2⟩, fun d hd ht => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (g3 d hd ht) hl)
        · rename_i hl
          cases h
          refine ⟨List.mem_cons_of_mem _ g1, g2, fun d hd ht => ?_⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Nat.le_of_not_lt hl
          · exact g3 d hd ht
    · rename_i hx
      obtain ⟨g1, g2, g3⟩ := ih b h
      refine ⟨List.mem_cons_of_mem _ g1, g2, fun d hd ht => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact absurd (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩) hx
      · exact g3 d hd ht
where
  nearest_none_of {no : Option Path} {P : Path} : ∀ {bs : List Bnd}, nearest no P bs = none → ∀ c ∈ bs, ¬ Takes no P c
    | [], _, _, hc => by cases hc
    | x :: bs, h, c, hc => by
      simp only [nearest] at h
      split at h
      · split at h
        · cases h
        · split at h <;> cases h
      · rename_i hx
        rcases List.mem_cons.mp hc with rfl | hc
        · exact fun ht => hx (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
        · exact nearest_none_of h c hc

/-- No boundary handles the exception exactly if none can take it. -/
theorem nearest_none {no : Option Path} {P : Path} {bs : List Bnd} : nearest no P bs = none ↔ ∀ b ∈ bs, ¬ Takes no P b := by
  refine ⟨nearest_some.nearest_none_of, fun h => ?_⟩
  cases hn : nearest no P bs with
  | none => rfl
  | some b => obtain ⟨g1, g2, _⟩ := nearest_some hn; exact absurd g2 (h b g1)

/-- **An exception that no boundary handles** (step 4 of sec-invokeerrorboundary, svelte-boundary.no-handler, reactivity.error.effect-no-boundary): it leaves the operation, and it does so only
    if no boundary of the tree can take it (`W.holders`: a boundary takes nothing from its pending snippet). Otherwise the task of the innermost one is queued. -/
theorem raise_uncaught (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) {w : W} (h : w.halt = none) :
    ((raise p o no ex P v w).halt = some (.threw v) ↔ ∀ b ∈ w.holders o, ¬ Takes no P b) ∧
      ((raise p o no ex P v w).halt = none ↔ ∃ b ∈ w.holders o, Takes no P b ∧ (∀ c ∈ w.holders o, Takes no P c → c.L.length ≤ b.L.length) ∧
        (raise p o no ex P v w).tasks = w.tasks ++ [.fail b.L (w.born b) v]) := by
  rw [← nearest_none]
  cases hn : nearest no P (w.holders o) with
  | none =>
    have hr : raise p o no ex P v w = { w with halt := some (.threw v) } := by simp only [raise, hn]
    rw [hr]
    refine ⟨by simp, by simp, fun ⟨b, hb, ht, _⟩ => absurd ht (nearest_none.mp hn b hb)⟩
  | some b =>
    have hr : raise p o no ex P v w = takes p b v (w.add (contentStops o b ex)) := by simp only [raise, hn]
    obtain ⟨g1, g2, g3⟩ := nearest_some hn
    rw [hr]
    have hh : (takes p b v (w.add (contentStops o b ex))).halt = none := h
    exact ⟨by simp [hh], fun _ => ⟨b, g1, g2, g3, rfl⟩, fun _ => hh⟩

/-- **The task of a destroyed boundary does nothing** (step 1 of the task of sec-boundaryhandleerrornow): no boundary at its place, or one that was
    created later. So `onerror` is not called and no `failed` snippet is created for it. -/
theorem fail_gone (f : W → W) (k : Nat) {w : W} {L : Path} {i : Nat} (v : Val) (h : ∀ b, w.bnd L = some b → w.born b ≠ i) :
    task f k w (.fail L i v) = w ∧ task f k w (.show L i) = w := by
  have hs : w.same L i = none := by
    cases hb : w.bnd L with
    | none => simp [W.same, hb]
    | some b => simp [W.same, hb, h b hb]
  constructor <;> (simp only [task, hs]; split <;> rfl)

/-! ## Exceptions while content is created -/

theorem split_app : ∀ {a b : List Ev}, splitMark a = none → (splitMark (a ++ b) = none ↔ splitMark b = none) := by
  intro a b h
  induction a with
  | nil => rfl
  | cons e es ih =>
    simp only [splitMark] at h
    split at h
    · cases h
    · rename_i hm
      have h : splitMark es = none := by simpa using h
      simp only [List.cons_append, splitMark, hm, Option.map_eq_none_iff]
      exact ih h

theorem split_some : ∀ {evs b c : List Ev} {x : Tag × Val}, splitMark evs = some (b, x, c) →
    splitMark b = none ∧ ∃ e, markOf e = some x ∧ evs = b ++ e :: c
  | [], _, _, _, h => by cases h
  | e :: es, b, c, x, h => by
    simp only [splitMark] at h
    split at h
    · rename_i y hm; cases h; exact ⟨rfl, e, hm, rfl⟩
    · rename_i hm
      obtain ⟨⟨b', x', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨g1, d, g2, g3⟩ := split_some h1
      exact ⟨by simp only [splitMark, hm, g1, Option.map_none], d, g2, by rw [g3]; rfl⟩

theorem quiet_split : ∀ xs : List Ev, (∀ e ∈ xs, markOf e = none) → splitMark xs = none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [splitMark, h x List.mem_cons_self, quiet_split xs fun e he => h e (List.mem_cons_of_mem _ he), Option.map_none]

theorem unwind_quiet (n : Nd) (R : Path) (t : Tag) (evs : List Ev) : splitMark (unwind n R t evs) = none := by
  refine quiet_split _ fun e he => ?_
  simp only [unwind, List.mem_flatMap, Option.mem_toList, Option.map_eq_some_iff] at he
  obtain ⟨_, _, _, _, _, _, rfl⟩ := he
  rfl

/-- **No code runs after an exception in what it leaves** (step 5 of sec-updatereaction, sec-createboundary step 3): `scan` leaves no
    exception among the side effects; each boundary that takes one is the innermost new one around it, and an exception that
    leaves the new content has none. -/
theorem scan_ok (n : Nd) (news : List Bnd) : ∀ (k : Nat) (a evs : List Ev), splitMark a = none → evs.length ≤ k →
    splitMark (scan n news k a evs).1 = none ∧
      (∀ x ∈ (scan n news k a evs).2.1, ∃ e ∈ evs, ∃ t, markOf e = some (t, x.2) ∧ nearest none t.1 news = some x.1) ∧
      ∀ x, (scan n news k a evs).2.2 = some x → (∃ e ∈ evs, markOf e = some x) ∧ ∀ b ∈ news, ¬ Takes none x.1.1 b
  | 0, a, evs, h, hl => by
    have : evs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst this
    simp only [scan, List.append_nil]
    exact ⟨h, by simp, by simp⟩
  | k + 1, a, evs, h, hl => by
    simp only [scan]
    split
    · rename_i hs; exact ⟨(split_app h).mpr hs, by simp, by simp⟩
    · rename_i b t v c hs
      obtain ⟨g1, e, g2, g3⟩ := split_some hs
      have he : e ∈ evs := by rw [g3]; simp
      split
      · rename_i hn
        refine ⟨?_, by simp, fun x hx => ?_⟩
        · exact (split_app ((split_app h).mpr g1)).mpr (unwind_quiet _ _ _ _)
        · cases hx; exact ⟨⟨e, he, g2⟩, nearest_none.mp hn⟩
      · rename_i x hn
        have hc : ∀ d ∈ c.filter (fun e => !((evPath e).elim false (under x.L))), d ∈ evs := fun d hd => by
          rw [g3]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_filter.mp hd).1)
        have hl' : (c.filter fun e => !((evPath e).elim false (under x.L))).length ≤ k := by
          refine Nat.le_trans (List.length_filter_le _ _) ?_
          rw [g3, List.length_append, List.length_cons] at hl
          omega
        obtain ⟨i1, i2, i3⟩ := scan_ok n news k (a ++ b ++ [.log (some (x.L, 0)) tookL v] ++ unwind n x.L t (a ++ b)) _
          ((split_app ((split_app ((split_app h).mpr g1)).mpr rfl)).mpr (unwind_quiet n x.L t (a ++ b))) hl'
        refine ⟨i1, fun y hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨e, he, t, g2, hn⟩
          · obtain ⟨d, hd, t', g⟩ := i2 y hy; exact ⟨d, hc d hd, t', g⟩
        · obtain ⟨⟨d, hd, g⟩, g'⟩ := i3 y hy; exact ⟨⟨d, hc d hd, g⟩, g'⟩

/-! ## `{#await}` -/

/-- **A promise that is not the last one changes nothing** (await.latest, step 8.c.iv of sec-createawaitblock): when the block has run again for
    another value, the callback of an earlier promise does nothing. -/
theorem await_stale {k n : Nat} {L : Path} {i : Nat} {w : W} {r : Run} (hr : w.runs.lookup L = some r) (h : r.id ≠ i) : settled k n L i w = w := by
  unfold settled
  split
  · rename_i h1 _
    rw [hr] at h1; cases h1
    have : (r.id != i) = true := by simpa using h
    simp only [this, ite_true]
  · rfl

/-- **A promise whose block is destroyed changes nothing** (await.destroyed). -/
theorem await_gone {k n : Nat} {L : Path} {i : Nat} {w : W} (h : w.awt L = none) : settled k n L i w = w := by
  unfold settled; rw [h]

/-- The meaning of an `{#if}` on a variable of the runtime. -/
theorem sem_isN {fuel : Nat} {S : Sto} {x n v : Nat} {a b : List Sx} {L : Path} {env : Env} {sn : List (List CE → Path → See)}
    (h : (pv S ((Exp.var x).close env)).v = .num v) : ((Sx.ifb (isN x n) a b).sem fuel (seeA S) L env sn).dom =
      if v = n then (semL fuel (seeA S) a (L ++ [0]) 0 env sn).dom else (semL fuel (seeA S) b (L ++ [1]) 0 env sn).dom := by
  have h1 : (pv S ((isN x n).close env)).v.truthy = decide (v = n) := by
    show (Val.bool ((pv S ((Exp.var x).close env)).same ⟨.num n, none⟩)).truthy = _
    simp [Val.truthy, V.same, h, Val.isArr]
  simp only [Sx.sem, seeA, h1, decide_eq_true_eq]
  split <;> rfl

theorem sem_one (fuel : Nat) (S : Sto) (x : Sx) (L : Path) (i : Nat) (env : Env) (sn : List (List CE → Path → See)) :
    (semL fuel (seeA S) [x] L i env sn).dom = (x.sem fuel (seeA S) (L ++ [i]) env sn).dom := by
  simp only [semL, seeA, List.append_nil]

/-- **What an `{#await}` shows** (await.pending, await.fulfilled, await.rejected, sec-createawaitblock): for the state 1 the pending
    clause, for 2 the then clause, for 3 the catch clause, whose variables are the value and the reason (`low`), and nothing before
    the first microtask (state 0). With `client_dom` this is the DOM after every `flushSync()` that throws nothing. -/
theorem await_shown {fuel : Nat} {S : Sto} {m v : Nat} {p a b : List Sx} {L : Path} {env : Env} {sn : List (List CE → Path → See)}
    (h : (pv S ((Exp.var (m + 1)).close env)).v = .num v) : (semL fuel (seeA S) (awaitBody m p a b) L 0 env sn).dom =
      if v = 1 then (semL fuel (seeA S) p (L ++ [0] ++ [0]) 0 env sn).dom
      else if v = 2 then (semL fuel (seeA S) a (L ++ [0] ++ [1] ++ [0] ++ [0]) 0 env sn).dom
      else if v = 3 then (semL fuel (seeA S) b (L ++ [0] ++ [1] ++ [0] ++ [1] ++ [0] ++ [0]) 0 env sn).dom else [] := by
  simp only [awaitBody, sem_one, sem_isN h]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- **What a boundary shows** (sec-svelte-boundary, svelte-boundary.content, svelte-boundary.failed): for the mode 0 its content, for 2 the
    failed snippet, for 3 the pending snippet that hydration found, and otherwise nothing. -/
theorem boundary_shown {fuel : Nat} {S : Sto} {m v : Nat} {k f p : List Sx} {L : Path} {env : Env} {sn : List (List CE → Path → See)}
    (h : (pv S ((Exp.var m).close env)).v = .num v) : (semL fuel (seeA S) (bndBody m k f p) L 0 env sn).dom =
      if v = 0 then (semL fuel (seeA S) k (L ++ [0] ++ [0]) 0 env sn).dom
      else if v = 2 then (semL fuel (seeA S) f (L ++ [0] ++ [1] ++ [0] ++ [0]) 0 env sn).dom
      else if v = 3 then (semL fuel (seeA S) p (L ++ [0] ++ [1] ++ [0] ++ [1] ++ [0] ++ [0]) 0 env sn).dom else [] := by
  simp only [bndBody, sem_one, sem_isN h]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-! ## Events and writes -/

/-- The labels and values that the program logs. -/
def told (ls : List (Nat × Val)) : List (Nat × Val) := ls.filter fun x => x.1 != guardL

theorem told_logged (evs : List Ev) : logged (evs.filter fun e => match e with
    | .log _ l _ => l != guardL
    | _ => true) = told (logged evs) := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | log t l v =>
      simp only [List.filter_cons, logged, told, List.filterMap_cons] at ih ⊢
      split
      · simp only [List.filterMap_cons]; rw [ih]
      · exact ih
    | pre => simpa [List.filter_cons, logged, told] using ih
    | run => simpa [List.filter_cons, logged, told] using ih
    | stop => simpa [List.filter_cons, logged, told] using ih

theorem acts_append {S S1 S2 : Sto} {as bs : List CAct} {ls ls' : List (Nat × Val)} (h : Acts S as ls S1) (h' : Acts S1 bs ls' S2) :
    Acts S (as ++ bs) (ls ++ ls') S2 := by
  induction h with
  | nil => exact h'
  | log a b _ ih => exact .log a b (ih h')
  | set a b c d e _ ih => exact .set a b c d e (ih h')
  | skip _ ih => exact .skip (ih h')

theorem cut_one (a : CAct) (S : Sto) : (cutFn [a] S).1 = [a] := by
  cases a with
  | log l e => simp only [cutFn]; split <;> rfl
  | set => rfl
  | skip => rfl

/-- What a statement calls. -/
theorem callE_acts (a : CAct) {w : W} (hw : Wf w.S) : ∃ ls, Acts w.S [a] ls (callE [a] w).1.S ∧ (callE [a] w).1.halt = w.halt ∧
    logged (callE [a] w).1.evs = logged w.evs ++ told ls ∧ bnds (callE [a] w).1.t = bnds w.t := by
  have hS : (callE [a] w).1.S = (runFn none true [a] w.S).S := by simp only [callE, cut_one]; split <;> rfl
  refine ⟨_, hS ▸ fn_acts none [a] w.S hw, ?_⟩
  have he : ∀ x : W, x.ensure.halt = x.halt ∧ x.ensure.evs = x.evs := fun x => by
    unfold W.ensure; split
    · exact ⟨rfl, rfl⟩
    · dsimp only; split <;> exact ⟨rfl, rfl⟩
  simp only [callE, cut_one]
  split
  · exact ⟨rfl, by rw [← told_logged]; exact List.filterMap_append, rfl⟩
  · refine ⟨(he w).1, ?_, ?_⟩
    · rw [← told_logged]
      show logged (w.ensure.evs ++ _) = _
      rw [(he w).2]; exact List.filterMap_append
    · exact congrArg (List.filterMap toBnd) (specs_mark _ _ _ w.t)
where
  specs_mark (p : Phase) (S : Sto) (ws : List CE) : ∀ n : Nd, (n.map (markM p S ws)).specs = n.specs
    | .text _ => rfl
    | .el _ _ _ kids => specs_markL p S ws kids
    | .blk _ _ _ _ _ _ items => specs_markL p S ws items
    | .item _ _ _ _ kids => specs_markL p S ws kids
    | .inst _ _ _ tpl lates => by
      simp only [Nd.map, Nd.specs, specs_markL p S ws tpl, List.map_map]; rfl
  specs_markL (p : Phase) (S : Sto) (ws : List CE) : ∀ ns : List Nd, specsL (mapL (markM p S ws) ns) = specsL ns
    | [] => rfl
    | n :: ns => by simp only [mapL, specsL, specs_mark p S ws n, specs_markL p S ws ns]

/-- A function of a handler that calls no `reset()`: its statements run one after the other. -/
theorem handler_acts {t : Tm} : ∀ (as : List CAct) {w : W}, WOk true t w → w.halt = none →
    (∀ s e, CAct.set s e ∈ as → ∀ b ∈ bnds w.t, b.req ≠ s) →
    ∃ ls, Acts w.S as ls (handler as w).S ∧ logged (handler as w).evs = logged w.evs ++ told ls ∧ (handler as w).halt = none
  | [], w, _, hn, _ => ⟨[], .nil, by simp [handler, told], hn⟩
  | a :: as, w, h, hn, hr => by
    have key : handler (a :: as) w = handler as (callE [a] w).1 := by
      simp only [handler, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
      split
      · rename_i s e
        have : (bnds w.t).find? (fun b => decide (b.req = s)) = none :=
          List.find?_eq_none.mpr fun b hb => by simpa using hr s e List.mem_cons_self b hb
        simp only [this]
      · rfl
    obtain ⟨l1, a1, a2, a3, a4⟩ := callE_acts a h.wf
    obtain ⟨l2, b1, b2, b3⟩ := handler_acts as (callE_ok [a] h) (a2.trans hn) (by
      rw [a4]; exact fun s e he => hr s e (List.mem_cons_of_mem _ he))
    rw [key]
    exact ⟨l1 ++ l2, acts_append a1 b1, by rw [b2, a3]; simp [told, List.filter_append], b3⟩

/-- **An event** (conformance.runtime.client, sec-event-attributes-client): after a `flushSync()` that throws nothing, an event of any type runs the
    statements of the handlers that the source has for it, in the order of `dispatch`, if none of them calls the reset function
    of a boundary: the values that they log and those of the `$state` variables afterwards are those that `Acts` gives. -/
theorem event_source {hy thr : Bool} {p : AppY} {w : W} (h : ReachedE hy thr p w) (k : Nat) (hd : (flushSync k w).dead = false)
    (hn : (flushSync k w).halt = none) {o : Op} {e : Event} (ho : o.fires = some e)
    (hr : ∀ s x, CAct.set s x ∈ (dispatch e (((p.lower hy thr).sem (seeA (flushSync k w).S)).hands [])).flatten → ∀ b ∈ bnds (flushSync k w).t, b.req ≠ s) :
    ∃ ls, Acts (flushSync k w).S (dispatch e (((p.lower hy thr).sem (seeA (flushSync k w).S)).hands [])).flatten ls
        ((OpE.op o).run (flushSync k w)).S ∧
      logged ((OpE.op o).run (flushSync k w)).evs = logged (flushSync k w).evs ++ told ls ∧ ((OpE.op o).run (flushSync k w)).halt = none := by
  obtain ⟨_, _, g⟩ := client_finished h k hd hn
  have h1 : (flushSync k w).t.handlers [] = ((p.lower hy thr).sem (seeA (flushSync k w).S)).hands [] := by rw [← app_ok]; exact g.hands []
  have hw : WOk true (p.lower hy thr).lower.tm (flushSync k w) := by
    obtain ⟨os, rfl⟩ := h; exact (flushSync_ok k (runE_ok os (mountE_ok hy thr p))).1
  have : (OpE.op o).run (flushSync k w) = handler (dispatch e ((flushSync k w).t.handlers [])).flatten (flushSync k w) := by
    cases o <;> cases ho <;> simp [OpE.run, hn, hd, Op.fires]
  rw [this, h1]
  exact handler_acts _ hw hn hr

/-- **A write from outside** (sec-internalset): the variable has the value, and the others have theirs. -/
theorem write_source {w : W} (hd : w.dead = false) (hn : w.halt = none) (x : Src) (v : Val) :
    (((OpE.op (.write x v)).run w).S.val (.get x)).v = v ∧ ∀ y, y ≠ x → ((OpE.op (.write x v)).run w).S.val (.get y) = w.S.val (.get y) := by
  obtain ⟨a, _, c⟩ := set_val w.S x ⟨v, none⟩
  have : ((OpE.op (.write x v)).run w).S = (w.S.set (.get x) ⟨v, none⟩).1 := by simp [OpE.run, hn, hd, wr, W.put, W.m]
  rw [this]; exact ⟨a, c⟩

/-! ## What user effects see -/

/-- No exception and no `{#await}` disturbs RunEagerBlocks: none of the blocks that it re-runs throws or is an `{#await}`. -/
def eagerCalm : Nat → List BName → W → Bool
  | 0, _, _ => true
  | n + 1, o, w => (alarm w).isNone && w.woken.isNone && match nextB w.t o with
    | none => true
    | some (k, ks) => match stp (some k) w.S w.t with
      | none => true
      | some q => !loud q.evs && eagerCalm n (k :: ks ++ w.S.eager q.ws) (((w.commits (outer w.t k)).at ⟨q.S, q.n (markM .user w.S q.ws)⟩).add q.evs)

/-- The function of the user effect `s` does not throw in the state `w`, and neither does a block that it invalidates. -/
def turnCalm (w : W) (s : Spec) : Bool := match w.t.find s with
  | none => true
  | some x =>
    let d := dec x.e x.x w.S
    !d.2 || s.k = .destroy ||
      let S := d.1.sync w.t
      let c := cutFn s.fn S
      let r := runFn (some s.t) true c.1 S
      let w := w.add (x.stop ++ .run s.t s.l w.t.dom :: r.evs.filter fun e => (markOf e).isNone)
      let ds := if s.k = .user then r.deps else []
      let w := w.at ⟨r.S, w.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)⟩
      c.2.isNone && eagerCalm (eagers w) (S.eager r.ws) w

theorem absorb_quiet (hy : Bool) (p : Phase) (k : Nat) (o : Nd) (no : Option Path) {evs : List Ev} (w : W) (h : loud evs = false) :
    absorb hy p (k + 1) o no evs w = w.add evs := by simp only [absorb, h, Bool.not_false, ite_true]

theorem eager_dom : ∀ (n : Nat) (o : List BName) (w : W), eagerCalm n o w = true → (eagerE n o w).t.dom = w.t.dom
  | 0, _, _, _ => rfl
  | n + 1, o, w, h => by
    simp only [eagerCalm, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [eagerE, h.1.1, h.1.2]
    split
    · rfl
    · have h2 := h.2
      split
      · rfl
      · rename_i k ks hk
        rw [hk] at h2
        dsimp only at h2
        split
        · rfl
        · rename_i q hq
          rw [hq] at h2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
          have : absorb false .user deepest w.t none q.evs ((w.commits (outer w.t k)).at ⟨q.S, q.n (markM .user w.S q.ws)⟩) =
              ((w.commits (outer w.t k)).at ⟨q.S, q.n (markM .user w.S q.ws)⟩).add q.evs := absorb_quiet false .user 63 _ _ _ h2.1
          rw [this, eager_dom n _ _ h2.2]
          exact dom_eager k w.S (same_mark _ _ _) w.t q hq

theorem turn_dom {t : Tm} {w : W} (h : WOk true t w) (s : Spec) (hc : turnCalm w s = true) : (turnE w s).t.dom = w.t.dom := by
  unfold turnCalm at hc
  unfold turnE
  split
  · rfl
  split
  · rfl
  rename_i x hf
  rw [hf] at hc
  dsimp only at hc ⊢
  split
  · exact (turn_ok h s).2.1
  · rename_i hn
    simp only [hn, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    rw [hc.1]
    refine (dom_map (fun _ => ⟨rfl, rfl, rfl⟩) _).trans ((eager_dom _ _ _ hc.2).trans ?_)
    exact dom_map (fun _ => ⟨rfl, rfl, rfl⟩) w.t

/-- No turn of a list is disturbed. -/
def allCalm : List Spec → W → Bool
  | [], _ => true
  | s :: ss, w => turnCalm w s && allCalm ss (turnE w s)

theorem turns_dom {t : Tm} : ∀ (ss : List Spec) {w : W}, WOk true t w → allCalm ss w = true → (ss.foldl turnE w).t.dom = w.t.dom
  | [], _, _, _ => rfl
  | s :: ss, w, h, hc => by
    simp only [allCalm, Bool.and_eq_true] at hc
    exact (turns_dom ss (turnE_ok s h) hc.2).trans (turn_dom h s hc.1)

/-- **The document that user effects see** (conformance.runtime.client, reactivity.effect.order-update): if the rounds of a batch end without an
    exception, then every user effect whose turn comes before something throws in a user effect of this batch, and also the
    first one that throws, runs when the document is the finished one for the values that the traversal left (`turnE` records
    this document with the run). -/
theorem batch_sees {t : Tm} {k : Nat} {w : W} (h : WOk true t w) (hr : (roundsE k { w with t := w.t.map openM }).1.halt = none) :
    ∃ (w1 : W) (S1 : Sto), batchE k w = (roundsE k { w with t := w.t.map openM }).2.foldl turnE w1 ∧ ((seeA S1).tm t [] []).cur ∧
      ∀ a s b, (roundsE k { w with t := w.t.map openM }).2 = a ++ s :: b → allCalm a w1 = true →
        (a.foldl turnE w1).t.dom = ((seeA S1).tm t [] []).dom := by
  obtain ⟨g1, g2⟩ := roundsE_ok k (open_inv h)
  obtain ⟨s1, _, _, s3⟩ := see_ok g1.wf t [] [] _ (env_nil _) g1.good (g2 hr)
  refine ⟨({ (roundsE k { w with t := w.t.map openM }).1 with cq := [] }.at ⟨(roundsE k { w with t := w.t.map openM }).1.S,
      (comN (roundsE k { w with t := w.t.map openM }).1.t).2⟩).add
        (comEvs (roundsE k { w with t := w.t.map openM }).1.cq (roundsE k { w with t := w.t.map openM }).1.t),
    (roundsE k { w with t := w.t.map openM }).1.S, ?_, s3, fun a s b _ hc => ?_⟩
  · simp only [batchE, hr, Option.isSome_none, Bool.false_eq_true, ite_false]
  · have hi : Pkg00Front22.Inv false t ⟨(roundsE k { w with t := w.t.map openM }).1.S, (comN (roundsE k { w with t := w.t.map openM }).1.t).2⟩ :=
      ⟨g1.wf, com_good t [] [] _ g1.good⟩
    have hj := inv_sync (inv_true hi)
    refine Eq.trans (turns_dom (t := t) a ?_ hc) s1
    exact hj

/-! ## Hydration and the server -/

/-- **`hydrate` on the HTML of `render`** (conformance.profile.hydration), for every component whose server output the HTML parser reads back: it
    succeeds, and the state, the effects, the tasks and the side effects are those of `mountE true`. So `client_finished`, `client_dom`,
    `client_unmountE` and `event_source` with `hy = true` hold after hydration. -/
theorem hydrate_mount (M : Markers) (thr : Bool) (p : AppY) (h : Pkg00Front22.ReadBack M (p.lower true thr)) :
    hydrateE M thr p (parseHtml (Pkg00Front22.render M (p.lower true thr).lower))
      (splitHeads (M.opening .head) (parseHtml (Pkg00Front22.renderHead M (p.lower true thr).lower))) = some (mountE true thr p) := by
  obtain ⟨r, h1, h2, h3, _, h5⟩ := Pkg00Front22.hydrate_html M (p.lower true thr) h []
  unfold Pkg00Front22.hydrateOn Pkg00Front22.runHydrate at h1
  obtain ⟨g, g1, g2⟩ := Option.map_eq_some_iff.mp h1
  subst g2
  have e2 : g.1.S = (Pkg00Front22.inst (p.lower true thr).lower.tm [] [] .empty).S.sync (Pkg00Front22.inst (p.lower true thr).lower.tm [] [] .empty).n := h2
  have e3 : g.1.tree = some (Pkg00Front22.inst (p.lower true thr).lower.tm [] [] .empty).n := h3
  have e5 : g.2 = (Pkg00Front22.inst (p.lower true thr).lower.tm [] [] .empty).evs := by
    simp only [Pkg00Front11.plain, Pkg00Front22.runOps, Pkg00Front22.runClient, Pkg00Front22.mountApp, List.map_cons, List.map_nil] at h5
    exact (Prod.mk.inj (List.cons.inj h5).1).1
  unfold hydrateE
  rw [g1, Option.bind_some, e3, Option.map_some, e2, e5]
  rfl

/-- **`render`** (conformance.profile.hydration, svelte-boundary.server.default-rethrow, await.server.pending, await.server.value): it throws the first
    exception of the scripts and of the template, in the order of the document (`Cx.srv`), and otherwise returns HTML whose nodes, without comments and empty texts, are the DOM of the
    component for the first values: an `{#await}` with a promise shows its pending clause, and a boundary its pending snippet or its
    content. -/
theorem render_source (M : Markers) (thr : Bool) (p : AppY) : let r := Pkg00Front22.inst (p.lower true thr true).lower.tm [] [] .empty
    (∀ v, renderE M thr p = .error v ↔ serverThrow r.n r.evs = some v) ∧
    ∀ s, renderE M thr p = .ok s → wfList .html (Pkg00Front22.outNodes M (p.lower true thr).lower) = true →
      stripList (parseHtml s) = trimL ((p.lower true thr).sem (seeA (Pkg00Front22.mountApp (p.lower true thr).lower).1.S)).dom := by
  intro r
  simp only [renderE]
  constructor
  · intro v; split
    · rename_i x hx; exact ⟨fun h => by cases h; exact hx, fun h => by rw [show serverThrow r.n r.evs = some x from hx] at h; cases h; rfl⟩
    · rename_i hx; exact ⟨fun h => (by cases h), fun h => by rw [show serverThrow r.n r.evs = none from hx] at h; cases h⟩
  · intro s hs hw
    split at hs
    · cases hs
    · cases hs; exact server_source M (p.lower true thr) hw

end SvelteSSR.Pkg00Front26
