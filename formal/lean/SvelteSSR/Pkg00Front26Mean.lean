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

/-- **The boundary of a derived that throws** (step 4 of sec-handleerror, svelte-boundary.catch.update-outside-derived): one of the deriveds that the exception has passed is in the tree, around the
    place `P` that read it, and the boundary is the innermost one around the instance of this derived that is able to handle errors. -/
theorem owned_some {w : W} {o : Nd} {P : Path} {v : Val} {b : Bnd} (h : w.owned o P v = some b) :
    ∃ m ∈ (Val.notes 8 v).1, ∃ s ∈ o.specs, s.l = ownM ∧ (∃ e, s.fn = [.log m e]) ∧ under s.t.1 P = true ∧
      b ∈ w.holders o ∧ Takes none s.t.1 b ∧ ∀ c ∈ w.holders o, Takes none s.t.1 c → c.L.length ≤ b.L.length := by
  obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  have g := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨g1, g2⟩, g3⟩ := g
  refine ⟨m, hm, s, List.mem_of_find?_eq_some hs, g1, ?_, g2, nearest_some h⟩
  split at g3
  · rename_i i e hf; rw [hf]; exact ⟨e, by rw [of_decide_eq_true g3]⟩
  · cases g3

/-- **An exception that no boundary handles** (step 3 of sec-invokeerrorboundary, svelte-boundary.no-handler, reactivity.error.effect-no-boundary): it leaves the operation if no boundary of the tree
    can take it (`W.holders`: a boundary takes nothing from its pending snippet, and none takes the exceptions of `unmount`). Otherwise the innermost one catches it. If a derived threw it, the
    boundary around the owner of the derived comes first (`owned_some`). -/
theorem raise_uncaught (f : Nd → List Ev → W → W) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) :
    (∀ b, w.owned o P v = some b → raise f p o no ex P v w = catches f p o ex none b v w) ∧
    (w.owned o P v = none →
      ((∀ b ∈ w.holders o, ¬ Takes no P b) → raise f p o no ex P v w = { w with halt := some (.threw (plain v)), left := P }) ∧
      ((∃ b ∈ w.holders o, Takes no P b) → ∃ b ∈ w.holders o, Takes no P b ∧ (∀ c ∈ w.holders o, Takes no P c → c.L.length ≤ b.L.length) ∧
        raise f p o no ex P v w = catches f p o ex (some P) b v w)) := by
  refine ⟨fun b h => by simp only [raise, h], fun h => ⟨fun hn => ?_, fun ⟨b, hb, ht⟩ => ?_⟩⟩
  · simp only [raise, h, nearest_none.mpr hn]
  · cases hn : nearest no P (w.holders o) with
    | none => exact absurd ht (nearest_none.mp hn b hb)
    | some b' =>
      obtain ⟨g1, g2, g3⟩ := nearest_some hn
      exact ⟨b', g1, g2, g3, by simp only [raise, h, hn]⟩

theorem takes_halt (p : Phase) (b : Bnd) (v : Val) (w : W) : (takes p b v w).halt = w.halt := rfl

/-- **A boundary that takes an exception** (sec-boundaryhandleerrornow, reactivity.error.teardown): the teardown functions of its content run, and while they do it is the boundary that takes their
    exceptions, too; then its task is queued with the exception that the program threw. -/
theorem catches_task (f : Nd → List Ev → W → W) (p : Phase) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) {w : W} (hd : b.L ∉ w.dying) (hg : (w.S.val (.get b.mode)).v ≠ gone)
    (hn : (f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying }).halt = none) :
    (catches f p o ex P b v w).tasks = (f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying }).tasks ++
      [.fail b.L (W.born { f o (w.contentStops o b P ex) { w with dying := b.L :: w.dying } with dying := w.dying } b) (plain v)] ∧
      (catches f p o ex P b v w).halt = none := by
  have : (w.dying.contains b.L) = false := by simpa using hd
  simp only [catches, this, Bool.false_eq_true, ite_false, hg, hn, Option.isSome_none]
  exact ⟨rfl, by rw [takes_halt]⟩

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

/-- **No code runs after an exception in what it leaves** (step 5 of sec-updatereaction, sec-createboundary step 3): `scan` leaves no
    exception among the side effects; each boundary that takes one is the innermost new one around it, and an exception that
    leaves the new content has none. -/
theorem scan_ok (news : List Bnd) : ∀ (k : Nat) (a evs : List Ev), splitMark a = none → evs.length ≤ k →
    splitMark (scan news k a evs).1 = none ∧
      (∀ x ∈ (scan news k a evs).2.1, ∃ e ∈ evs, ∃ t, markOf e = some (t, x.2) ∧ nearest none t.1 news = some x.1) ∧
      ∀ x, (scan news k a evs).2.2 = some x → (∃ e ∈ evs, markOf e = some x) ∧ ∀ b ∈ news, ¬ Takes none x.1.1 b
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
        · exact (split_app h).mpr g1
        · cases hx; exact ⟨⟨e, he, g2⟩, nearest_none.mp hn⟩
      · rename_i x hn
        have hc : ∀ d ∈ c.filter (fun e => !((evPath e).elim false (under x.L))), d ∈ evs := fun d hd => by
          rw [g3]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_filter.mp hd).1)
        have hl' : (c.filter fun e => !((evPath e).elim false (under x.L))).length ≤ k := by
          refine Nat.le_trans (List.length_filter_le _ _) ?_
          rw [g3, List.length_append, List.length_cons] at hl
          omega
        obtain ⟨i1, i2, i3⟩ := scan_ok news k (a ++ b ++ [.log (some t) tookL v]) _
          ((split_app ((split_app h).mpr g1)).mpr rfl) hl'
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

theorem cut_one (h : Val → Bool) (a : CAct) (S : Sto) : (cutFn h [a] S).1 = [a] := by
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

/-- A run with this in the place of `absorb` ends as soon as it creates or destroys content, or something throws. -/
def halts : Nd → List Ev → W → W := fun _ _ w => { w with halt := some .depth }

/-- No exception and no `{#await}` disturbs RunEagerBlocks: none of the blocks that it re-runs throws or is an `{#await}`. -/
def eagerCalm : Nat → List BName → W → Bool
  | 0, _, _ => true
  | n + 1, o, w => (alarm w).isNone && w.woken.isNone && match nextB w.t o with
    | none => true
    | some (k, ks) =>
      let w := renew (outer w.t k) w
      match stp (some k) w.S w.t with
      | none => true
      | some q => !loud q.evs && eagerCalm n (k :: ks ++ w.S.eager q.ws) (((w.commits (outer w.t k)).at ⟨q.S, q.n (markM .user w.S q.ws)⟩).add q.evs)

/-- The function of the user effect `s` does not throw in the state `w`, it has no nested effects and calls no reset function, and it invalidates no block that throws. -/
def turnCalm (w : W) (s : Spec) : Bool := w.halt.isSome || match w.t.find s with
  | none => true
  | some x =>
    x.x.st = .dirty && x.x.nx = some .dirty ||
    let d := dec x.e x.x w.S
    !d.2 || s.k = .destroy || (asked x w.S).isNone &&
      let S := d.1.sync w.t
      match (prgs w.t).find? fun P => s.l = readL && P.reader = s.t with
      | some P => let r := runPrg halts .user P s ({ w with S := S }.add [.run s.t s.l w.t.dom]); r.1.halt.isNone && eagerCalm (eagers r.1) (S.eager r.2) r.1
      | none =>
      let c := cutFn (fun v => (w.owned w.t s.t.1 v).isNone) s.fn S
      let r := runFn (some s.t) true c.1 S
      let ds := if s.k = .user then r.deps else []
      let w := tell halts .user s 0 (resetsOf w 0 c.1) r.evs
        (((w.saw S r.ws).add (x.stop ++ [.run s.t s.l w.t.dom])).at ⟨r.S, w.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)⟩)
      c.2.isNone && w.halt.isNone && eagerCalm (eagers w) (S.eager r.ws) w

theorem renew_dom (k : BName) (w : W) : (renew k w).t.dom = w.t.dom := by
  unfold renew
  split
  · split
    · exact dom_map (same_mark _ _ _) w.t
    · rfl
  · rfl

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
        · exact renew_dom _ w
        · rename_i q hq
          rw [hq] at h2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
          rw [show ∀ x, absorb false .user deepest (renew (outer w.t k) w).t none q.evs x = x.add q.evs from absorb_quiet .user 63 _ _ h2.1, eager_dom n _ _ h2.2]
          exact (dom_eager k _ (same_mark _ _ _) _ q hq).trans (renew_dom _ w)

/-- The state `b` is what the run gives also without `halts`, if `halts` was not called, and then the document is that of `d`. -/
def Same (d : W) (b c : W) : Prop := b.halt = none → c = b ∧ b.t.dom = d.t.dom

theorem same_catches (f : Nd → List Ev → W → W) (p : Phase) (o : Nd) (ex : List Tag) (P : Option Path) (b : Bnd) (v : Val) (w : W) :
    (catches halts p o ex P b v w).halt = none → catches f p o ex P b v w = catches halts p o ex P b v w ∧ (catches halts p o ex P b v w).t.dom = w.t.dom := by
  unfold catches
  split
  · exact fun _ => ⟨rfl, rfl⟩
  · split
    · exact fun _ => ⟨rfl, rfl⟩
    · intro h; simp [halts] at h

theorem same_raise (f : Nd → List Ev → W → W) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) :
    (raise halts p o no ex P v w).halt = none → raise f p o no ex P v w = raise halts p o no ex P v w ∧ (raise halts p o no ex P v w).t.dom = w.t.dom := by
  unfold raise
  split
  · exact same_catches f p o ex _ _ v w
  · exact same_catches f p o ex _ _ v w
  · intro h; cases h

theorem ensure_halt (w : W) : w.ensure.halt = w.halt := by
  unfold W.ensure
  split
  · rfl
  · dsimp only; split <;> rfl

theorem same_reset (f : Nd → List Ev → W → W) (p : Phase) (b : Bnd) (w : W) (g : List Ev → List Ev) :
    (reset1 (fun o _ evs w => halts o (g evs) w) p b w).halt = none →
      reset1 (fun o _ evs w => f o (g evs) w) p b w = reset1 (fun o _ evs w => halts o (g evs) w) p b w ∧ (reset1 (fun o _ evs w => halts o (g evs) w) p b w).t.dom = w.t.dom := by
  unfold reset1
  split
  · intro h
    simp [halts, ensure_halt] at h
  · exact fun _ => ⟨rfl, rfl⟩

theorem saw_t (S : Sto) (ws : List CE) (w : W) : (w.saw S ws).t = w.t := congrArg M.t (saw_m S ws w)

theorem look_t (w : W) (td : Bool) (e : CE) : (w.look td e).1.t = w.t := by unfold W.look; split <;> rfl

theorem assign_dom (p : Phase) (td : Bool) (s : Src) (x : V) (w : W) : (w.assign p td s x).t.dom = w.t.dom := by
  have he : (if p = .out then w.ensure else w).t = w.t := by
    split
    · exact congrArg M.t (ensure_m w)
    · rfl
  unfold W.assign
  dsimp only
  split
  · exact (dom_map (same_mark _ _ _) _).trans (by rw [he])
  · show (Nd.map _ (if p = .out then w.ensure else w).t).dom = _
    exact (dom_map (same_mark _ _ _) _).trans (by rw [he])

/-- `execP` ends at once if something has left it. -/
theorem execP_halted (f : Nd → List Ev → W → W) (p : Phase) (td : Bool) (P : Prg) : ∀ (as : List CAct) (k i : Nat) (a : PS), a.w.halt.isSome → (execP f p td P k i as a) = a
  | [], _, _, _, _ => by simp only [execP]
  | c :: as, k + 1, i, a, h => by simp only [execP]; exact execP_halted f p td P as _ _ a h
  | .skip :: as, 0, i, a, h => by simp only [execP]; exact execP_halted f p td P as _ _ a h
  | .set s e :: as, 0, i, a, h => by simp [execP, h]
  | .log l e :: as, 0, i, a, h => by simp [execP, h]

theorem caught_depth {a : PS} (h : a.caught.w.halt = none) (hd : ∀ v, a.w.halt ≠ some (.threw v)) : a.caught = a ∧ a.w.halt = none := by
  unfold PS.caught at h ⊢
  split
  · rename_i v h1 _; exact absurd h1 (hd v)
  · rename_i hx; split at h
    · rename_i v h1 _; exact absurd h1 (hd v)
    · exact ⟨rfl, h⟩

theorem same_execP (f : Nd → List Ev → W → W) (p : Phase) (td : Bool) (P : Prg) : ∀ (as : List CAct) (k i : Nat) (a : PS),
    (execP halts p td P k i as a).w.halt = none → execP f p td P k i as a = execP halts p td P k i as a ∧ (execP halts p td P k i as a).w.t.dom = a.w.t.dom
  | [], k, i, a => fun _ => by simp only [execP]; exact ⟨trivial, trivial⟩
  | c :: as, k + 1, i, a => by simp only [execP]; exact same_execP f p td P as _ _ a
  | .skip :: as, 0, i, a => by simp only [execP]; exact same_execP f p td P as _ _ a
  | .set s e :: as, 0, i, a => by
    simp only [execP]
    split
    · exact fun _ => ⟨rfl, rfl⟩
    split
    · intro h
      rw [execP_halted _ _ _ _ _ _ _ _ (by simp [PS.caught, halts])] at h
      simp [PS.caught, halts] at h
    split
    · rename_i b _
      intro h
      have ht : ∀ v, (reset1 (fun o _ evs w => halts o evs w) p b a.w).halt ≠ some (.threw v) := fun v => by
        unfold reset1; split
        · simp [halts, ensure_halt]
        · intro hh; rw [show (a.w.add _).halt = a.w.halt from rfl] at hh; exact absurd (show (a.w.halt.isSome || a.err.isSome) = true by rw [hh]; rfl) ‹_›
      have hn : ({ a with w := reset1 (fun o _ evs w => halts o evs w) p b a.w } : PS).caught.w.halt = none := by
        cases hx : ({ a with w := reset1 (fun o _ evs w => halts o evs w) p b a.w } : PS).caught.w.halt with
        | none => rfl
        | some x => rw [execP_halted _ _ _ _ _ _ _ _ (by simp [hx]), hx] at h; cases h
      obtain ⟨g1, g2⟩ := caught_depth hn ht
      obtain ⟨r1, r2⟩ := same_reset f p b a.w id g2
      simp only [id] at r1 r2
      obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
      rw [r1]
      exact ⟨i1, i2.trans (by rw [g1]; exact r2)⟩
    · intro h
      obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
      exact ⟨i1, i2.trans ((assign_dom _ _ _ _ _).trans (by rw [look_t]))⟩
  | .log l e :: as, 0, i, a => by
    simp only [execP]
    split
    · exact fun _ => ⟨rfl, rfl⟩
    split
    · split
      · intro h
        obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
        exact ⟨i1, i2.trans (by rw [look_t])⟩
      · split
        · rename_i b _
          intro h
          have hn : ∀ v, (execP halts p td P 0 (i + 1) as { w := catches halts p (a.w.look td e).1.t [] none b v (a.w.look td e).1, done := i :: a.done, err := a.err, rd := a.rd ++ (a.w.look td e).2.2, ws := a.ws }).w.halt = none →
              (catches halts p (a.w.look td e).1.t [] none b v (a.w.look td e).1).halt = none := fun v h => by
            cases hx : (catches halts p (a.w.look td e).1.t [] none b v (a.w.look td e).1).halt with
            | none => rfl
            | some x => rw [execP_halted _ _ _ _ _ _ _ _ (by simp [hx])] at h; simp only [hx] at h; cases h
          have hn := hn _ h
          obtain ⟨r1, r2⟩ := same_catches f p _ [] none b _ _ hn
          obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
          rw [r1]
          exact ⟨i1, i2.trans (r2.trans (by rw [look_t]))⟩
        · split
          · intro h
            obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
            exact ⟨i1, i2.trans (by rw [look_t])⟩
          · exact fun _ => ⟨rfl, by rw [look_t]⟩
    · split
      · intro h
        obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
        exact ⟨i1, i2.trans (by show (a.w.look td e).1.t.dom = _; rw [look_t])⟩
      · exact fun _ => ⟨rfl, by rw [look_t]⟩
      · intro h
        obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
        exact ⟨i1, i2.trans (by rw [look_t])⟩
      · intro h
        obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
        exact ⟨i1, i2.trans (by rw [look_t])⟩
      · intro h
        obtain ⟨i1, i2⟩ := same_execP f p td P as _ _ _ h
        exact ⟨i1, i2.trans (by rw [look_t])⟩

theorem wr_dom (p : Phase) (s : Src) (v : Val) (m : M) : (wr p s v m).t.dom = m.t.dom := dom_map (same_mark _ _ _) m.t

theorem same_runTd (f : Nd → List Ev → W → W) (p : Phase) (w : W) (P : Prg) :
    (runTd halts p w P).halt = none → runTd f p w P = runTd halts p w P ∧ (runTd halts p w P).t.dom = w.t.dom := by
  unfold runTd
  split
  · intro h
    have key := same_execP f p true P P.td 0 0 { w := w.put (wr p (P.cell 1) .undef w.m) }
    dsimp only at h
    split at h
    · rename_i he
      obtain ⟨k1, k2⟩ := key h
      dsimp only
      rw [k1, he]
      exact ⟨rfl, k2.trans (wr_dom _ _ _ _)⟩
    · rename_i v he
      have hn : (execP halts p true P 0 0 P.td { w := w.put (wr p (P.cell 1) .undef w.m) }).w.halt = none := by
        have hc : ∀ o ex P b v (w : W), (catches halts p o ex P b v w).halt = none → w.halt = none := fun o ex P b v w h => by
          unfold catches at h
          split at h
          · exact h
          · split at h
            · exact h
            · simp [halts] at h
        unfold raise at h
        split at h
        · exact hc _ _ _ _ _ _ h
        · exact hc _ _ _ _ _ _ h
        · cases h
      obtain ⟨k1, k2⟩ := key hn
      dsimp only
      rw [k1, he]
      obtain ⟨r1, r2⟩ := same_raise f p _ none [] P.L v _ h
      exact ⟨r1, r2.trans (k2.trans (wr_dom _ _ _ _))⟩
  · exact fun _ => ⟨rfl, rfl⟩

theorem track_dom (p : Phase) (s : Spec) (nx own : Option Stat) (w : W) : (w.track p s nx own).t.dom = w.t.dom := by
  unfold W.track; split
  · exact dom_map (fun _ => ⟨rfl, rfl, rfl⟩) w.t
  · rfl

theorem cells_dom (p : Phase) (v : Val) : ∀ (ss : List Src) (w : W), (w.cells p ss v).t.dom = w.t.dom
  | [], _ => rfl
  | s :: ss, w => (cells_dom p v ss _).trans (wr_dom p s v w.m)

theorem settle_dom (P : Prg) (w : W) : (w.settle P).t.dom = w.t.dom := by
  unfold W.settle; split
  · exact dom_map (fun _ => ⟨rfl, rfl, rfl⟩) w.t
  · rfl

theorem runTd_halted (f : Nd → List Ev → W → W) (p : Phase) {w : W} (P : Prg) (h : w.halt.isSome) : runTd f p w P = w := by
  unfold runTd; cases hw : w.halt <;> simp [hw] at h ⊢

theorem same_kids (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) : ∀ (is : List Nat) (w : W),
    let step := fun (g : Nd → List Ev → W → W) (w : W) i =>
      if w.halt.isNone && decide ((w.S.val (.get (P.kid i))).v = .num 1) then g w.t (switch p [(P.kid i, .undef)] (P.kid i) w.m).2 (w.at (switch p [(P.kid i, .undef)] (P.kid i) w.m).1) else w
    (is.foldl (step halts) w).halt = none → is.foldl (step f) w = is.foldl (step halts) w ∧ (is.foldl (step halts) w).t.dom = w.t.dom
  | [], _ => fun _ => ⟨rfl, rfl⟩
  | i :: is, w => by
    intro step h
    have stay : ∀ (is : List Nat) (w : W), w.halt.isSome → is.foldl (step halts) w = w := fun is => by
      induction is with
      | nil => exact fun _ _ => rfl
      | cons j js ih => intro w hw; rw [List.foldl_cons, show step halts w j = w by simp only [step]; cases hx : w.halt <;> simp [hx] at hw ⊢, ih w hw]
    rw [List.foldl_cons] at h ⊢
    rw [List.foldl_cons]
    by_cases hc : (w.halt.isNone && decide ((w.S.val (.get (P.kid i))).v = .num 1)) = true
    · have : step halts w i = halts w.t (switch p [(P.kid i, .undef)] (P.kid i) w.m).2 (w.at (switch p [(P.kid i, .undef)] (P.kid i) w.m).1) := by simp only [step, hc, ite_true]
      rw [this, stay is _ rfl] at h; cases h
    · have h1 : step halts w i = w := by simp only [step, hc]; rfl
      have h2 : step f w i = w := by simp only [step, hc]; rfl
      rw [h1] at h ⊢; rw [h2]
      exact same_kids f p P is w h

/-- Nothing is created after a `$effect.pre` whose content is there. -/
theorem same_create (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) (w : W) (h : (w.create halts p P).halt = none) : w.create f p P = w ∧ w.create halts p P = w := by
  unfold W.create at h ⊢
  split at h
  · rename_i hc; simp only [hc, ite_true]; exact ⟨trivial, trivial⟩
  · cases h

/-- **A run of an effect with statements that creates and destroys nothing leaves the document** (conformance.runtime.client). -/
theorem same_runPrg (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) (s : Spec) (w : W) (h : (runPrg halts p P s w).1.halt = none) :
    runPrg f p P s w = runPrg halts p P s w ∧ (runPrg halts p P s w).1.t.dom = w.t.dom := by
  have hb : ∀ nx, (before halts p P s nx w).halt = none → before f p P s nx w = before halts p P s nx w ∧ (before halts p P s nx w).t.dom = w.t.dom := fun nx hn => by
    unfold before at hn ⊢
    have hk := same_kids f p P (List.range P.nk) ((w.cells p ((List.range P.code.length).map P.site) .undef).track p s nx none)
    dsimp only at hk
    have hf : ((List.range P.nk).foldl (fun w i =>
        if w.halt.isNone && decide ((w.S.val (.get (P.kid i))).v = .num 1) then halts w.t (switch p [(P.kid i, .undef)] (P.kid i) w.m).2 (w.at (switch p [(P.kid i, .undef)] (P.kid i) w.m).1)
        else w) ((w.cells p ((List.range P.code.length).map P.site) .undef).track p s nx none)).halt = none := by
      cases hx : ((List.range P.nk).foldl (fun w i =>
        if w.halt.isNone && decide ((w.S.val (.get (P.kid i))).v = .num 1) then halts w.t (switch p [(P.kid i, .undef)] (P.kid i) w.m).2 (w.at (switch p [(P.kid i, .undef)] (P.kid i) w.m).1)
        else w) ((w.cells p ((List.range P.code.length).map P.site) .undef).track p s nx none)).halt with
      | none => rfl
      | some x => rw [runTd_halted _ _ _ (by rw [hx]; rfl), hx] at hn; cases hn
    obtain ⟨k1, k2⟩ := hk hf
    obtain ⟨r1, r2⟩ := same_runTd f p _ P hn
    rw [k1]
    exact ⟨r1, r2.trans (k2.trans ((track_dom _ _ _ _ _).trans (cells_dom _ _ _ _)))⟩
  unfold runPrg at h ⊢
  dsimp only at h ⊢
  generalize hnx : ((w.t.ends.find? fun x => decide (x.spec = s)).bind (·.x.nx)) = nx at h ⊢
  split at h
  · rename_i hc
    obtain ⟨b1, b2⟩ := hb nx h
    rw [b1]; simp only [hc, ite_true]; exact ⟨trivial, b2⟩
  · rename_i hc
    have hn : (before halts p P s nx w).halt = none := by
      cases hx : (before halts p P s nx w).halt with
      | none => rfl
      | some x => simp [hx] at hc
    obtain ⟨b1, b2⟩ := hb nx hn
    rw [b1]; simp only [hc]
    have commit_t : ∀ on (a : PS), (commitP p P s nx on a).t.dom = a.w.t.dom := fun on a => by
      unfold commitP; split
      · exact (track_dom _ _ _ _ _).trans (cells_dom _ _ _ _)
      · rfl
    have commit_h : ∀ on (a : PS), (commitP p P s nx on a).halt = a.w.halt := fun on a => by
      have hc : ∀ (ss : List Src) (v : Val) (w : W), (w.cells p ss v).halt = w.halt := fun ss v => by
        induction ss with
        | nil => exact fun _ => rfl
        | cons s ss ih => exact fun w => ih _
      unfold commitP; split
      · refine Eq.trans (b := (a.w.cells p (a.done.reverse.map P.site) (.num 1)).halt) ?_ (hc _ _ _)
        unfold W.track; split <;> rfl
      · rfl
    have fin : ∀ on err (x : W), (finish halts p P s on err x).halt = none → finish f p P s on err x = finish halts p P s on err x ∧ (finish halts p P s on err x).t.dom = x.t.dom ∧ x.halt = none := fun on err x hx => by
      unfold finish at hx ⊢
      split at hx
      · split at hx
        · rename_i h1; simp only [h1, ite_true]; exact ⟨trivial, trivial, hx⟩
        · rename_i h1; simp only [h1]
          obtain ⟨r1, r2⟩ := same_raise f p x.t none [s.t] P.L _ x hx
          exact ⟨r1, r2, by cases hh : x.halt <;> simp [hh] at h1 ⊢⟩
      · split at hx
        · rename_i h1; simp only [h1, ite_true]; exact ⟨trivial, trivial, hx⟩
        · rename_i h1
          have h0 : x.halt = none := by cases hh : x.halt <;> simp [hh] at h1 ⊢
          simp only [h1]
          split at hx
          · rename_i h2; simp only [h2, ite_true]; exact ⟨trivial, (settle_dom _ _).trans (wr_dom _ _ _ _), h0⟩
          · rename_i h2; simp only [h2]
            obtain ⟨r1, r2⟩ := same_runTd f p _ P hx
            exact ⟨r1, r2.trans (wr_dom _ _ _ _), h0⟩
    have hl : ∀ (c : Prop) [Decidable c] (x : W), (if c then x.create halts p P else x).halt = none →
        x.halt = none ∧ (if c then x.create f p P else x) = x ∧ (if c then x.create halts p P else x) = x := fun c _ x hx => by
      split at hx
      · rename_i hc
        obtain ⟨g1, g2⟩ := same_create f p P x hx
        exact ⟨g2 ▸ hx, by rw [ite_eq_left hc]; exact g1, by rw [ite_eq_left hc]; exact g2⟩
      · rename_i hc; exact ⟨hx, ite_eq_right hc, ite_eq_right hc⟩
    obtain ⟨h, l1, l2⟩ := hl _ _ h
    obtain ⟨f1, f2, f3⟩ := fin _ _ _ h
    rw [commit_h] at f3
    obtain ⟨e1, e2⟩ := same_execP f p false P P.code 0 0 { w := before halts p P s nx w } f3
    simp only [Bool.false_eq_true, ite_false]
    rw [l2]
    rw [e1, f1, l1]
    exact ⟨rfl, f2.trans ((commit_t _ _).trans (e2.trans b2))⟩

/-- The filter of `tell`: not the teardown of the effect itself. -/
def notOf (t : Tag) : Ev → Bool := fun e => match e with | .stop t' _ => t' != t | _ => true

theorem tell_eq (f : Nd → List Ev → W → W) (p : Phase) (s : Spec) (i : Nat) (rs : List (Nat × Bnd)) (evs : List Ev) (w : W) : tell f p s i rs evs w =
    let w := (rs.filter fun x => x.1 = i).foldl (fun w x => if w.halt.isSome then w else reset1 (fun o _ evs w => f o (evs.filter (notOf s.t)) w) p x.2 w) w
    match evs with
    | [] => if w.halt.isNone && s.td && (w.t.find s).isNone then w.add [.stop s.t s.l] else w
    | e :: es => if w.halt.isSome then w else tell f p s (i + 1) rs es (match markOf e with
      | none => w.add [e]
      | some x => match w.owned w.t s.t.1 x.2 with
        | some b => catches f p w.t [s.t] none b x.2 w
        | none => w) := by
  cases evs <;> rfl

theorem same_tell (f : Nd → List Ev → W → W) (p : Phase) (s : Spec) (rs : List (Nat × Bnd)) : ∀ (evs : List Ev) (i : Nat) (w : W),
    (tell halts p s i rs evs w).halt = none → tell f p s i rs evs w = tell halts p s i rs evs w ∧ (tell halts p s i rs evs w).t.dom = w.t.dom := by
  have keep : ∀ (evs : List Ev) (i : Nat) (w : W), w.halt.isSome → (tell halts p s i rs evs w).halt.isSome := by
    have hf : ∀ (g : Nd → List Ev → W → W) (l : List (Nat × Bnd)) (w : W), w.halt.isSome →
        l.foldl (fun w x => if w.halt.isSome then w else reset1 (fun o _ evs w => g o evs w) p x.2 w) w = w := fun g l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons x xs ih => intro w h; rw [List.foldl_cons, ite_eq_left h, ih w h]
    intro evs i w h
    have hg := hf (fun o evs w => halts o (evs.filter (notOf s.t)) w) (rs.filter fun x => x.1 = i) w h
    cases evs with
    | nil =>
      rw [tell_eq]; dsimp only; rw [hg]
      have : w.halt.isNone = false := by cases hx : w.halt <;> simp [hx] at h ⊢
      simp only [this, Bool.false_and, Bool.false_eq_true, ite_false]; exact h
    | cons e es => rw [tell_eq]; dsimp only; rw [hg, ite_eq_left h]; exact h
  have resets : ∀ (l : List (Nat × Bnd)) (w : W), let st := fun (g : Nd → List Ev → W → W) (w : W) (x : Nat × Bnd) => (if w.halt.isSome then w else
        reset1 (fun o _ evs w => g o (evs.filter (notOf s.t)) w) p x.2 w)
      (l.foldl (st halts) w).halt = none → l.foldl (st f) w = l.foldl (st halts) w ∧ (l.foldl (st halts) w).t.dom = w.t.dom := by
    intro l
    induction l with
    | nil => intro _ _ _; exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      intro w st h
      rw [List.foldl_cons] at h ⊢
      rw [List.foldl_cons]
      by_cases hw : w.halt.isSome
      · have e1 : st halts w x = w := ite_eq_left hw
        have e2 : st f w x = w := ite_eq_left hw
        rw [e1] at h ⊢; rw [e2]; exact ih w h
      · have e1 : st halts w x = _ := ite_eq_right hw
        have e2 : st f w x = _ := ite_eq_right hw
        have hn : (st halts w x).halt = none := by
          cases hx : (st halts w x).halt with
          | none => rfl
          | some y =>
            have : xs.foldl (st halts) (st halts w x) = st halts w x := by
              have : ∀ (l : List (Nat × Bnd)) (w : W), w.halt.isSome → l.foldl (st halts) w = w := fun l => by
                induction l with
                | nil => exact fun _ _ => rfl
                | cons x xs ih => intro w h; rw [List.foldl_cons, show st halts w x = w from ite_eq_left h, ih w h]
              exact this _ _ (by rw [hx]; rfl)
            rw [this, hx] at h; cases h
        obtain ⟨i1, i2⟩ := ih _ h
        rw [e1] at hn
        obtain ⟨r1, r2⟩ := same_reset f p x.2 w (fun evs => evs.filter (notOf s.t)) hn
        have : st f w x = st halts w x := by rw [e1, e2]; exact r1
        rw [this]
        exact ⟨i1, i2.trans (by rw [e1]; exact r2)⟩
  intro evs
  induction evs with
  | nil =>
    intro i w h
    rw [tell_eq] at h ⊢
    rw [tell_eq]
    dsimp only at h ⊢
    have hn : ((rs.filter fun x => x.1 = i).foldl (fun w x => if w.halt.isSome then w else reset1 (fun o _ evs w => halts o (evs.filter (notOf s.t)) w) p x.2 w) w).halt = none := by
      split at h <;> exact h
    obtain ⟨r1, r2⟩ := resets _ w hn
    dsimp only at r1 r2
    rw [r1]
    refine ⟨rfl, ?_⟩
    split
    · exact r2
    · exact r2
  | cons e es ih =>
    intro i w h
    rw [tell_eq] at h ⊢
    rw [tell_eq]
    dsimp only at h ⊢
    split at h
    · rename_i hc; rw [h] at hc; cases hc
    · rename_i hc
      have hn := Option.not_isSome_iff_eq_none.mp hc
      obtain ⟨r1, r2⟩ := resets _ w hn
      dsimp only at r1 r2
      rw [r1]
      simp only [hc]
      cases hm : markOf e with
      | none =>
        simp only [hm] at h
        obtain ⟨i1, i2⟩ := ih _ _ h
        exact ⟨i1, i2.trans r2⟩
      | some x =>
        simp only [hm] at h
        dsimp only
        split at h
        · rename_i b hb
          rw [hb]
          have hc' : ∀ z : W, (tell halts p s (i + 1) rs es z).halt = none → z.halt = none := fun z hz => by
            cases hx : z.halt with
            | none => rfl
            | some y => have := keep es (i + 1) z (by rw [hx]; rfl); rw [hz] at this; cases this
          obtain ⟨c1, c2⟩ := same_catches f p _ [s.t] none b x.2 _ (hc' _ h)
          obtain ⟨i1, i2⟩ := ih _ _ h
          dsimp only
          rw [c1]
          exact ⟨i1, i2.trans (c2.trans r2)⟩
        · rename_i hb
          rw [hb]
          obtain ⟨i1, i2⟩ := ih _ _ h
          exact ⟨i1, i2.trans r2⟩

theorem turn_dom {t : Tm} {w : W} (h : WOk true t w) (s : Spec) (hc : turnCalm w s = true) : (turnE w s).t.dom = w.t.dom := by
  unfold turnCalm at hc
  unfold turnE
  split
  · rfl
  rename_i h0
  simp only [h0, Bool.false_or] at hc
  split
  · rfl
  rename_i x hf
  rw [hf] at hc
  dsimp only at hc ⊢
  split
  · rfl
  rename_i h1
  simp only [h1, Bool.false_or] at hc
  split
  · exact (turn_ok h s).2.1
  rename_i h2
  simp only [h2, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  rw [hc.1]
  have hc := hc.2
  dsimp only
  split at hc
  · rename_i P hP
    rw [hP]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨r1, r2⟩ := same_runPrg (after false .user) .user P s _ hc.1
    rw [show ∀ (w' : W) (e : List Ev), (w'.add e).t = w'.t from fun _ _ => rfl] at r2
    dsimp only
    rw [r1]
    refine (dom_map (fun _ => ⟨rfl, rfl, rfl⟩) _).trans ?_
    rw [ite_eq_right (by rw [hc.1]; exact Bool.false_ne_true)]
    rw [eager_dom _ _ _ hc.2]; exact r2
  · rename_i hP
    rw [hP]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    dsimp only
    rw [hc.1.1]
    dsimp only
    obtain ⟨r1, r2⟩ := same_tell (after false .user) .user s _ _ 0 _ hc.1.2
    rw [r1]
    refine (dom_map (fun _ => ⟨rfl, rfl, rfl⟩) _).trans ((eager_dom _ _ _ hc.2).trans (r2.trans ?_))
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
    exception, the document of the commit, `w1`, is the finished one for the values that the traversal left; if the function of an effect has written a variable during the traversal (`wrote`),
    the effects that had been visited before follow in the next batch (reactivity.effect.invalidated-during-traversal). Then the teardown functions of the commit run (`after`). Every user effect
    whose turn comes before one that throws, calls a reset function or creates nested effects, and also that one, runs when the document is still the one after them (`turnE` records this
    document with the run). It is that of the commit if the teardowns of the commit are no functions with statements. -/
theorem batch_sees {t : Tm} {k : Nat} {w : W} (h : WOk true t w) (hr : (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.halt = none) :
    let o := roundsE k { w with t := w.t.map openM, seen := some w.prev }
    let w1 : W := { o.1 with cq := [] }.at ⟨o.1.S, (comN o.1.t).2⟩
    let w2 := after false .out o.1.t (comEvs o.1.cq o.1.t) w1
    batchE k w = o.2.foldl turnE { w2 with prev := w2.S } ∧
      (o.1.wrote = false → ∃ S1 : Sto, ((seeA S1).tm t [] []).cur ∧ w1.t.dom = ((seeA S1).tm t [] []).dom) ∧
      (loud (comEvs o.1.cq o.1.t) = false → w2.t.dom = w1.t.dom) ∧
      ∀ a s b, o.2 = a ++ s :: b → allCalm a { w2 with prev := w2.S } = true → (a.foldl turnE { w2 with prev := w2.S }).t.dom = w2.t.dom := by
  obtain ⟨g1, g2⟩ := roundsE_ok k (open_inv h)
  refine ⟨?_, fun hw => ?_, fun hl => ?_, fun a s b _ hc => ?_⟩
  · simp only [batchE, hr, Option.isSome_none, Bool.false_eq_true, ite_false]
  · obtain ⟨s1, _, _, s3⟩ := see_ok g1.wf t [] [] _ (env_nil _) g1.good (g2 hr hw)
    exact ⟨_, s3, s1⟩
  · simp only [after]
    rw [show ∀ x, absorb false .out deepest (roundsE k { w with t := w.t.map openM, seen := some w.prev }).1.t none _ x = x.add _ from absorb_quiet .out 63 _ _ hl]
    rfl
  · exact turns_dom (t := t) a (done_ok g1 _) hc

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
