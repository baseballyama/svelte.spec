/-
  Annex D.7 (SvelteSSR), work package 00-front-32: what the first run of a `$effect.pre`, an exception during a creation, `autofocus` and `<title>` do on the machine of
  packages 00-front-26 and 00-front-27 (conformance.runtime.client).

  The machine itself, its invariant and the theorems about its operations are in the modules of packages 00-front-22 to 00-front-29, which this package has extended.
-/
import SvelteSSR.Pkg00Front27Hand

namespace SvelteSSR.Pkg00Front32

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23
open SvelteSSR.Pkg00Front26 (W WOk Scope outward prgRest sem_one Cx Rho lowL er isOff lateTag)
open SvelteSSR.Pkg00Front27 (Yz toEL)

set_option autoImplicit false

/-! ## What comes after a `$effect.pre` -/

/-- The condition of the block around what comes after a `$effect.pre`, whose variable is `c`. -/
theorem rest_cond {S : Sto} {env : Env} {c : Nat} :
    ((pv S ((Exp.var c).close env)).v = .undef → (pv S ((Exp.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom restP)))).close env)).v.truthy = false) ∧
    ∀ n, n ≠ 0 → (pv S ((Exp.var c).close env)).v = .num n → (pv S ((Exp.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom restP)))).close env)).v.truthy = true := by
  constructor
  · intro h
    show (Val.bool ((pv S ((Exp.var c).close env)).same (if (pv S ((Exp.var c).close env)).v.truthy then pv S ((Exp.var c).close env) else ⟨.prom restP, none⟩))).truthy = _
    simp [Val.truthy, V.same, h, Val.isArr]
  · intro n hn h
    show (Val.bool ((pv S ((Exp.var c).close env)).same (if (pv S ((Exp.var c).close env)).v.truthy then pv S ((Exp.var c).close env) else ⟨.prom restP, none⟩))).truthy = _
    simp [Val.truthy, V.same, h, Val.isArr, hn]

/-- `rest_waits` for the block of the machine. -/
theorem rest_block {S : Sto} {L : Path} {i c : Nat} {env : Env} {rest : List Tm} {s : Src} (hw : Wf S) (hc : (Exp.var c).close env = .get s)
    (h : (S.val (.get s)).v = .undef) :
    let r := Pkg00Front22.instL [.ifb (.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom restP)))) rest []] L i env S
    r.evs = [] ∧ r.ws = [] ∧ r.n.flatMap Nd.dom = [] := by
  have h0 := run_ok (e := (Exp.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom restP)))).close env) hw
  have h1 := (rest_cond (S := (Pkg00Front22.run ((Exp.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom restP)))).close env) S).1) (env := env) (c := c)).1 (by
    rw [hc]; show (Sto.val _ (.get s)).v = _
    rw [src_kept h0.step rfl fun h => by cases h]; exact h)
  have h2 : (Pkg00Front22.newRec "" ((Exp.eq (.var c) (.cond (.var c) (.var c) (.lit (.prom restP)))).close env) S).2.v.v.truthy = false := by
    rw [← h1]; exact congrArg (fun x : V => x.v.truthy) h0.val.symm
  simp only [Pkg00Front22.instL, Pkg00Front22.inst, h2, Bool.false_eq_true, ite_false, List.append_nil]
  exact ⟨trivial, trivial, rfl⟩

/-- **A component creates nothing of what comes after a `$effect.pre` before the function has run** (effect.pre.init, effect.pre.immediate, sec-instantiatecomponent): for the program that the
    translation makes of any `rest` (`prgRest`, `lowerL`), the creation has no side effect - no log, no effect, no teardown -, writes nothing and gives no node, if the variable `c` is
    `undefined`. It is that of `Prg.stage`; that only `W.create` sets it, after the first run, is in the definitions. -/
theorem rest_waits {fuel m : Nat} {sn : List (List Exp → Tm)} {S : Sto} {L : Path} {i c : Nat} {env : Env} {rest : List Sx} {s : Src} (hw : Wf S)
    (hc : (Exp.var c).close env = .get s) (h : (S.val (.get s)).v = .undef) :
    let r := Pkg00Front22.instL (Pkg00Front19.lowerL fuel m sn (prgRest c rest)) L i env S
    r.evs = [] ∧ r.ws = [] ∧ r.n.flatMap Nd.dom = [] := by
  unfold prgRest
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact rest_block hw hc h

/-- **What comes after a `$effect.pre` is created once** (effect.pre.init): a later run of the function, for which the cell is set, changes nothing of it. -/
theorem create_once (f : Nd → List Ev → W → W) (p : Phase) (P : Pkg00Front26.Prg) (w : W) (h : (w.S.val (.get P.stage)).v = .num 1) : w.create f p P = w := by
  unfold W.create; rw [ite_eq_left h]

/-- **What a component shows of the part behind a `$effect.pre`** (effect.pre.init): nothing before the first run, and then all of it. -/
theorem rest_shown {fuel : Nat} {S : Sto} {c : Nat} {rest : List Sx} {L : Path} {env : Env} {sn : List (List CE → Path → See)} (hr : rest ≠ []) :
    ((pv S ((Exp.var c).close env)).v = .undef → (semL fuel (seeA S) (prgRest c rest) L 0 env sn).dom = []) ∧
    ∀ n, n ≠ 0 → (pv S ((Exp.var c).close env)).v = .num n →
      (semL fuel (seeA S) (prgRest c rest) L 0 env sn).dom = (semL fuel (seeA S) rest (L ++ [0] ++ [0]) 0 env sn).dom := by
  have he : rest.isEmpty = false := by cases rest <;> simp at hr ⊢
  constructor
  · intro h
    have h1 := rest_cond.1 h
    simp only [prgRest, he, Bool.false_eq_true, ite_false, sem_one]
    simp only [Sx.sem, seeA, h1, Bool.false_eq_true, ite_false]; rfl
  · intro n hn h
    have h1 := rest_cond.2 n hn h
    simp only [prgRest, he, Bool.false_eq_true, ite_false, sem_one]
    simp only [Sx.sem, seeA, h1, ite_true]

/-! ## The teardown functions because of an exception -/

theorem flat_congr {α β : Type} {f g : α → List β} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self, flat_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem levels_perm {α β : Type} (g : α → List β) (lv : α → Nat) (xs : List α) : ∀ n : Nat, (∀ x ∈ xs, lv x < n) →
    ((List.range n).reverse.flatMap fun d => (xs.filter fun x => lv x = d).flatMap g).Perm (xs.flatMap g)
  | 0, h => by
    cases xs with
    | nil => exact .nil
    | cons x xs => exact absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, h => by
    have h1 : ((List.range n).reverse.flatMap fun d => (xs.filter fun x => lv x = d).flatMap g) =
        (List.range n).reverse.flatMap fun d => ((xs.filter fun x => !decide (lv x = n)).filter fun x => lv x = d).flatMap g := by
      refine flat_congr fun d hd => ?_
      have hd : d < n := by simpa using hd
      rw [List.filter_filter]
      refine congrArg (List.flatMap g) (List.filter_congr fun x _ => ?_)
      by_cases hx : lv x = d
      · simp only [hx, decide_true, Bool.true_and]; simp; omega
      · simp [hx]
    have h2 := levels_perm g lv (xs.filter fun x => !decide (lv x = n)) n fun x hx => by
      have ⟨h3, h4⟩ := List.mem_filter.mp hx
      have := h x h3
      simp at h4; omega
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.flatMap_cons, h1]
    refine (List.Perm.append_left _ h2).trans ?_
    rw [← List.flatMap_append]
    exact (List.filter_append_perm _ xs).flatMap_right g

/-- The number of the scopes around the effect `x` that are being created and that the exception of the place `P` leaves. -/
def level (fs : List Scope) (P : Path) (x : ENd) : Nat := (fs.filter fun s => s.has P && s.has x.spec.t.1).length

/-- **Each teardown function runs once** (effect.destroy, sec-destroyeffect, sec-createeffect): when an exception destroys the effects `xs`, the order of `outward` leaves none out and runs none twice. -/
theorem outward_once (fs : List Scope) (P : Option Path) (xs : List ENd) : (outward fs P xs).Perm (xs.flatMap ENd.stop) := by
  cases P with
  | none => exact .refl _
  | some P => exact levels_perm ENd.stop (level fs P) xs (fs.length + 1) fun x _ => Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem levels_split {α β : Type} (g : α → List β) (lv : α → Nat) (d : Nat) (xs : List α) : ∀ n : Nat,
    let F := fun (n : Nat) (xs : List α) => (List.range n).reverse.flatMap fun d => (xs.filter fun x => lv x = d).flatMap g
    F n xs = F n (xs.filter fun x => d ≤ lv x) ++ F n (xs.filter fun x => lv x < d)
  | 0 => rfl
  | n + 1 => by
    have ih := levels_split g lv d xs n
    simp only at ih ⊢
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.flatMap_cons, List.filter_filter] at ih ⊢
    by_cases hn : d ≤ n
    · have h1 : (xs.filter fun x => decide (lv x = n) && decide (d ≤ lv x)) = xs.filter fun x => lv x = n :=
        List.filter_congr fun x _ => by by_cases h : lv x = n <;> simp [h, hn]
      have h2 : (xs.filter fun x => decide (lv x = n) && decide (lv x < d)) = [] :=
        List.filter_eq_nil_iff.mpr fun x _ => by simp; omega
      rw [h1, h2, ih]; simp
    · have h1 : (xs.filter fun x => decide (lv x = n) && decide (d ≤ lv x)) = [] :=
        List.filter_eq_nil_iff.mpr fun x _ => by simp; omega
      have h2 : (xs.filter fun x => decide (lv x = n) && decide (lv x < d)) = xs.filter fun x => lv x = n :=
        List.filter_congr fun x _ => by by_cases h : lv x = n <;> simp [h]; omega
      have h3 : ((List.range n).reverse.flatMap fun e => (xs.filter fun x => decide (lv x = e) && decide (d ≤ lv x)).flatMap g) = [] :=
        List.flatMap_eq_nil_iff.mpr fun e he => by
          have he : e < n := by simpa using he
          rw [List.filter_eq_nil_iff.mpr fun x _ => by simp; omega]; rfl
      rw [h3] at ih ⊢
      rw [h1, h2, ih]; simp

/-- **An exception destroys what is being created from the inside out** (sec-createeffect: an effect whose function throws is destroyed at once, and then the one around it): the teardown
    functions of the effects within at least `d` of the scopes that the exception leaves run before those of the effects within fewer. -/
theorem outward_inside (fs : List Scope) (P : Path) (xs : List ENd) (d : Nat) : outward fs (some P) xs =
    outward fs (some P) (xs.filter fun x => d ≤ level fs P x) ++ outward fs (some P) (xs.filter fun x => level fs P x < d) :=
  levels_split ENd.stop (level fs P) d xs (fs.length + 1)

/-! ## `autofocus` -/

/-- An element of the document has the focus. -/
def Held (w : W) : Prop := ∃ k, w.focus = some k ∧ ∃ r ∈ w.rows, ∃ x, r.head? = some x ∧ x.key = k

/-- The element is in the document and can have the focus. -/
def Able (w : W) (k : Pkg00Front25.Key) : Prop := ∃ r ∈ w.rows, (∃ x, r.head? = some x ∧ x.key = k) ∧ isOff r = false

/-- **The task of an element with `autofocus`** (attr.runtime.autofocus): the element gets the focus exactly if no element of the document has it, and the element is in the document and
    can have it. Otherwise the focus stays where it is. -/
theorem give_focus (w : W) (k j : Pkg00Front25.Key) : (w.give k).focus = some j ↔ (¬ Held w ∧ Able w k) ∧ j = k ∨ ¬ (¬ Held w ∧ Able w k) ∧ w.focus = some j := by
  have h1 : (w.focus.any fun k => w.rows.any fun r => r.head?.any fun x => decide (x.key = k)) = true ↔ Held w := by
    simp only [Held, Option.any_eq_true, List.any_eq_true, decide_eq_true_eq]
  have h2 : (w.rows.any fun r => (r.head?.any fun x => decide (x.key = k)) && !isOff r) = true ↔ Able w k := by
    simp only [Able, Option.any_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  unfold W.give
  simp only [Bool.or_eq_true, Bool.not_eq_true']
  by_cases ha : Held w
  · rw [ite_eq_left (.inl (h1.mpr ha))]; simp [ha]
  · by_cases hb : Able w k
    · rw [ite_eq_right]
      · simp only [ha, hb, not_false_eq_true, and_self, true_and, not_true_eq_false, false_and, or_false, Option.some.injEq]; exact eq_comm
      · rintro (h | h)
        · exact ha (h1.mp h)
        · rw [h2.mpr hb] at h; cases h
    · rw [ite_eq_left]
      · simp [hb]
      exact .inr (Bool.eq_false_iff.mpr fun h => hb (h2.mp h))

/-- **The first of several elements with `autofocus` gets the focus** (attr.runtime.autofocus): the tasks run in the order of the creation, and a later one changes nothing. -/
theorem give_first {w : W} {k : Pkg00Front25.Key} (hh : ¬ Held w) (hk : Able w k) (ks : List Pkg00Front25.Key) : (ks.foldl W.give (w.give k)).focus = some k := by
  have h0 : (w.give k).focus = some k := (give_focus w k k).mpr (.inl ⟨⟨hh, hk⟩, rfl⟩)
  have h1 : (w.give k).rows = w.rows := by unfold W.give; dsimp only; split <;> rfl
  obtain ⟨r, hr, hx, _⟩ := hk
  have hs : ∀ v : W, v.focus = some k → v.rows = w.rows → (ks.foldl W.give v).focus = some k := by
    induction ks with
    | nil => exact fun _ h _ => h
    | cons j js ih =>
      intro v h2 h3
      exact ih _ ((give_focus v j k).mpr (.inr ⟨fun h => h.1 ⟨k, h2, r, h3 ▸ hr, hx⟩, h2⟩)) (Eq.trans (by unfold W.give; dsimp only; split <;> rfl) h3)
  exact hs _ h0 h1

/-- **The attribute asks for the focus when the element is created, and gives it only later** (attr.runtime.autofocus): the focus does not change, and a task waits if the value is truthy. -/
theorem asks_waits (w : W) (t : Tag) (v : Val) : (w.asks t v).focus = w.focus ∧ ((w.asks t v).tasks = w.tasks ∨ v.truthy = true ∧ ∃ k, (w.asks t v).tasks = w.tasks ++ [.focus k]) := by
  unfold W.asks
  cases hv : v.truthy with
  | false => exact ⟨rfl, .inl rfl⟩
  | true =>
    simp only [ite_true]
    split
    · rename_i k _; exact ⟨rfl, .inr ⟨trivial, k, rfl⟩⟩
    · exact ⟨rfl, .inl rfl⟩

/-! ## `<title>` -/

/-- **An exception of the expression of a `<title>` is not one of the creation of the component** (svelte-head.title.client): on the client the expression is evaluated by an effect, and
    the program that creates the component has no guard for it. On the server the guard is around the text. -/
theorem title_later (c : Cx) (r : Rho) (m n : Nat) (e : Exp) : (lowL c r m (toEL n [.title e])).2 = [] ∧
    (c.srv = true → ∀ x, er r e = some x → ∃ rest tag, (lowL c r m (toEL n [.title e])).1 =
      .el tag [] [] [] [.comp [] [.eff .pre Pkg00Front26.guardB [.log Pkg00Front26.guardL x] false] [.text (Pkg00Front26.vl r e)]] :: rest) := by
  constructor
  · cases h : c.srv <;> simp [toEL, Yz.toE, Pkg00Front26.lowL, Pkg00Front26.low, h, Pkg00Front25.titleTag, lateTag, Pkg00Front26.atErs]
  · intro h x hx
    simp [toEL, Yz.toE, Pkg00Front26.lowL, Pkg00Front26.low, h, hx, Pkg00Front26.atErs, Pkg00Front26.withB, Pkg00Front26.lowHnds, Pkg00Front26.lowHooks]

end SvelteSSR.Pkg00Front32
