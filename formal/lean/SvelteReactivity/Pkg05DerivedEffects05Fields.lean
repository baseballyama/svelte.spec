/-
  Annex D.1, package 05-derived-effects-05: the theorems of `derived.lazy.expression`, `derived.class-field` and
  `derived.class-field.override`.

  Clause references: sec-initializederiveddeclarator, sec-derived-runtime-client, sec-derived-fields,
  sec-derived-override, sec-assignderived, sec-evaluatederived.
-/
import SvelteReactivity.Pkg05DerivedEffects05Destructure

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteReactivity.Pkg05DerivedEffects05

open SvelteReactivity.Pkg05DerivedEffects02 (Mode)
open SvelteReactivity

/-! ### derived.lazy.expression -/

/-- **The declaration evaluates no part of the derived expression** (derived.lazy.expression). For any expression `e`
  (also a call whose callee is not initialized yet, or is not a function), any pattern `p` and any scope, the
  declaration `let p = $derived(e)` with new numbers completes normally. It reads no variable, state or derived,
  calls nothing, and changes only the bindings of `p`; the function of the derived of the expression is the
  evaluation of the whole of `e` in the scope of the declaration. -/
theorem declaration_is_lazy (F : Nat → FnDef) (n : Nat) (ρ : Scope) (isLet : Bool) (p : Pat) (e : Expr) (w : Nat) {st : St}
    (hi : Inv st) (hnew : ∀ k, w ≤ k → st.made k = false ∧ st.d.runs k = 0) :
    let o := exec upd .none ((Stmt.letDerived isLet p e w).code F n ρ) st []
    o.res = .ok .undef ∧ o.st.d = st.d ∧ o.st.rd = st.rd ∧ (∃ q, o.st.host = { st.host with dlive := q }) ∧
      o.st.d.runs w = 0 ∧ o.st.fn w = evalE F n e ρ .undef ∧ Installed isLet o.st (dTgt p (derivedFn F n ρ e) w) := by
  obtain ⟨h1, _, h3, _, h5⟩ := declare_pattern hi isLet p (derivedFn F n ρ e) w hnew
  obtain ⟨_, l2, _, _, l5⟩ := declare_lazy isLet upd (dTgt p (derivedFn F n ρ e) w) st []
  obtain ⟨nm, hm⟩ := dTgt_head p (derivedFn F n ρ e) w
  refine ⟨h1, h5, l2, l5, ?_, (h3 _ hm).2.1, h3⟩
  show (exec upd .none (declare isLet (dTgt p (derivedFn F n ρ e) w)) st []).st.d.runs w = 0
  rw [h5]; exact (hnew w (Nat.le_refl _)).2

/-- **The derived expression is evaluated by the read, in the scope of the declaration** (derived.lazy.expression):
  the first read of the derived returns, or throws, what the evaluation of the whole expression `e` in the scope
  `ρ` gives in the state of the read: with the values that the variables of `ρ` have then. -/
theorem expression_at_first_read (F : Nat → FnDef) (n : Nat) (ρ : Scope) (e : Expr) (t : Val) {st : St} (hi : Inv st) (w : Nat)
    (hfn : st.fn w = evalE F n e ρ t) (hr : st.d.runs w = 0) :
    let o := exec (upBelow w) (.derived w) (evalE F n e ρ t) { st with rd := fset st.rd w (st.rd w + 1) } []
    (readSt w st).d.cur (.der w) = o.res ∧ (readSt w st).host = o.st.host := by
  obtain ⟨h1, h2, _⟩ := first_read hi w hr
  rw [hfn] at h1 h2; exact ⟨h1, h2⟩

/-- **Every later evaluation is of the same kind** (derived.lazy.expression): a read that evaluates the derived again
  evaluates the whole expression in the scope of the declaration, in a state `s` that differs from the state of
  the read only by the evaluation of dependencies (`Eval`), and returns or throws its completion. -/
theorem expression_at_read (F : Nat → FnDef) (n : Nat) (ρ : Scope) (e : Expr) (t : Val) {st : St} (hi : Inv st) (w : Nat)
    (hfn : st.fn w = evalE F n e ρ t) (hr : (readSt w st).d.runs w ≠ st.d.runs w) :
    ∃ s, Eval w st s ∧ (readSt w st).d.cur (.der w) = (exec (upBelow w) (.derived w) (evalE F n e ρ t) s []).res ∧
      (readSt w st).host = (exec (upBelow w) (.derived w) (evalE F n e ρ t) s []).st.host ∧
      (readSt w st).d.runs w = st.d.runs w + 1 := by
  obtain ⟨_, _, _, ho⟩ := read_ok w hi
  cases ho with
  | kept h _ _ => exact absurd h.runs hr
  | evaluated s h1 _ _ _ h4 _ =>
    have h4 : Stored w _ (readSt w st) (exec (upBelow w) (.derived w) (st.fn w) s []) := h4
    rw [hfn] at h4
    exact ⟨s, (count_eval w st w).trans h1, by simp only [XM.DS.cur]; rw [h4.dval]; rfl, h4.host, h4.runs⟩

/-- **The callee of a call is evaluated with the call** (derived.lazy.expression): the evaluation of `f()` calls the
  function that the variable `f` holds in the state of the evaluation, and throws a ReferenceError if `f` is not
  initialized in that state. -/
theorem callee_evaluated (F : Nat → FnDef) (n : Nat) (ρ : Scope) (t : Val) {f : String} {c : Nat} (hf : ρ.lookup f = some (.cell c))
    (up : Nat → St → St) (m : Mode) (st : St) (acc : List (Dep Cmp)) :
    exec up m (evalE F (n + 2) (.call (.var f) []) ρ t) st acc =
      match st.host.cells c with
      | some g => exec up m (callE F (n + 1) g) st acc
      | none => ⟨st, .error (.err "ReferenceError"), acc⟩ := by
  have hv : evalE F (n + 1) (.var f) ρ t = readRef (.cell c) := by simp [evalE, hf]
  have : evalE F (n + 2) (.call (.var f) []) ρ t = (readRef (.cell c)).then (fun g => callE F (n + 1) g) := by
    rw [evalE]; simp only [hv, evalList]; rfl
  rw [this]
  cases hc : st.host.cells c with
  | none => rw [exec_then_error (x := .err "ReferenceError") (by simp [readRef, exec, hc, Code.fail])]; simp [readRef, exec, hc, Code.fail]
  | some g => rw [exec_then_ok (v := g) (by simp [readRef, exec, hc])]; simp [readRef, exec, hc]

/-- **`let d = $derived(f())` calls the function that `f` refers to when `d` is evaluated** (derived.lazy.expression).
  Declare it in a state `a`, in which `f` may hold another function or be uninitialized (`declaration_is_lazy`
  says that this completes). Let the program do anything, and let `f` hold `g` in the state `b`. Then the first
  read of `d` in `b` completes as the call of `g`. -/
theorem callee_at_read (F : Nat → FnDef) (n : Nat) (ρ : Scope) (isLet : Bool) (x f : String) (c w : Nat) (hf : ρ.lookup f = some (.cell c))
    {a b : St} (hi : Inv a) (hnew : ∀ k, w ≤ k → a.made k = false ∧ a.d.runs k = 0)
    (hg : Grows (exec upd .none ((Stmt.letDerived isLet (.id x) (.call (.var f) []) w).code F (n + 2) ρ) a []).st b) (hb : Inv b)
    (hr : b.d.runs w = 0) {g : Val} (hc : b.host.cells c = some g) :
    (readSt w b).d.cur (.der w) =
      (exec (upBelow w) (.derived w) (callE F (n + 1) g) { b with rd := fset b.rd w (b.rd w + 1) } []).res := by
  obtain ⟨_, _, _, _, _, h6, h7⟩ := declaration_is_lazy F (n + 2) ρ isLet (.id x) (.call (.var f) []) w hi hnew
  have hm := (h7 ⟨w, derivedFn F (n + 2) ρ (.call (.var f) []), some x⟩ (by simp [dTgt])).1
  have hfn := (hg.fn w (.inl hm)).2.1.trans h6
  rw [(expression_at_first_read F (n + 2) ρ _ _ hb w hfn hr).1, callee_evaluated F n ρ _ hf]
  simp only [hc]

/-- **As if it were the body of an arrow function created at the declaration** (derived.lazy.expression): the function of
  `$derived(e)` does what the call of the arrow function `() => e` (with the code number `i`), created in the
  scope of the declaration, does. -/
theorem derived_is_arrow (F : Nat → FnDef) (n : Nat) (ρ : Scope) (e : Expr) (t : Val) (id i : Nat) (hF : F i = ⟨[], e⟩)
    (up : Nat → St → St) (m : Mode) (st : St) (acc : List (Dep Cmp)) :
    exec up m (callE F n (.clo id i ρ t)) st acc = exec up m (evalE F n e ρ t) st acc := by
  simp [callE, callV, exec, hF, bindParams]

/-! ### derived.class-field -/

/-- The derived of a field: the member number `j` of the class declares a derived field with the key `key`. -/
def Member.isDerived (m : Member) : Prop := m.kind = .derived ∨ m.kind = .derivedBy

/-- What `new` leaves for the derived field `m` with the number `k`: a derived of its own that can be assigned, whose
  function evaluates the expression of the field with `this` bound to the instance `t`. For `$derived.by`, it calls
  the function `f` that the argument evaluated to, once, during `new`, with the same `this`. -/
def FieldOK (F : Nat → FnDef) (n : Nat) (env : Scope) (t : Val) (m : Member) (k : Nat) (st : St) : Prop :=
  st.made k = true ∧ st.lets k = true ∧
    (m.kind = .derived → st.fn k = evalE F n m.e env t) ∧ (m.kind = .derivedBy → ∃ f s acc,
      (exec upd .none (evalE F n m.e env t) s acc).res = .ok f ∧ Grows s st ∧ st.fn k = callE F n f)

theorem FieldOK.mono {F : Nat → FnDef} {n : Nat} {env : Scope} {t : Val} {m : Member} {k : Nat} {a b : St}
    (h : FieldOK F n env t m k a) (hg : Grows a b) : FieldOK F n env t m k b := by
  obtain ⟨x, y, z⟩ := hg.fn k (.inl h.1)
  exact ⟨x.trans h.1, z.trans h.2.1, fun hk => y.trans (h.2.2.1 hk), fun hk => by obtain ⟨f, s, l, h1, h2, h3⟩ := h.2.2.2 hk; exact ⟨f, s, l, h1, h2.trans hg, y.trans h3⟩⟩

theorem prog_grows {c : Code} {st : St} {acc : List (Dep Cmp)} (hp : Pre st acc) :
    Grows st (exec upd .none c st acc).st ∧ Pre (exec upd .none c st acc).st (exec upd .none c st acc).acc := by
  have := exec_ok (m := .none) (fun j _ => upd_ok j) c st acc hp
  exact ⟨this.grows, this.pre⟩

/-- A step of the initialization that evaluates an expression first. -/
theorem then_ok {c : Code} {f : Val → Code} {st : St} {acc : List (Dep Cmp)} {v : Val} (hp : Pre st acc)
    (h : (exec upd .none (c.then f) st acc).res = .ok v) :
    ∃ x st' acc', Pre st' acc' ∧ Grows st st' ∧ (exec upd .none c st acc).res = .ok x ∧ exec upd .none (c.then f) st acc = exec upd .none (f x) st' acc' := by
  cases hr : (exec upd .none c st acc).res with
  | error e => rw [exec_then_error hr] at h; cases h
  | ok x => exact ⟨x, _, _, (prog_grows hp).2, (prog_grows hp).1, rfl, exec_then_ok hr⟩

theorem mkDer_ok {k : Nat} {code : Code} {f : Cmp → Code} (hf : ∀ x, f (.error x) = .throw x) {st : St} {acc : List (Dep Cmp)}
    {v : Val} (hp : Pre st acc) (h : (exec upd .none (.mkDer k true code f) st acc).res = .ok v) :
    Pre (newDer k true code st) acc ∧ Grows st (newDer k true code st) ∧
      exec upd .none (.mkDer k true code f) st acc = exec upd .none (f (.ok .undef)) (newDer k true code st) acc := by
  rw [exec] at h ⊢
  split at h
  · rw [hf] at h; cases h
  · rename_i hg
    rw [ite_eq_right hg]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hg
    obtain ⟨a, b⟩ := newDer_grows k true code st hp.inv hg.1.2 (by omega)
    exact ⟨⟨b, hp.recs.mono a⟩, a, rfl⟩

/-- The initialization of the members from number `j` on. -/
theorem init_fields (F : Nat → FnDef) (n b c : Nat) (ρ ρc : Scope) (t : Val) : ∀ (ms : List Member) (j : Nat) (st : St)
    (acc : List (Dep Cmp)) (v : Val), Pre st acc → (exec upd .none (initMembers F n b c ρ ρc t j ms) st acc).res = .ok v →
    v = t ∧ ∀ (i : Nat) (m : Member), ms[i]? = some m → m.isDerived →
      FieldOK F n (if m.ctor then ρc else ρ) t m (b + (j + i)) (exec upd .none (initMembers F n b c ρ ρc t j ms) st acc).st
  | [], _, _, _, v, _, h => ⟨by simp only [initMembers, exec, Except.ok.injEq] at h; exact h.symm, fun i m hm => by simp at hm⟩
  | m :: ms, j, st, acc, v, hp, h => by
    -- a member after which the others are initialized from a later state
    have go : ∀ (st' : St) (acc' : List (Dep Cmp)), Pre st' acc' →
        exec upd .none (initMembers F n b c ρ ρc t j (m :: ms)) st acc = exec upd .none (initMembers F n b c ρ ρc t (j + 1) ms) st' acc' →
        (m.isDerived → FieldOK F n (if m.ctor then ρc else ρ) t m (b + j) st') →
        v = t ∧ ∀ (i : Nat) (m' : Member), (m :: ms)[i]? = some m' → m'.isDerived →
          FieldOK F n (if m'.ctor then ρc else ρ) t m' (b + (j + i)) (exec upd .none (initMembers F n b c ρ ρc t j (m :: ms)) st acc).st := by
      intro st' acc' hp' he hf
      rw [he] at h
      obtain ⟨h1, h2⟩ := init_fields F n b c ρ ρc t ms (j + 1) st' acc' v hp' h
      refine ⟨h1, fun i m' hm hd => ?_⟩
      rw [he]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm
        exact (hf hd).mono (prog_grows hp').1
      | succ i =>
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact h2 i m' (by simpa using hm) hd
    cases hk : m.kind with
    | derived =>
      obtain ⟨g, g1, g2, hu⟩ : ∃ g : Cmp → Code, (∀ x, g (.error x) = .throw x) ∧
          (∀ v, g (.ok v) = initMembers F n b c ρ ρc t (j + 1) ms) ∧
          initMembers F n b c ρ ρc t j (m :: ms) = .mkDer (b + j) true (evalE F n m.e (if m.ctor then ρc else ρ) t) g := by
        simp only [initMembers, hk]
        refine ⟨_, ?_, ?_, rfl⟩ <;> intro _ <;> rfl
      rw [hu] at h
      obtain ⟨p1, _, e1⟩ := mkDer_ok g1 hp h
      exact go _ _ p1 (by rw [hu, e1, g2]) (fun _ => ⟨by simp [newDer], by simp [newDer], fun _ => by simp [newDer], fun h' => by rw [hk] at h'; cases h'⟩)
    | derivedBy =>
      obtain ⟨g, g1, g2, hu⟩ : ∃ g : Cmp → Code, (∀ x, g (.error x) = .throw x) ∧
          (∀ v, g (.ok v) = initMembers F n b c ρ ρc t (j + 1) ms) ∧
          initMembers F n b c ρ ρc t j (m :: ms) = (evalE F n m.e (if m.ctor then ρc else ρ) t).then
            (fun f => .mkDer (b + j) true (callE F n f) g) := by
        simp only [initMembers, hk]
        refine ⟨_, ?_, ?_, rfl⟩ <;> intro _ <;> rfl
      rw [hu] at h
      obtain ⟨f, s1, a1, p0, gs, er, e0⟩ := then_ok hp h
      rw [e0] at h
      obtain ⟨p1, gn, e1⟩ := mkDer_ok g1 p0 h
      exact go _ _ p1 (by rw [hu, e0, e1, g2]) (fun _ => ⟨by simp [newDer], by simp [newDer], fun h' => (by rw [hk] at h'; cases h'), fun _ => ⟨f, st, acc, er, gs.trans gn, by simp [newDer]⟩⟩)
    | state =>
      have hu : initMembers F n b c ρ ρc t j (m :: ms) = (evalE F n m.e (if m.ctor then ρc else ρ) t).then (fun v =>
          .mkSrc (b + j) v (fun _ => initMembers F n b c ρ ρc t (j + 1) ms)) := by
        rw [initMembers]; simp only [hk]
      rw [hu] at h
      obtain ⟨f, s1, a1, p0, _, _, e0⟩ := then_ok hp h
      obtain ⟨g1, i1⟩ := write_grows (b + j) f s1 p0.inv
      exact go (newSrc (b + j) f s1) a1 ⟨i1, p0.recs.mono g1⟩ (by rw [hu, e0]; simp only [exec, Mode.isDer, Bool.false_eq_true, ite_false]) (fun h' => by rcases h' with h' | h' <;> rw [hk] at h' <;> cases h')
    | data =>
      have hu : initMembers F n b c ρ ρc t j (m :: ms) = (evalE F n m.e (if m.ctor then ρc else ρ) t).then (fun v =>
          .peek (fun h => .poke { h with cells := fset h.cells (c + j) (some v) } (initMembers F n b c ρ ρc t (j + 1) ms))) := by
        rw [initMembers]; simp only [hk]
      rw [hu] at h
      obtain ⟨f, s1, a1, p0, gs, er, e0⟩ := then_ok hp h
      have q : Eval 0 s1 { s1 with host := { s1.host with cells := fset s1.host.cells (c + j) (some f) } } :=
        quiet_eval 0 rfl rfl rfl rfl rfl (fun _ => Nat.le_refl _) id
      exact go { s1 with host := { s1.host with cells := fset s1.host.cells (c + j) (some f) } } a1
        ⟨p0.inv.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) id, p0.recs.mono q.toGrows⟩
        (by rw [hu, e0]; simp only [exec])
        (fun h' => by rcases h' with h' | h' <;> rw [hk] at h' <;> cases h')
    | run =>
      have hu : initMembers F n b c ρ ρc t j (m :: ms) = (evalE F n m.e (if m.ctor then ρc else ρ) t).then (fun _ =>
          initMembers F n b c ρ ρc t (j + 1) ms) := by
        rw [initMembers]; simp only [hk]
      rw [hu] at h
      obtain ⟨f, s1, a1, p0, gs, er, e0⟩ := then_ok hp h
      exact go _ _ p0 (by rw [hu, e0]) (fun h' => by rcases h' with h' | h' <;> rw [hk] at h' <;> cases h')

theorem props_ofList : ∀ (l : List Prop1), (Props.ofList l).toList = l
  | [] => rfl
  | (k, o, x) :: l => by simp [Props.ofList, Props.toList, props_ofList l]

theorem findProp_none {key : String} : ∀ {l : List Prop1}, (∀ p ∈ l, p.1 ≠ key) → findProp key l = none
  | [], _ => rfl
  | (k, o, x) :: l, h => by
    unfold findProp
    rw [ite_eq_right (h _ (List.mem_cons_self ..))]
    exact findProp_none (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem findProp_append {key : String} : ∀ (l l' : List Prop1), (∀ p ∈ l, p.1 ≠ key) → findProp key (l ++ l') = findProp key l'
  | [], _, _ => rfl
  | (k, o, x) :: l, l', h => by
    simp only [List.cons_append, findProp]
    rw [ite_eq_right (h _ (List.mem_cons_self ..))]
    exact findProp_append l l' (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- The property of a derived field of an instance is its derived, if no other member declares the key before. -/
theorem slots_field (b c : Nat) : ∀ (ms : List Member) (j i : Nat) (m : Member), ms[i]? = some m → m.isDerived →
    (∀ i' m', i' < i → ms[i']? = some m' → m'.kind = .run ∨ m'.key ≠ m.key) →
    findProp m.key (memberSlots b c j ms) = some (.der (b + (j + i)))
  | [], _, _, _, h, _, _ => by simp at h
  | m0 :: ms, j, 0, m, h, hd, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    rcases hd with h | h <;> simp [memberSlots, Member.slot, h, findProp]
  | m0 :: ms, j, i + 1, m, h, hd, hn => by
    simp only [memberSlots]
    rw [findProp_append]
    · rw [show j + (i + 1) = j + 1 + i by omega]
      exact slots_field b c ms (j + 1) i m (by simpa using h) hd (fun i' m' hi' hm' => hn (i' + 1) m' (by omega) (by simpa using hm'))
    · intro p hp
      rcases hn 0 m0 (by omega) rfl with h0 | h0
      · simp [Member.slot, h0] at hp
      · unfold Member.slot at hp
        split at hp <;> simp at hp <;> subst hp <;> exact h0

/-- **An instance has its own deriveds** (derived.class-field). If `new C(args)` completes in the state `st`, its value
  is a new object `t`, and each derived field `m` of the class, public or private, declared by a field definition
  or by an assignment in the constructor, with `$derived` or `$derived.by`, has a derived of its own: the
  property `m.key` of `t` is derived `b + i`, which can be assigned and whose function evaluates the expression of
  the field with `this` bound to `t`. The numbers of an instance begin at `b`, so two instances with disjoint
  numbers share none. -/
theorem instance_fields (F : Nat → FnDef) (n : Nat) (C : ClassDef) (b : Nat) (ρ : Scope) (args : List Val) {st : St} (hi : Inv st)
    {t : Val} (h : (exec upd .none (construct F n C b ρ args) st []).res = .ok t) {i : Nat} {m : Member} (hm : C.members[i]? = some m)
    (hd : m.isDerived) (hn : ∀ i' m', i' < i → C.members[i']? = some m' → m'.kind = .run ∨ m'.key ≠ m.key) :
    t.nullish = false ∧ slotOf t m.key = some (.der (b + i)) ∧
      ∃ env, FieldOK F n env t m (b + i) (exec upd .none (construct F n C b ρ args) st []).st := by
  simp only [construct, exec] at h ⊢
  generalize hq : bindParams { st.host with next := st.host.next + 1, ncell := st.host.ncell + C.members.length } ρ C.params args = q at h ⊢
  have hp : Pre { st with host := q.1 } [] :=
    ⟨hi.quiet rfl rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) id, fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨rfl, h2⟩ := init_fields F n b st.host.ncell ρ q.2 _ C.members 0 _ [] t hp h
  refine ⟨rfl, ?_, _, by have := h2 i m hm hd; rwa [Nat.zero_add] at this⟩
  have := slots_field b st.host.ncell C.members 0 i m hm hd hn
  rw [Nat.zero_add] at this
  simp only [slotOf, props_ofList]; exact this

/-- **A read of a derived field is a read of its derived** (sec-derived-fields): the access `t.key` performs the same
  Get, in every mode of the agent, as a derived variable with that derived. -/
theorem field_read {t : Val} {key : String} {k : Nat} (ht : t.nullish = false) (hs : slotOf t key = some (.der k)) {m : Mode}
    (hm : m.below k = true) (st : St) (acc : List (Dep Cmp)) :
    exec upd m (getMem t key) st acc = readSig upd m true (.der k) st acc ∧
      (exec upd m (getMem t key) st acc).st = readSt k st ∧
      (exec upd m (getMem t key) st acc).res = (readSt k st).d.cur (.der k) := by
  have h : exec upd m (getMem t key) st acc = readSig upd m true (.der k) st acc := by
    simp only [getMem, ht, Bool.false_eq_true, ite_false, hs, readSlot, exec]
    cases h : (readSig upd m true (.der k) st acc).res <;> simp only [Code.done, exec] <;> rw [← h]
  obtain ⟨h1, h2⟩ := read_eq hm true st acc
  exact ⟨h, by rw [h]; exact h1, by rw [h]; exact h2⟩

/-- **A derived field behaves as a derived variable of the instance** (derived.class-field). Let the property `key` of
  the instance `t` be derived `k` (`instance_fields`), let `st` be any state of a history, and let `r` be the
  outcome of an access `t.key` by code that is not the function of a derived.
  * Lazy: a derived that was evaluated was read or assigned; if `k` was never evaluated, this access evaluates its
    function once, in the state of the access, and completes as it does.
  * Memoized: whatever the program does after it, if no dependency of `k` changed at the time of a later access, that
    access calls nothing, and, unless `k` was assigned, completes in the same way.
  * Reactive: if a dependency changed, the later access has evaluated the function again and discarded an assigned
    value; and a value that is not an assigned one is always the completion of the function on the current values
    of the signals that it reads.
  * Once: any number of reads without a write in between evaluate the function at most once. -/
theorem class_field {t : Val} {key : String} {k : Nat} (ht : t.nullish = false) (hs : slotOf t key = some (.der k)) {st : St} (hi : Inv st)
    {m : Mode} (hm : m.isDer = false) (acc : List (Dep Cmp)) :
    let r := exec upd m (getMem t key) st acc
    (0 < st.d.runs k → 0 < st.rd k ∨ 0 < st.asn k) ∧
    (st.d.runs k = 0 → r.st.d.runs k = 1 ∧
      r.res = (exec (upBelow k) (.derived k) (st.fn k) { st with rd := fset st.rd k (st.rd k + 1) } []).res) ∧
    (∀ b, Grows r.st b → Inv b →
      let r' := exec upd m (getMem t key) b acc
      (Unchanged k r.st r'.st → r'.st.d.runs k = r.st.d.runs k ∧ (r'.st.asn k = r.st.asn k → r'.res = r.res)) ∧
      ((∃ e ∈ r.st.d.deps k, r'.st.d.curVer e.sig ≠ r.st.d.curVer e.sig) →
        r.st.d.runs k < r'.st.d.runs k ∧ (r'.st.asn k = r.st.asn k → r'.st.d.asg k = false))) ∧
    (r.st.bad = false → r.st.d.asg k = false →
      Poss r.st.d.cur (fun s => In (r.st.d.deps k) s ∧ XM.fresh r.st.d s) (r.st.fn k) r.res) ∧
    (∀ ks, (readAll ks st).d.runs k ≤ st.d.runs k + 1) := by
  have hb : m.below k = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  obtain ⟨_, e1, e2⟩ := field_read ht hs hb st acc
  dsimp only
  rw [e1, e2]
  obtain ⟨_, i1, f1, _⟩ := read_ok k hi
  refine ⟨hi.why k, fun h => ?_, fun b hg hib => ?_, fun h1 h2 => read_current hi k h2 h1, fun ks => reads_once hi ks k⟩
  · obtain ⟨a, _, c⟩ := first_read hi k h; exact ⟨c, a⟩
  · obtain ⟨_, e3, e4⟩ := field_read ht hs hb b acc
    rw [e3, e4]
    obtain ⟨E, _, f2, _⟩ := read_ok k hib
    exact ⟨fun hu => memo f1 (hg.trans E.toGrows) hu, fun hch => changed_reruns (hg.trans E.toGrows) f1 f2 hch⟩

/-! ### derived.class-field.override -/

/-- **Assigning a derived field is AssignDerived** (sec-derived-fields): `t.key = v` in code that is not the function of a
  derived evaluates to `v` and leaves the state of AssignDerived for the derived of the field; the same holds for
  a derived variable declared with `let`. -/
theorem field_write {t : Val} {key : String} {k : Nat} (ht : t.nullish = false) (hs : slotOf t key = some (.der k)) {m : Mode}
    (hm : m.isDer = false) {st : St} (hl : st.lets k = true) (v : Val) (acc : List (Dep Cmp)) :
    exec upd m (setMem t key v) st acc = ⟨assignSt k v st, .ok v, acc⟩ := by
  simp only [setMem, ht, Bool.false_eq_true, ite_false, hs, exec, assign_run hm hl, Code.done]

/-- **Assigning a derived field overrides its value** (derived.class-field.override, with the rules of
  sec-derived-override). Let the property `key` of `t` be derived `k` of a derived field, in any state, evaluated or
  not, up to date or not. After `t.key = v`, in the state `a`:
  * an access `t.key` returns `v`, without an evaluation;
  * whatever the program does, as long as no dependency of `k` changes and `k` is not assigned again, an access
    returns `v`;
  * once a dependency changed, an access evaluates the function again, and the assigned value is discarded;
  * reactions that depend on `k` are notified (it has a new version) exactly if `v` is not strictly equal to the
    up-to-date value before the assignment. -/
theorem class_field_override {t : Val} {key : String} {k : Nat} (ht : t.nullish = false) (hs : slotOf t key = some (.der k)) {st : St}
    (hi : Inv st) (hl : st.lets k = true) {m : Mode} (hm : m.isDer = false) (v : Val) (acc : List (Dep Cmp)) :
    let a := (exec upd m (setMem t key v) st acc).st
    let get := fun s => exec upd m (getMem t key) s acc
    ((get a).res = .ok v ∧ (get a).st.d.runs k = a.d.runs k) ∧
    (∀ b, Grows a b → Inv b → (get b).st.asn k = a.asn k →
      (Unchanged k a (get b).st → (get b).res = .ok v) ∧
      ((∃ e ∈ a.d.deps k, (get b).st.d.curVer e.sig ≠ a.d.curVer e.sig) →
        a.d.runs k < (get b).st.d.runs k ∧ (get b).st.d.asg k = false)) ∧
    (a.d.dver k ≠ (broughtUp k st).d.dver k ↔ ¬ ∃ w, (broughtUp k st).d.cur (.der k) = .ok w ∧ strictEq v w = true) := by
  have hb : m.below k = true := by cases m <;> simp_all [Mode.isDer, Mode.below]
  dsimp only
  rw [field_write ht hs hm hl v acc]
  dsimp only
  obtain ⟨_, _, _, _, h5, h6⟩ := assign_read hi hl v
  obtain ⟨_, e1, e2⟩ := field_read ht hs hb (assignSt k v st) acc
  rw [e1, e2]
  refine ⟨⟨h5, h6⟩, fun b hg hib => ?_, assign_notifies hi hl v⟩
  obtain ⟨_, e3, e4⟩ := field_read ht hs hb b acc
  rw [e3, e4]
  obtain ⟨E, _, f2, _⟩ := read_ok k hib
  exact fun ha => ⟨fun hu => (assign_holds hi hl v (hg.trans E.toGrows) hu ha).1, fun hch => assign_reset hi hl v (hg.trans E.toGrows) f2 ha hch⟩

end SvelteReactivity.Pkg05DerivedEffects05
