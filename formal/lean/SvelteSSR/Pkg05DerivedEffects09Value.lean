/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: the server runtime gives an expression that
  only reads the value that it has in the current store (`value`, `den`), although it calls functions
  only when they are needed and keeps results.
-/
import SvelteSSR.Pkg05DerivedEffects09

namespace SvelteSSR.Pkg05DerivedEffects09

/-! ### Values do not depend on the step bound -/

theorem dCall_sim (P : Prog) {dn dn' : Dn} (hd : ∀ env e o, dn env e = some o → dn' env e = some o)
    (f a : Val) (o : Out) (h : dCall P dn f a = some o) : dCall P dn' f a = some o := by
  unfold dCall at h ⊢
  split at h
  · split at h
    · exact hd _ _ _ h
    · exact h
  · exact h
  · exact h

theorem dRead_sim {rd rd' : Nat → Option Out} (hr : ∀ c o, rd c = some o → rd' c = some o)
    (b : Option Bind) (o : Out) (h : dRead rd b = some o) : dRead rd' b = some o := by
  unfold dRead at h ⊢
  split at h
  · exact hr _ _ h
  · exact h
  · exact h

theorem oThen_sim {x x' : Option Out} {k k' : Val → Option Out} (hx : ∀ o, x = some o → x' = some o)
    (hk : ∀ v o, k v = some o → k' v = some o) (o : Out) (h : oThen x k = some o) : oThen x' k' = some o := by
  cases x with
  | none => cases h
  | some y =>
    rw [hx y rfl]
    cases y with
    | val v => exact hk v o h
    | exc v => exact h
    | oom => exact h

theorem dStep_sim (P : Prog) {rd rd' : Nat → Option Out} {dn dn' : Dn}
    (hr : ∀ c o, rd c = some o → rd' c = some o) (hd : ∀ env e o, dn env e = some o → dn' env e = some o)
    (env : Env) (e : Exp) (o : Out) (h : dStep P rd dn env e = some o) : dStep P rd' dn' env e = some o := by
  cases e with
  | var x => exact dRead_sim hr _ _ h
  | fld e f => exact oThen_sim (hd _ _) (fun v => dRead_sim hr _) _ h
  | bin op a b => exact oThen_sim (hd _ _) (fun v => oThen_sim (hd _ _) (fun _ _ h => h)) _ h
  | cond c a b => exact oThen_sim (hd _ _) (fun v => hd _ _) _ h
  | call f a => exact oThen_sim (hd _ _) (fun v => oThen_sim (hd _ _) (fun w => dCall_sim P hd _ _)) _ h
  | comp f a => exact oThen_sim (hd _ _) (fun v => oThen_sim (hd _ _) (fun w => dCall_sim P hd _ _)) _ h
  | seq a b => exact oThen_sim (hd _ _) (fun v => hd _ _) _ h
  | letc x a b => exact oThen_sim (hd _ _) (fun v => hd _ _) _ h
  | throw e => exact oThen_sim (hd _ _) (fun _ _ h => h) _ h
  | log e => exact oThen_sim (hd _ _) (fun _ _ h => h) _ h
  | text e => exact oThen_sim (hd _ _) (fun _ _ h => h) _ h
  | tryc a x b =>
    dsimp only [dStep] at h ⊢
    cases ha : dn env a with
    | none => rw [ha] at h; cases h
    | some y =>
      rw [ha] at h; rw [hd _ _ _ ha]
      cases y with
      | exc v => exact hd _ _ _ h
      | val v => exact h
      | oom => exact h
  | set | setFld | letv | letd => cases h
  | _ => exact h

/-- If every value of a cell in `h` is its value in `h'`, so is every value of an expression. -/
theorem den_sim (P : Prog) (j : Nat) {stk stk' : List Nat} {h h' : Nat → Option Cell} : ∀ n,
    (∀ k, k < n → ∀ c o, value P k stk h c = some o → value P (k + j) stk' h' c = some o) →
    ∀ env e o, den P n stk h env e = some o → den P (n + j) stk' h' env e = some o := by
  intro n
  induction n with
  | zero => intro _ env e o hd; simp [den] at hd
  | succ n ih =>
    intro hv env e o hd
    rw [show n + 1 + j = (n + j) + 1 by omega]
    unfold den at hd ⊢
    exact dStep_sim P (hv n (Nat.lt_succ_self n)) (ih fun k hk => hv k (Nat.lt_succ_of_lt hk)) env e o hd

theorem value_mono (P : Prog) (j : Nat) {h : Nat → Option Cell} : ∀ n stk stk', (∀ c ∈ stk', c ∈ stk) →
    ∀ c o, value P n stk h c = some o → value P (n + j) stk' h c = some o := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => intro stk stk' _ c o hv; simp [value] at hv
    | succ n =>
      intro stk stk' hs c o hv
      rw [show n + 1 + j = (n + j) + 1 by omega]
      unfold value at hv ⊢
      split at hv
      · cases hv
      · rename_i hc
        rw [ite_eq_right fun h' => hc (hs c h')]
        split at hv
        · cases hv
        · exact hv
        · split at hv
          · exact hv
          · exact hv
          · split at hv
            · cases hv
            · rename_i hb
              rw [ite_eq_right hb]
              refine dCall_sim P (den_sim P j n fun k hk => ih k (Nat.lt_succ_of_lt hk) _ _ ?_) _ _ _ hv
              intro c' hc'
              rcases List.mem_cons.1 hc' with h1 | h1
              · exact h1 ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hs _ h1)

/-- A cell has at most one value in a store. -/
theorem value_det (P : Prog) {h : Nat → Option Cell} {n m : Nat} {stk stk' : List Nat} {c : Nat} {o o' : Out}
    (h1 : value P n stk h c = some o) (h2 : value P m stk' h c = some o') : o = o' := by
  have a := value_mono P m n stk [] (by simp) c o h1
  have b := value_mono P n m stk' [] (by simp) c o' h2
  rw [Nat.add_comm] at b
  exact Option.some.inj (a.symm.trans b)

/-! ### The runtime agrees with the values -/

/-- The store `h` is the store `h0` with some results kept, each being the value of its derived in
  `h0`. Nothing is said about the cells `stk`, and about the cells that `h0` does not have. -/
def Good (P : Prog) (stk : List Nat) (h0 h : Nat → Option Cell) : Prop :=
  ∀ c, c ∉ stk → h0 c = none ∨ h c = h0 c ∨
    ∃ f i o m, h0 c = some (.der f i false none none) ∧ h c = some (.der f i false none (some o)) ∧
      value P m [] h0 c = some o

theorem Good.refl (P : Prog) (stk : List Nat) (h : Nat → Option Cell) : Good P stk h h :=
  fun _ _ => .inr (.inl rfl)

/-- Every read of a derived in this part of a trace gives the value of the derived in `h0`. -/
def Reads (P : Prog) (h0 : Nat → Option Cell) (L : List Ev) : Prop :=
  ∀ c o, Ev.rd c o ∈ L → ∀ n o0, value P n [] h0 c = some o0 → o = o0 ∨ o = .oom

/-- The new part of a trace has only such reads. -/
def Seg (P : Prog) (h0 : Nat → Option Cell) (s s' : St) : Prop :=
  s'.next = s.next ∧ ∃ L, s'.tr = L ++ s.tr ∧ Reads P h0 L ∧
    ∀ e ∈ L, (∀ c v, e ≠ .wr c v) ∧ (∀ c v, e ≠ .asg c v)

theorem Seg.refl (P : Prog) (h0 : Nat → Option Cell) (s : St) : Seg P h0 s s :=
  ⟨rfl, [], rfl, by simp [Reads], by simp⟩

theorem Seg.trans {P : Prog} {h0 : Nat → Option Cell} {a b c : St} (h1 : Seg P h0 a b) (h2 : Seg P h0 b c) :
    Seg P h0 a c := by
  obtain ⟨n1, L1, e1, r1, q1⟩ := h1
  obtain ⟨n2, L2, e2, r2, q2⟩ := h2
  refine ⟨n2.trans n1, L2 ++ L1, by rw [e2, e1, List.append_assoc], ?_, ?_⟩
  · intro c o hm
    rcases List.mem_append.1 hm with h | h
    · exact r2 c o h
    · exact r1 c o h
  · intro e hm
    rcases List.mem_append.1 hm with h | h
    · exact q2 e h
    · exact q1 e h

/-- One event that is not a write, and is a correct read if it is a read. -/
theorem Seg.one {P : Prog} {h0 : Nat → Option Cell} (s : St) (s' : St) (e : Ev) (hn : s'.next = s.next)
    (ht : s'.tr = e :: s.tr)
    (h : ∀ c o, e = .rd c o → ∀ n o0, value P n [] h0 c = some o0 → o = o0 ∨ o = .oom)
    (hw : (∀ c v, e ≠ .wr c v) ∧ (∀ c v, e ≠ .asg c v)) : Seg P h0 s s' :=
  ⟨hn, [e], ht, fun c o hm => h c o (List.mem_singleton.1 hm).symm, fun e' he => by
    rw [List.mem_singleton.1 he]; exact hw⟩

/-- What the evaluator with step bound `m` does with code that has the value `o` with bound `n`. -/
def Res (P : Prog) (m n : Nat) (stk : List Nat) (h0 : Nat → Option Cell) (o : Out) (s : St) (x : Out × St) : Prop :=
  Seg P h0 s x.2 ∧ ((x.1 = .oom ∧ m < n) ∨
    (x.1 = o ∧ Good P stk h0 x.2.heap ∧ ∀ c ∈ stk, x.2.heap c = s.heap c))

theorem then_res {P : Prog} {m n : Nat} {stk : List Nat} {h0 : Nat → Option Cell} {o : Out} {s : St}
    {d : Option Out} {k : Val → Option Out} {x : Out × St} {k' : Val → St → Out × St}
    (h : oThen d k = some o) (hx : ∀ o1, d = some o1 → Res P m n stk h0 o1 s x)
    (hk : ∀ v s', k v = some o → Good P stk h0 s'.heap → Res P m n stk h0 o s' (k' v s')) :
    Res P m n stk h0 o s (andThen x k') := by
  cases d with
  | none => cases h
  | some o1 =>
    obtain ⟨hs, hr⟩ := hx o1 rfl
    obtain ⟨x1, s1⟩ := x
    rcases hr with ⟨e, hlt⟩ | ⟨e, hg, hk1⟩
    · dsimp only at e; subst e
      exact ⟨hs, .inl ⟨rfl, hlt⟩⟩
    · dsimp only at e; subst e
      cases x1 with
      | val v =>
        obtain ⟨hs2, hr2⟩ := hk v s1 h hg
        refine ⟨hs.trans hs2, ?_⟩
        rcases hr2 with h2 | ⟨e2, hg2, hk2⟩
        · exact .inl h2
        · exact .inr ⟨e2, hg2, fun c hc => (hk2 c hc).trans (hk1 c hc)⟩
      | exc v => cases h; exact ⟨hs, .inr ⟨rfl, hg, hk1⟩⟩
      | oom => cases h; exact ⟨hs, .inr ⟨rfl, hg, hk1⟩⟩

theorem Res.ret {P : Prog} {m n : Nat} {stk : List Nat} {h0 : Nat → Option Cell} {o : Out} {s : St}
    (hg : Good P stk h0 s.heap) : Res P m n stk h0 o s (o, s) :=
  ⟨.refl P h0 s, .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩

theorem Res.up {P : Prog} {m n : Nat} {stk : List Nat} {h0 : Nat → Option Cell} {o : Out} {s : St} {x : Out × St}
    (h : Res P m n stk h0 o s x) : Res P (m + 1) (n + 1) stk h0 o s x :=
  ⟨h.1, h.2.imp (fun ⟨a, b⟩ => ⟨a, Nat.succ_lt_succ b⟩) id⟩

/-- An evaluator that agrees with the values that have bound `n`. -/
def Agrees (P : Prog) (h0 : Nat → Option Cell) (ev : Ev') (m n : Nat) : Prop :=
  ∀ stk r env e o s, Good P stk h0 s.heap → den P n stk h0 env e = some o → Res P m n stk h0 o s (ev r env e s)

theorem callV_res {P : Prog} {h0 : Nat → Option Cell} {ev : Ev'} {m n : Nat} (ha : Agrees P h0 ev m n)
    {stk : List Nat} (r : Bool) (f a : Val) (o : Out) (s : St) (hg : Good P stk h0 s.heap)
    (h : dCall P (den P n stk h0) f a = some o) : Res P m n stk h0 o s (callV P ev r f a s) := by
  unfold dCall at h
  unfold callV
  split at h
  · split at h
    · exact ha _ _ _ _ _ _ hg h
    · cases h; exact .ret hg
  · cases h; exact .ret hg
  · cases h
    exact .ret hg

theorem readC_res {P : Prog} {h0 : Nat → Option Cell} {ev : Ev'} {m : Nat}
    (ha : ∀ n, Agrees P h0 ev m n)
    {stk : List Nat} (r : Bool) (n c : Nat) (o : Out) (s : St) (hg : Good P stk h0 s.heap)
    (h : value P (n + 1) stk h0 c = some o) : Res P m n stk h0 o s (readC P ev r c s) := by
  have hv0 : value P (n + 1) [] h0 c = some o := by
    simpa using value_mono P 0 (n + 1) stk [] (by simp) c o h
  have h' := h
  unfold value at h
  split at h
  · cases h
  · rename_i hc
    have hrd : ∀ (o1 : Out), o1 = o ∨ o1 = .oom → ∀ c' o', Ev.rd c o1 = .rd c' o' → ∀ n o0, value P n [] h0 c' = some o0 →
        o' = o0 ∨ o' = .oom := by
      intro o1 h1 c' o' he n o0 hv
      cases he
      rcases h1 with h1 | h1
      · exact .inl (h1.trans (value_det P hv0 hv))
      · exact .inr h1
    rcases hg c hc with h0n | he | ⟨f, i, o', m', h0c, hsc, hv'⟩
    · rw [h0n] at h; cases h
    · rw [← he] at h
      unfold readC
      split at h
      · cases h
      · rename_i v hsc
        cases h
        exact ⟨.one _ _ _ rfl rfl (by simp) (by simp), .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩
      · rename_i f i b a k hsc
        have h1 : ∀ s' : St, Seg P h0 s' (s'.emit (.req c)) := fun s' => .one _ _ _ rfl rfl (by simp) (by simp)
        split at h
        · cases h
          exact ⟨(h1 s).trans (.one _ _ _ rfl rfl (hrd _ (.inl rfl)) (by simp)), .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩
        · cases h
          exact ⟨(h1 s).trans (.one _ _ _ rfl rfl (hrd _ (.inl rfl)) (by simp)), .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩
        · split at h
          · cases h
          · rename_i hb
            have hb : b = false := by cases b <;> simp_all
            subst hb
            simp only [Bool.false_eq_true, ite_false]
            generalize hs2 : (((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c)) = s2
            have e2 : s2.heap = upd s.heap c (.der f i true none none) := by rw [← hs2]; rfl
            have g2 : Good P (c :: stk) h0 s2.heap := by
              intro c' hc'
              rw [List.mem_cons, not_or] at hc'
              rw [e2]
              simp only [upd, ite_eq_right hc'.1]
              exact hg c' hc'.2
            have q2 : Seg P h0 s s2 := by
              rw [← hs2]
              exact (h1 s).trans (.one _ _ _ rfl rfl (by simp) (by simp))
            have hr := callV_res (ha n) r f .undef o s2 g2 h
            generalize callV P ev r f .undef s2 = x at hr
            obtain ⟨o1, s3⟩ := x
            obtain ⟨hs3, hr⟩ := hr
            dsimp only at hs3 hr ⊢
            have ho1 : o1 = o ∨ o1 = .oom := by rcases hr with h | h; exact .inr h.1; exact .inl h.1
            refine ⟨?_, ?_⟩
            · refine (q2.trans hs3).trans ?_
              have : ∀ s4 : St, s4.next = s3.next → s4.tr = s3.tr → Seg P h0 s3 ((s4.emit (.fin c o1)).emit (.rd c o1)) := by
                intro s4 hn4 ht4
                exact (Seg.one s3 (s4.emit (.fin c o1)) (.fin c o1) hn4 (by simp [St.emit, ht4]) (by simp) (by simp)).trans
                  (.one _ _ _ rfl rfl (hrd _ ho1) (by simp))
              split
              · exact this _ rfl rfl
              · exact this _ rfl rfl
            · rcases hr with hr | ⟨ho, hg3, hk3⟩
              · exact .inl hr
              · subst ho
                have h3c : s3.heap c = some (.der f i true none none) := by
                  rw [hk3 c List.mem_cons_self, e2]; simp [upd]
                rw [h3c]
                refine .inr ⟨rfl, ?_, ?_⟩
                · intro c' hc'
                  simp only [St.emit, St.put, finish]
                  by_cases hcc : c' = c
                  · subst hcc
                    simp only [upd, ite_true]
                    split
                    · exact .inr (.inr ⟨f, i, o1, n + 1, by rw [← he, hsc], rfl, hv0⟩)
                    · exact .inr (.inl (by rw [← he, hsc]))
                  · simp only [upd, ite_eq_right hcc]
                    exact hg3 c' (by simp [hcc, hc'])
                · intro c' hc'
                  have hcc : c' ≠ c := fun h => hc (h ▸ hc')
                  simp only [St.emit, St.put, upd, ite_eq_right hcc]
                  rw [hk3 c' (List.mem_cons_of_mem _ hc'), e2]
                  simp [upd, hcc]
    · have : o' = o := value_det P hv' hv0
      subst this
      unfold readC
      simp only [hsc]
      exact ⟨(Seg.one s (s.emit (.req c)) (.req c) rfl rfl (by simp) (by simp)).trans (.one _ _ _ rfl rfl (hrd _ (.inl rfl)) (by simp)),
        .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩

theorem readB_res {P : Prog} {h0 : Nat → Option Cell} {ev : Ev'} {m : Nat}
    (ha : ∀ n, Agrees P h0 ev m n) {stk : List Nat} (r : Bool) (n : Nat) (b : Option Bind) (o : Out) (s : St)
    (hg : Good P stk h0 s.heap) (h : dRead (value P n stk h0) b = some o) :
    Res P m n stk h0 o s (readB P ev r b s) := by
  unfold dRead at h
  unfold readB
  split at h
  · cases n with
    | zero => simp [value] at h
    | succ n => exact ⟨(readC_res ha r n _ o s hg h).1, (readC_res ha r n _ o s hg h).2.imp (fun ⟨a, b⟩ => ⟨a, by omega⟩) id⟩
  · cases h; exact .ret hg
  · cases h; exact .ret hg

/-- **The runtime computes values**: code that has the value `o` in the store `h0` completes with `o`
  in every state that has this store with some results kept, and changes nothing but kept results
  (unless the step bound of the evaluator is too small). -/
theorem eval_agrees (P : Prog) (h0 : Nat → Option Cell) : ∀ m n, Agrees P h0 (eval P m) m n := by
  intro m
  induction m with
  | zero =>
    intro n stk r env e o s _ h
    cases n with
    | zero => simp [den] at h
    | succ n => exact ⟨.refl P h0 s, .inl ⟨rfl, Nat.succ_pos n⟩⟩
  | succ m ih =>
    intro n stk r env e o s hg h
    cases n with
    | zero => simp [den] at h
    | succ n =>
      refine Res.up ?_
      unfold den at h
      have hb := fun r b o s => @readB_res P h0 (eval P m) m ih stk r n b o s
      have hc := fun r f a o s => @callV_res P h0 (eval P m) m n (ih n) stk r f a o s
      have hi := fun r env e o s => ih n stk r env e o s
      cases e with
      | var x => exact hb _ _ _ _ hg h
      | fld e f => exact then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => hb _ _ _ _ hg h
      | bin op a b =>
        refine then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => ?_
        refine then_res h (fun _ => hi _ _ _ _ _ hg) fun w s' h hg => ?_
        split at h <;> cases h <;> exact .ret hg
      | cond c a b => exact then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => hi _ _ _ _ _ hg h
      | call f a =>
        exact then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg =>
          then_res h (fun _ => hi _ _ _ _ _ hg) fun w s' h hg => hc _ _ _ _ _ hg h
      | comp f a =>
        exact then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg =>
          then_res h (fun _ => hi _ _ _ _ _ hg) fun w s' h hg => hc _ _ _ _ _ hg h
      | seq a b => exact then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => hi _ _ _ _ _ hg h
      | letc x a b => exact then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => hi _ _ _ _ _ hg h
      | throw e =>
        refine then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => ?_
        cases h; exact .ret hg
      | log e =>
        refine then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => ?_
        cases h; exact ⟨.one _ _ _ rfl rfl (by simp) (by simp), .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩
      | text e =>
        refine then_res h (fun _ => hi _ _ _ _ _ hg) fun v s' h hg => ?_
        cases h; exact ⟨.one _ _ _ rfl rfl (by simp) (by simp), .inr ⟨rfl, hg, fun _ _ => rfl⟩⟩
      | tryc a x b =>
        dsimp only [dStep] at h
        dsimp only [eval, step]
        cases ha : den P n stk h0 env a with
        | none => rw [ha] at h; cases h
        | some y =>
          rw [ha] at h
          obtain ⟨hs, hr⟩ := hi r env a y s hg ha
          generalize eval P m r env a s = z at hs hr
          obtain ⟨z1, s1⟩ := z
          rcases hr with ⟨e, hlt⟩ | ⟨e, hg1, hk1⟩
          · dsimp only at e; subst e
            exact ⟨hs, .inl ⟨rfl, hlt⟩⟩
          · dsimp only at e; subst e
            cases z1 with
            | exc v =>
              obtain ⟨hs2, hr2⟩ := hi r _ b o s1 hg1 h
              exact ⟨hs.trans hs2, hr2.imp id fun ⟨a, b, c⟩ => ⟨a, b, fun d hd => (c d hd).trans (hk1 d hd)⟩⟩
            | val v => cases h; exact ⟨hs, .inr ⟨rfl, hg1, hk1⟩⟩
            | oom => cases h; exact ⟨hs, .inr ⟨rfl, hg1, hk1⟩⟩
      | set | setFld | letv | letd => cases h
      | _ => cases h; exact .ret hg

/-! ### Reads of a derived -/

/-- **The value of a read** (derived.server, derived.server.outside-render). A read of a variable whose
  cell is a derived, during a render or not, in any state: if the derived has a value in the current store
  (its function reads variables, objects and other deriveds, calls functions and throws and catches
  exceptions, but writes and declares nothing), the read completes with that value. For a derived
  without an assigned value and a kept result, this is the completion of its function computed from
  the values that the state has now. The read writes nothing, and it changes the store only by
  keeping results that are the values of their deriveds, so every later read of anything gives what
  it would have given. -/
theorem read_value (P : Prog) (r : Bool) (env : Env) (x : String) (c n m : Nat) (o : Out) (s : St)
    (hx : lookup env x = some (.cell c)) (h : value P n [] s.heap c = some o) (hm : n < m) :
    (eval P m r env (.var x) s).1 = o ∧ Good P [] s.heap (eval P m r env (.var x) s).2.heap ∧
      Seg P s.heap s (eval P m r env (.var x) s).2 := by
  have hd : den P (n + 1) [] s.heap env (.var x) = some o := by
    simpa [den, dStep, hx, dRead] using h
  obtain ⟨hs, hr⟩ := eval_agrees P s.heap m (n + 1) [] r env (.var x) o s (.refl P [] _) hd
  rcases hr with ⟨_, h1⟩ | ⟨h1, h2, _⟩
  · omega
  · exact ⟨h1, h2, hs⟩

/-- What the value of a derived without an assigned value and a kept result is: the completion of
  its function in the same store, in which the derived itself has no value. -/
theorem value_fresh (P : Prog) (n c : Nat) (f : Val) (i : Bool) (h : Nat → Option Cell)
    (hc : h c = some (.der f i false none none)) :
    value P (n + 1) [] h c = dCall P (den P n [c] h) f .undef := by
  simp [value, hc]

/-- Kept results do not change values: what an expression that only reads gives in a store, it gives
  after any reads. -/
theorem Good.den {P : Prog} {h h' : Nat → Option Cell} (hg : Good P [] h h') {n : Nat} {env : Env} {e : Exp}
    {o : Out} (hd : den P n [] h env e = some o) (r : Bool) (m : Nat) (s : St) (hs : s.heap = h') (hm : n ≤ m) :
    (eval P m r env e s).1 = o := by
  subst hs
  obtain ⟨_, ⟨_, hr⟩ | ⟨hr, _⟩⟩ := eval_agrees P h m n [] r env e o s hg hd
  · omega
  · exact hr

/-- **Equal values, equal results** (derived.server.error). Let `H` list values of cells, and let the
  function `f` of derived `c`, reading these values only, complete with `o` (an exception, or a value).
  In every state in which the cells have these values, when `c` has no assigned value and no kept
  result, a read of `c` completes with `o`, whatever else differs between the states: so if a read of a derived
  threw, a later read throws the same value when the values that the function reads are unchanged. -/
theorem read_same_values (P : Prog) (H : Nat → Option Cell) (r : Bool) (env : Env) (x : String)
    (c n j m : Nat) (f : Val) (i : Bool) (o : Out) (s : St) (hx : lookup env x = some (.cell c))
    (hc : s.heap c = some (.der f i false none none))
    (hf : dCall P (Pkg05DerivedEffects09.den P n [c] H) f .undef = some o)
    (hv : ∀ k, k < n → ∀ c' o', value P k [c] H c' = some o' → value P (k + j) [c] s.heap c' = some o')
    (hm : n + j + 1 < m) : (eval P m r env (.var x) s).1 = o := by
  refine (read_value P r env x c (n + j + 1) m o s hx ?_ hm).1
  rw [value_fresh P _ c f i _ hc]
  exact dCall_sim P (den_sim P j n hv) _ _ _ hf

end SvelteSSR.Pkg05DerivedEffects09
