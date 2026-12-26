/-
  Annex D.7 (SvelteSSR), package 05-derived-effects-09: the result of the function of a derived depends
  only on the values that it reads, for every function, also one that declares variables, creates objects
  and deriveds, and writes state (derived.server.error).

  Two calls of a function at different times create different cells. `ρ` relates the names of the cells of
  the two calls; `VR ρ` relates values that are the same up to these names.
-/
import SvelteSSR.Pkg05DerivedEffects09Trace

namespace SvelteSSR.Pkg05DerivedEffects09

mutual
/-- The same value, up to the names of cells. -/
inductive VR (ρ : Nat → Nat → Prop) : Val → Val → Prop where
  | undef : VR ρ .undef .undef
  | null : VR ρ .null .null
  | bool (b : Bool) : VR ρ (.bool b) (.bool b)
  | int (n : Int) : VR ρ (.int n) (.int n)
  | str (s : String) : VR ρ (.str s) (.str s)
  | noop : VR ρ .noop .noop
  | clo (i : Nat) {a b : Env} : ER ρ a b → VR ρ (.clo i a) (.clo i b)
  | obj {a b : Env} : ER ρ a b → VR ρ (.obj a) (.obj b)
  | host : VR ρ .host .host
inductive BR (ρ : Nat → Nat → Prop) : Bind → Bind → Prop where
  | cell {c d : Nat} : ρ c d → BR ρ (.cell c) (.cell d)
  | val {v w : Val} : VR ρ v w → BR ρ (.val v) (.val w)
inductive ER (ρ : Nat → Nat → Prop) : Env → Env → Prop where
  | nil : ER ρ [] []
  | cons (x : String) {a b : Bind} {s t : Env} : BR ρ a b → ER ρ s t → ER ρ ((x, a) :: s) ((x, b) :: t)
end

/-- The same completion; nothing is said when a step bound was reached. -/
def OR (ρ : Nat → Nat → Prop) : Out → Out → Prop
  | .val v, .val w => VR ρ v w
  | .exc v, .exc w => VR ρ v w
  | .oom, _ => True
  | _, .oom => True
  | _, _ => False

mutual
/-- Every value is the same as itself. -/
theorem VR.refl {ρ : Nat → Nat → Prop} (h : ∀ c, ρ c c) : ∀ v, VR ρ v v
  | .undef => .undef | .null => .null | .bool b => .bool b | .int n => .int n | .str s => .str s
  | .noop => .noop | .clo i env => .clo i (ER.refl h env) | .obj env => .obj (ER.refl h env) | .host => .host
theorem BR.refl {ρ : Nat → Nat → Prop} (h : ∀ c, ρ c c) : ∀ b, BR ρ b b
  | .cell c => .cell (h c) | .val v => .val (VR.refl h v)
theorem ER.refl {ρ : Nat → Nat → Prop} (h : ∀ c, ρ c c) : ∀ env, ER ρ env env
  | [] => .nil
  | (x, b) :: env => .cons x (BR.refl h b) (ER.refl h env)
end

/-- The operators do not depend on the names of cells (they may compare them, when `ρ` is one-to-one). -/
structure JsOk (js : Js) (ρ : Nat → Nat → Prop) : Prop where
  bin : ∀ op {a b c d}, VR ρ a b → VR ρ c d →
    (∃ v w, js.bin op a c = .ok v ∧ js.bin op b d = .ok w ∧ VR ρ v w) ∨
    ∃ v w, js.bin op a c = .error v ∧ js.bin op b d = .error w ∧ VR ρ v w
  truthy : ∀ {a b}, VR ρ a b → js.truthy a = js.truthy b

/-! ### What the code of a function reads itself -/

/-- What one step of a function gets or names: the result of a read, or a cell that is created or written. -/
inductive Item where
  | got (o : Out)
  | cell (c : Nat)

def itemOf : Ev → List Item
  | .gt _ v => [.got (.val v)]
  | .rd _ o => [.got o]
  | .miss _ false => [.got (.exc .host)]
  | .miss c true | .wr c _ | .asg c _ | .new c _ => [.cell c]
  | _ => []

/-- How many functions of deriveds were called and have not completed in a part of a trace. -/
def depth : List Ev → Nat
  | [] => 0
  | .beg _ :: t => depth t + 1
  | .fin _ _ :: t => depth t - 1
  | _ :: t => depth t

/-- The items of a part of a trace, the newest first, without those of the functions of the
  deriveds that were called in it: what the code reads itself (a read of a derived is one item, its result). -/
def direct : List Ev → List Item
  | [] => []
  | e :: t => (if depth t = 0 then itemOf e else []) ++ direct t

/-- A part of a trace in which the calls of functions of deriveds that start also end. -/
def Bal (L : List Ev) : Prop :=
  ∀ t, depth (L ++ t) = depth t ∧ direct (L ++ t) = (if depth t = 0 then direct L else []) ++ direct t

theorem Bal.nil : Bal [] := fun t => ⟨rfl, by simp [direct]⟩

theorem Bal.append {L1 L2 : List Ev} (h1 : Bal L1) (h2 : Bal L2) : Bal (L2 ++ L1) := by
  intro t
  obtain ⟨a1, b1⟩ := h1 t
  obtain ⟨a2, b2⟩ := h2 (L1 ++ t)
  have b3 := (h2 L1).2
  have a4 : depth L1 = 0 := by simpa [depth] using (h1 []).1
  rw [List.append_assoc]
  refine ⟨a2.trans a1, ?_⟩
  rw [b2, b1, b3, a1, a4]
  split <;> simp

theorem Bal.direct {L1 L2 : List Ev} (h1 : Bal L1) (h2 : Bal L2) :
    direct (L2 ++ L1) = Pkg05DerivedEffects09.direct L2 ++ Pkg05DerivedEffects09.direct L1 := by
  have a4 : depth L1 = 0 := by simpa [depth] using (h1 []).1
  simpa [a4] using (h2 L1).2

theorem Bal.one (e : Ev) (hb : ∀ d, e ≠ .beg d) (hf : ∀ d o, e ≠ .fin d o) : Bal [e] := by
  intro t
  have : ∀ t, depth (e :: t) = depth t := by
    intro t; cases e <;> first | rfl | exact absurd rfl (hb _) | exact absurd rfl (hf _ _)
  exact ⟨this t, by simp [Pkg05DerivedEffects09.direct, depth]⟩

/-- A read that calls the function of the derived is one item. -/
theorem bal_read (c : Nat) (o : Out) {L : List Ev} (h : Bal L) :
    Bal (.rd c o :: .fin c o :: (L ++ [.beg c, .req c])) ∧
      Pkg05DerivedEffects09.direct (.rd c o :: .fin c o :: (L ++ [.beg c, .req c])) = [.got o] := by
  have key : ∀ t, Pkg05DerivedEffects09.direct (.rd c o :: .fin c o :: (L ++ .beg c :: .req c :: t)) =
      (if depth t = 0 then [.got o] else []) ++ Pkg05DerivedEffects09.direct t := by
    intro t
    obtain ⟨a, b⟩ := h (.beg c :: .req c :: t)
    have a' : depth (L ++ .beg c :: .req c :: t) = depth t + 1 := a
    have b0 : direct (.beg c :: .req c :: t) = direct t := by
      show (if depth t = 0 then ([] : List Item) else []) ++ ((if depth t = 0 then [] else []) ++ direct t) = direct t
      generalize depth t = k
      cases k <;> rfl
    have b' : direct (L ++ .beg c :: .req c :: t) = direct t := by
      rw [b, b0, ite_eq_right (by simp [depth])]; rfl
    show (if depth (L ++ .beg c :: .req c :: t) - 1 = 0 then [.got o] else []) ++
      ((if depth (L ++ .beg c :: .req c :: t) = 0 then [] else []) ++ direct (L ++ .beg c :: .req c :: t)) = _
    rw [a', b']
    generalize depth t = k
    cases k <;> rfl
  constructor
  · intro t
    refine ⟨?_, ?_⟩
    · have := (h (.beg c :: .req c :: t)).1
      simp only [List.cons_append, List.append_assoc, List.nil_append, depth, this]
      omega
    · have k0 := key []
      have := key t
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [this, k0]
      simp [Pkg05DerivedEffects09.direct, depth]
  · simpa [Pkg05DerivedEffects09.direct, depth] using key []

/-- The new part of the trace is balanced. -/
def Adds (s s' : St) : Prop := ∃ L, s'.tr = L ++ s.tr ∧ Bal L

theorem Adds.refl (s : St) : Adds s s := ⟨[], rfl, .nil⟩

theorem Adds.trans {a b c : St} (h1 : Adds a b) (h2 : Adds b c) : Adds a c := by
  obtain ⟨L1, e1, b1⟩ := h1
  obtain ⟨L2, e2, b2⟩ := h2
  exact ⟨L2 ++ L1, by rw [e2, e1, List.append_assoc], b1.append b2⟩

theorem Adds.one {s s' : St} (e : Ev) (h : s'.tr = e :: s.tr) (hb : ∀ d, e ≠ .beg d) (hf : ∀ d o, e ≠ .fin d o) :
    Adds s s' := ⟨[e], h, .one e hb hf⟩

theorem Adds.andThen {s : St} {x : Out × St} {k : Val → St → Out × St} (h : Adds s x.2)
    (hk : ∀ v s', Adds s' (k v s').2) : Adds s (Pkg05DerivedEffects09.andThen x k).2 := by
  obtain ⟨o, s1⟩ := x
  cases o with
  | val v => exact h.trans (hk v s1)
  | exc v => exact h
  | oom => exact h

def EvAdds (ev : Ev') : Prop := ∀ r env e s, Adds s (ev r env e s).2

theorem callV_adds {P : Prog} {ev : Ev'} (hv : EvAdds ev) (r : Bool) (f a : Val) (s : St) :
    Adds s (callV P ev r f a s).2 := by
  unfold callV
  split
  · split
    · exact hv _ _ _ _
    · exact .refl s
  · exact .refl s
  · exact .refl s

/-- A read of a cell adds one item, its result. -/
theorem readC_adds {P : Prog} {ev : Ev'} (hv : EvAdds ev) (r : Bool) (c : Nat) (s : St) :
    ∃ L, (readC P ev r c s).2.tr = L ++ s.tr ∧ Bal L ∧ direct L = [.got (readC P ev r c s).1] := by
  have two : ∀ o, Bal [.rd c o, .req c] ∧ direct [.rd c o, .req c] = [.got o] := fun o =>
    ⟨(Bal.one (.req c) (by simp) (by simp)).append (.one (.rd c o) (by simp) (by simp)), by simp [direct, depth, itemOf]⟩
  unfold readC
  split
  · exact ⟨[.miss c false], rfl, .one _ (by simp) (by simp), by simp [direct, depth, itemOf]⟩
  · exact ⟨[.gt c _], rfl, .one _ (by simp) (by simp), by simp [direct, depth, itemOf]⟩
  · rename_i f i b a k _
    dsimp only
    split
    · exact ⟨[.rd c _, .req c], rfl, two _⟩
    · split
      · exact ⟨[.rd c _, .req c], rfl, two _⟩
      · split
        · exact ⟨[.rd c _, .req c], rfl, two _⟩
        · obtain ⟨L, e, hb⟩ := callV_adds (P := P) hv r f .undef
            (((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c))
          generalize callV P ev r f .undef (((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c)) = x at e
          obtain ⟨o, s3⟩ := x
          refine ⟨.rd c o :: .fin c o :: (L ++ [.beg c, .req c]), ?_, bal_read c o hb⟩
          dsimp only at e ⊢
          split <;> simp [St.emit, St.put, e]

theorem readB_adds {P : Prog} {ev : Ev'} (hv : EvAdds ev) (r : Bool) (b : Option Bind) (s : St) :
    Adds s (readB P ev r b s).2 := by
  unfold readB
  split
  · obtain ⟨L, e, hb, _⟩ := readC_adds (P := P) hv r _ s; exact ⟨L, e, hb⟩
  · exact .refl s
  · exact .refl s

theorem writeB_adds (b : Option Bind) (v : Val) (s : St) : Adds s (writeB b v s).2 := by
  unfold writeB
  split
  · split
    · exact .one _ rfl (by simp) (by simp)
    · exact .one _ rfl (by simp) (by simp)
    · exact .one _ rfl (by simp) (by simp)
  · exact .refl s

theorem eval_adds (P : Prog) : ∀ n, EvAdds (eval P n) := by
  intro n
  induction n with
  | zero => intro r env e s; exact .refl s
  | succ n hv =>
    intro r env e s
    cases e with
    | var x => exact readB_adds hv _ _ _
    | set x e => exact .andThen (hv _ _ _ _) fun v s => writeB_adds _ _ _
    | fld e f => exact .andThen (hv _ _ _ _) fun v s => readB_adds hv _ _ _
    | setFld e f v => exact .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => writeB_adds _ _ _
    | bin op a b =>
      refine .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => ?_
      split <;> exact .refl s
    | cond c a b => exact .andThen (hv _ _ _ _) fun v s => hv _ _ _ _
    | call f a => exact .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => callV_adds hv _ _ _ _
    | comp f a => exact .andThen (hv _ _ _ _) fun _ _ => .andThen (hv _ _ _ _) fun v s => callV_adds hv _ _ _ _
    | seq a b => exact .andThen (hv _ _ _ _) fun v s => hv _ _ _ _
    | letc x e b => exact .andThen (hv _ _ _ _) fun v s => hv _ _ _ _
    | letv x e b =>
      exact .andThen (hv _ _ _ _) fun v s =>
        (Adds.one (s' := s.alloc (.plain v) (.wr s.next v)) _ rfl (by simp) (by simp)).trans (hv _ _ _ _)
    | letd x e b =>
      exact .andThen (hv _ _ _ _) fun v s =>
        (Adds.one (s' := s.alloc (.der v r false none none) (.new s.next r)) _ rfl (by simp) (by simp)).trans
          (hv _ _ _ _)
    | throw e => exact .andThen (hv _ _ _ _) fun v s => .refl s
    | tryc a x b =>
      have := hv r env a s
      dsimp only [eval, step]
      generalize eval P n r env a s = y at this
      obtain ⟨o, s1⟩ := y
      cases o with
      | exc v => exact this.trans (hv _ _ _ _)
      | val v => exact this
      | oom => exact this
    | log e => exact .andThen (hv _ _ _ _) fun v s => .one _ rfl (by simp) (by simp)
    | text e => exact .andThen (hv _ _ _ _) fun v s => .one _ rfl (by simp) (by simp)
    | _ => exact .refl s

/-! ### Two runs that read the same values -/

def IR (ρ : Nat → Nat → Prop) : Item → Item → Prop
  | .got o, .got o' => OR ρ o o'
  | .cell c, .cell d => ρ c d
  | _, _ => False

/-- The items of two runs (the newest first) are the same, as far as both go: the first with the first, the
  second with the second, and so on. -/
def Same (ρ : Nat → Nat → Prop) (A B : List Item) : Prop :=
  ∀ (i : Nat) a b, A.reverse[i]? = some a → B.reverse[i]? = some b → IR ρ a b

theorem Same.older {ρ : Nat → Nat → Prop} {A1 A2 B1 B2 : List Item} (h : Same ρ (A2 ++ A1) (B2 ++ B1)) :
    Same ρ A1 B1 := by
  intro i a b ha hb
  refine h i a b ?_ ?_
  · rw [List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha
  · rw [List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb

theorem Same.newer {ρ : Nat → Nat → Prop} {A1 A2 B1 B2 : List Item} (h : Same ρ (A2 ++ A1) (B2 ++ B1))
    (hl : A1.length = B1.length) : Same ρ A2 B2 := by
  intro i a b ha hb
  refine h (A1.length + i) a b ?_ ?_
  · rw [List.reverse_append, List.getElem?_append_right (by simp)]; simpa using ha
  · rw [List.reverse_append, List.getElem?_append_right (by simp [hl])]; simpa [hl] using hb

/-- Two runs, from `s` to `x` and from `t` to `y`: if they read the same values, they complete in the same way and
  have the same number of items (or a step bound was reached). -/
def Alike (ρ : Nat → Nat → Prop) (s t : St) (x y : Out × St) : Prop :=
  ∀ L M, x.2.tr = L ++ s.tr → y.2.tr = M ++ t.tr → Same ρ (direct L) (direct M) →
    x.1 = .oom ∨ y.1 = .oom ∨ (OR ρ x.1 y.1 ∧ (direct L).length = (direct M).length)

theorem cancel {L L' t u : List Ev} (h : u = L ++ t) (h' : u = L' ++ t) : L = L' :=
  List.append_cancel_right (h.symm.trans h')

theorem Alike.ret {ρ : Nat → Nat → Prop} {s t : St} {o o' : Out} (h : OR ρ o o') : Alike ρ s t (o, s) (o', t) := by
  intro L M hL hM _
  have hL : [] = L := by simpa using hL
  have hM : [] = M := by simpa using hM
  subst hL hM
  exact .inr (.inr ⟨h, rfl⟩)

/-- One event in both runs, with the same number of items. -/
theorem Alike.one {ρ : Nat → Nat → Prop} {s t s' t' : St} {o o' : Out} (e e' : Ev) (hs : s'.tr = e :: s.tr)
    (ht : t'.tr = e' :: t.tr) (hi : (itemOf e).length = (itemOf e').length) (h : OR ρ o o') :
    Alike ρ s t (o, s') (o', t') := by
  intro L M hL hM _
  obtain rfl : [e] = L := cancel (u := s'.tr) hs hL
  obtain rfl : [e'] = M := cancel (u := t'.tr) ht hM
  exact .inr (.inr ⟨h, by simpa [direct, depth] using hi⟩)

theorem Alike.trans {ρ : Nat → Nat → Prop} {s t s1 t1 : St} {o1 o1' : Out} {x y : Out × St}
    (as : Adds s s1) (at' : Adds t t1) (ax : Adds s1 x.2) (ay : Adds t1 y.2)
    (h1 : Alike ρ s t (o1, s1) (o1', t1)) (ho : o1 ≠ .oom) (ho' : o1' ≠ .oom)
    (h2 : OR ρ o1 o1' → Alike ρ s1 t1 x y) : Alike ρ s t x y := by
  intro L M hL hM hS
  obtain ⟨L1, e1, b1⟩ := as
  obtain ⟨M1, f1, c1⟩ := at'
  obtain ⟨L2, e2, b2⟩ := ax
  obtain ⟨M2, f2, c2⟩ := ay
  obtain rfl : L = L2 ++ L1 := cancel (u := x.2.tr) hL (by rw [e2, e1, List.append_assoc])
  obtain rfl : M = M2 ++ M1 := cancel (u := y.2.tr) hM (by rw [f2, f1, List.append_assoc])
  rw [b1.direct b2, c1.direct c2] at hS
  obtain ⟨hv, hl⟩ := ((h1 L1 M1 e1 f1 hS.older).resolve_left ho).resolve_left ho'
  refine (h2 hv L2 M2 e2 f2 (hS.newer hl)).imp id (Or.imp id fun ⟨a, b⟩ => ⟨a, ?_⟩)
  rw [b1.direct b2, c1.direct c2, List.length_append, List.length_append, b, hl]

theorem Alike.andThen {ρ : Nat → Nat → Prop} {s t : St} {x y : Out × St} {k k' : Val → St → Out × St}
    (ax : Adds s x.2) (ay : Adds t y.2) (h : Alike ρ s t x y) (hk : ∀ v s', Adds s' (k v s').2)
    (hk' : ∀ v s', Adds s' (k' v s').2) (h2 : ∀ v w s' t', VR ρ v w → Alike ρ s' t' (k v s') (k' w t')) :
    Alike ρ s t (Pkg05DerivedEffects09.andThen x k) (Pkg05DerivedEffects09.andThen y k') := by
  obtain ⟨o, s1⟩ := x
  obtain ⟨o', t1⟩ := y
  cases o with
  | oom => intro L M _ _ _; exact .inl rfl
  | val v =>
    cases o' with
    | oom => intro L M _ _ _; exact .inr (.inl rfl)
    | val w => exact .trans ax ay (hk v s1) (hk' w t1) h (by simp) (by simp) fun hv => h2 v w s1 t1 hv
    | exc w => exact .trans ax ay (hk v s1) (.refl t1) h (by simp) (by simp) fun hv => hv.elim
  | exc v =>
    cases o' with
    | oom => intro L M _ _ _; exact .inr (.inl rfl)
    | val w => exact .trans ax ay (.refl s1) (hk' w t1) h (by simp) (by simp) fun hv => hv.elim
    | exc w => exact h

/-- Both runs create a cell; the names of the two cells are related. -/
theorem Alike.created {ρ : Nat → Nat → Prop} {s t s1 t1 : St} {x y : Out × St} (as : Adds s s1) (at' : Adds t t1)
    (ax : Adds s1 x.2) (ay : Adds t1 y.2) (e e' : Ev) (hs : s1.tr = e :: s.tr) (ht : t1.tr = e' :: t.tr) {c d : Nat}
    (hc : itemOf e = [.cell c]) (hd : itemOf e' = [.cell d]) (h2 : ρ c d → Alike ρ s1 t1 x y) : Alike ρ s t x y := by
  intro L M hL hM hS
  have hS' := hS
  obtain ⟨L1, e1, b1⟩ := as
  obtain ⟨M1, f1, c1⟩ := at'
  obtain ⟨L2, e2, b2⟩ := ax
  obtain ⟨M2, f2, c2⟩ := ay
  obtain rfl : L = L2 ++ L1 := cancel (u := x.2.tr) hL (by rw [e2, e1, List.append_assoc])
  obtain rfl : M = M2 ++ M1 := cancel (u := y.2.tr) hM (by rw [f2, f1, List.append_assoc])
  obtain rfl : [e] = L1 := cancel (u := s1.tr) hs e1
  obtain rfl : [e'] = M1 := cancel (u := t1.tr) ht f1
  rw [b1.direct b2, c1.direct c2] at hS'
  have hcd : ρ c d := hS'.older 0 (.cell c) (.cell d) (by simp [direct, depth, hc]) (by simp [direct, depth, hd])
  exact Alike.trans (o1 := .val .undef) (o1' := .val .undef) ⟨[e], hs, b1⟩ ⟨[e'], ht, c1⟩ ⟨L2, e2, b2⟩ ⟨M2, f2, c2⟩
    (.one e e' hs ht (by simp [hc, hd]) .undef) (by simp) (by simp) (fun _ => h2 hcd) _ _ hL hM hS

theorem lookup_rel {ρ : Nat → Nat → Prop} (x : String) : ∀ {a b : Env}, ER ρ a b →
    (lookup a x = none ∧ lookup b x = none) ∨ ∃ p q, lookup a x = some p ∧ lookup b x = some q ∧ BR ρ p q
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | _, _, .cons y (a := p) (b := q) (s := s) (t := t) hb he => by
    simp only [lookup, List.lookup]
    cases x == y with
    | true => exact .inr ⟨p, q, rfl, rfl, hb⟩
    | false => exact lookup_rel x he

theorem fieldOf_rel {ρ : Nat → Nat → Prop} (f : String) {v w : Val} (h : VR ρ v w) :
    (fieldOf v f = none ∧ fieldOf w f = none) ∨
      ∃ p q, fieldOf v f = some p ∧ fieldOf w f = some q ∧ BR ρ p q := by
  cases h with
  | obj he => exact lookup_rel f he
  | _ => exact .inl ⟨rfl, rfl⟩

theorem readB_alike {P : Prog} {ρ : Nat → Nat → Prop} {ev ev' : Ev'} (hv : EvAdds ev) (hv' : EvAdds ev') (r r' : Bool)
    {b b' : Option Bind} (h : (b = none ∧ b' = none) ∨ ∃ p q, b = some p ∧ b' = some q ∧ BR ρ p q) (s t : St) :
    Alike ρ s t (readB P ev r b s) (readB P ev' r' b' t) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨p, q, rfl, rfl, h⟩
  · exact .ret .host
  · cases h with
    | val h => exact .ret h
    | @cell c d _ =>
      intro L M hL hM hS
      obtain ⟨L', e, _, i⟩ := readC_adds (P := P) hv r c s
      obtain ⟨M', e', _, i'⟩ := readC_adds (P := P) hv' r' d t
      obtain rfl : L = L' := cancel hL e
      obtain rfl : M = M' := cancel hM e'
      rw [i, i'] at hS ⊢
      exact .inr (.inr ⟨hS 0 _ _ rfl rfl, rfl⟩)

theorem writeB_alike {ρ : Nat → Nat → Prop} {b b' : Option Bind}
    (h : (b = none ∧ b' = none) ∨ ∃ p q, b = some p ∧ b' = some q ∧ BR ρ p q) {v w : Val} (hv : VR ρ v w) (s t : St) :
    Alike ρ s t (writeB b v s) (writeB b' w t) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨p, q, rfl, rfl, h⟩
  · exact .ret .host
  · cases h with
    | val h => exact .ret .host
    | @cell c d _ =>
      have : ∀ (c : Nat) (v : Val) (s : St), ∃ e, (writeB (some (.cell c)) v s).1 = .val v ∧
          (writeB (some (.cell c)) v s).2.tr = e :: s.tr ∧ (itemOf e).length = 1 := by
        intro c v s
        unfold writeB
        dsimp only
        split
        · exact ⟨.wr c v, rfl, rfl, rfl⟩
        · exact ⟨.asg c v, rfl, rfl, rfl⟩
        · exact ⟨.miss c true, rfl, rfl, rfl⟩
      obtain ⟨e, h1, h2, h3⟩ := this c v s
      obtain ⟨e', h1', h2', h3'⟩ := this d w t
      generalize writeB (some (.cell c)) v s = x at h1 h2
      generalize writeB (some (.cell d)) w t = y at h1' h2'
      obtain ⟨o, s'⟩ := x
      obtain ⟨o', t'⟩ := y
      dsimp only at h1 h1'
      subst h1 h1'
      exact .one e e' h2 h2' (h3.trans h3'.symm) hv

/-- **The result depends only on the values read.** Two runs of the same code, at any two times, in scopes that
  are the same up to the names of cells: if the results of their reads are the same, as far as both go, they
  complete in the same way. -/
theorem eval_alike (P : Prog) (ρ : Nat → Nat → Prop) (hj : JsOk P.js ρ) : ∀ n m r r' env env' e s t,
    ER ρ env env' → Alike ρ s t (eval P n r env e s) (eval P m r' env' e t) := by
  intro n
  induction n with
  | zero => intro m r r' env env' e s t _ L M _ _ _; exact .inl rfl
  | succ n ih =>
    intro m r r' env env' e s t he
    cases m with
    | zero => intro L M _ _ _; exact .inr (.inl rfl)
    | succ m =>
      have hv := eval_adds P n
      have hw := eval_adds P m
      have hcall : ∀ r r' f g a b (s t : St), VR ρ f g → VR ρ a b →
          Alike ρ s t (callV P (eval P n) r f a s) (callV P (eval P m) r' g b t) := by
        intro r r' f g a b s t hf ha
        cases hf with
        | clo i hx =>
          unfold callV
          dsimp only
          cases P.code[i]? with
          | none => exact .ret .host
          | some e => exact ih m r r' _ _ e s t (.cons "p" (.val ha) hx)
        | noop => exact .ret .undef
        | _ => exact .ret .host
      have h1 := fun e s t => ih m r r' env env' e s t he
      cases e with
      | lit l => refine .ret ?_; cases l <;> constructor
      | noopFn => exact .ret .noop
      | fn i => exact .ret (.clo i he)
      | self => exact .ret (.obj he)
      | tracking => exact .ret (.bool false)
      | effect p e => exact .ret .undef
      | root e => exact .ret .noop
      | var x => exact readB_alike hv hw r r' (lookup_rel x he) s t
      | set x e =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => writeB_adds _ _ _) (fun _ _ => writeB_adds _ _ _)
          fun v w s t h => writeB_alike (lookup_rel x he) h s t
      | fld e f =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => readB_adds hv _ _ _) (fun _ _ => readB_adds hw _ _ _)
          fun v w s t h => readB_alike hv hw r r' (fieldOf_rel f h) s t
      | setFld e f a =>
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _)
          (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => writeB_adds _ _ _)
          (fun _ _ => .andThen (hw _ _ _ _) fun _ _ => writeB_adds _ _ _) fun v w s t h => ?_
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => writeB_adds _ _ _) (fun _ _ => writeB_adds _ _ _)
          fun a b s t h' => writeB_alike (fieldOf_rel f h) h' s t
      | bin op a b =>
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _)
          (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => ?_)
          (fun _ _ => .andThen (hw _ _ _ _) fun _ _ => ?_) fun v w s t h => ?_
        · split <;> exact .refl _
        · split <;> exact .refl _
        · refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => ?_) (fun _ _ => ?_) fun a b s t h' => ?_
          · split <;> exact .refl _
          · split <;> exact .refl _
          · rcases hj.bin op h h' with ⟨p, q, e1, e2, h3⟩ | ⟨p, q, e1, e2, h3⟩
            · rw [e1, e2]; exact .ret h3
            · rw [e1, e2]; exact .ret h3
      | cond c a b =>
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => hv _ _ _ _) (fun _ _ => hw _ _ _ _)
          fun v w s t h => ?_
        rw [hj.truthy h]
        exact h1 _ _ _
      | call f a =>
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _)
          (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => callV_adds hv _ _ _ _)
          (fun _ _ => .andThen (hw _ _ _ _) fun _ _ => callV_adds hw _ _ _ _) fun v w s t h => ?_
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => callV_adds hv _ _ _ _)
          (fun _ _ => callV_adds hw _ _ _ _) fun a b s t h' => hcall _ _ _ _ _ _ s t h h'
      | comp f a =>
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _)
          (fun _ _ => .andThen (hv _ _ _ _) fun _ _ => callV_adds hv _ _ _ _)
          (fun _ _ => .andThen (hw _ _ _ _) fun _ _ => callV_adds hw _ _ _ _) fun v w s t h => ?_
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => callV_adds hv _ _ _ _)
          (fun _ _ => callV_adds hw _ _ _ _) fun a b s t h' => hcall _ _ _ _ _ _ s t h h'
      | seq a b =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => hv _ _ _ _) (fun _ _ => hw _ _ _ _)
          fun v w s t _ => h1 _ _ _
      | letc x a b =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => hv _ _ _ _) (fun _ _ => hw _ _ _ _)
          fun v w s t h => ih m r r' _ _ b s t (.cons x (.val h) he)
      | letv x a b =>
        have ha : ∀ v (s : St), Adds s (s.alloc (.plain v) (.wr s.next v)) :=
          fun v s => .one _ rfl (by simp) (by simp)
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun v s => (ha v s).trans (hv _ _ _ _))
          (fun v s => (ha v s).trans (hw _ _ _ _)) fun v w s t h => ?_
        exact .created (ha v s) (ha w t) (hv _ _ _ _) (hw _ _ _ _) _ _ rfl rfl rfl rfl fun hc =>
          ih m r r' _ _ b _ _ (.cons x (.cell hc) he)
      | letd x a b =>
        have ha : ∀ r v (s : St), Adds s (s.alloc (.der v r false none none) (.new s.next r)) :=
          fun r v s => .one _ rfl (by simp) (by simp)
        refine .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun v s => (ha r v s).trans (hv _ _ _ _))
          (fun v s => (ha r' v s).trans (hw _ _ _ _)) fun v w s t h => ?_
        exact .created (ha r v s) (ha r' w t) (hv _ _ _ _) (hw _ _ _ _) _ _ rfl rfl rfl rfl fun hc =>
          ih m r r' _ _ b _ _ (.cons x (.cell hc) he)
      | throw e =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => .refl _) (fun _ _ => .refl _)
          fun v w s t h => .ret h
      | log e =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => .one _ rfl (by simp) (by simp))
          (fun _ _ => .one _ rfl (by simp) (by simp)) fun v w s t h => .one _ _ rfl rfl rfl .undef
      | text e =>
        exact .andThen (hv _ _ _ _) (hw _ _ _ _) (h1 _ _ _) (fun _ _ => .one _ rfl (by simp) (by simp))
          (fun _ _ => .one _ rfl (by simp) (by simp)) fun v w s t h => .one _ _ rfl rfl rfl .undef
      | tryc a x b =>
        have a1 := hv r env a s
        have a2 := hw r' env' a t
        have h2 := h1 a s t
        dsimp only [eval, step]
        generalize eval P n r env a s = y at a1 h2
        generalize eval P m r' env' a t = z at a2 h2
        obtain ⟨o, s1⟩ := y
        obtain ⟨o', t1⟩ := z
        cases o with
        | oom => intro L M _ _ _; exact .inl rfl
        | val v =>
          cases o' with
          | oom => intro L M _ _ _; exact .inr (.inl rfl)
          | val w => exact h2
          | exc w => exact .trans a1 a2 (.refl s1) (hw _ _ _ _) h2 (by simp) (by simp) fun h => h.elim
        | exc v =>
          cases o' with
          | oom => intro L M _ _ _; exact .inr (.inl rfl)
          | val w => exact .trans a1 a2 (hv _ _ _ _) (.refl t1) h2 (by simp) (by simp) fun h => h.elim
          | exc w =>
            exact .trans a1 a2 (hv _ _ _ _) (hw _ _ _ _) h2 (by simp) (by simp) fun h =>
              ih m r r' _ _ b s1 t1 (.cons x (.val h) he)

/-! ### Reads of a derived -/

/-- The state in which a read of derived `c` calls its function `f`. -/
def started (c : Nat) (f : Val) (i : Bool) (s : St) : St :=
  ((s.emit (.req c)).put c (.der f i true none none)).emit (.beg c)

theorem read_is_call (P : Prog) (n : Nat) (r : Bool) (env : Env) (x : String) (c : Nat) (f : Val) (i : Bool) (s : St)
    (hx : lookup env x = some (.cell c)) (hc : s.heap c = some (.der f i false none none)) :
    (eval P (n + 1) r env (.var x) s).1 = (callV P (eval P n) r f .undef (started c f i s)).1 := by
  simp [eval, step, hx, readB, readC, hc, started]

/-- **An exception comes again** (derived.server.error), for every function of a derived: it may declare variables,
  create objects and deriveds, call functions, and write state. Take two states, a first and a later one, in which the
  derived has the function `f`, no assigned value and no kept result (if it has a kept exception, `known_exception` says that the
  read throws it). A read in the first state throws `v`. If in the later state the function reads the same
  values, one after the other (the items `direct` of the two calls; a read of another derived is one item, its result),
  the read throws the same value as well.
  Values are compared up to the names `ρ` of the cells that the two calls create. (`.oom` is the step bound of the
  evaluator.) -/
theorem error_again (P : Prog) (ρ : Nat → Nat → Prop) (hj : JsOk P.js ρ) (n m : Nat) (r r' : Bool) (env env' : Env)
    (x x' : String) (c : Nat) (f : Val) (i : Bool) (s t : St) (v : Val) (hf : VR ρ f f)
    (hx : lookup env x = some (.cell c)) (hc : s.heap c = some (.der f i false none none))
    (hx' : lookup env' x' = some (.cell c)) (hc' : t.heap c = some (.der f i false none none))
    (hthrow : (eval P (n + 1) r env (.var x) s).1 = .exc v)
    (hsame : ∀ L M, (callV P (eval P n) r f .undef (started c f i s)).2.tr = L ++ (started c f i s).tr →
      (callV P (eval P m) r' f .undef (started c f i t)).2.tr = M ++ (started c f i t).tr →
      Same ρ (direct L) (direct M)) :
    (∃ w, (eval P (m + 1) r' env' (.var x') t).1 = .exc w ∧ VR ρ v w) ∨
      (eval P (m + 1) r' env' (.var x') t).1 = .oom := by
  rw [read_is_call P n r env x c f i s hx hc] at hthrow
  rw [read_is_call P m r' env' x' c f i t hx' hc']
  obtain ⟨L, e, _⟩ := callV_adds (P := P) (eval_adds P n) r f .undef (started c f i s)
  obtain ⟨M, e', _⟩ := callV_adds (P := P) (eval_adds P m) r' f .undef (started c f i t)
  have hS := hsame L M e e'
  have key : Alike ρ (started c f i s) (started c f i t) (callV P (eval P n) r f .undef (started c f i s))
      (callV P (eval P m) r' f .undef (started c f i t)) := by
    cases hf with
    | clo j hx =>
      unfold callV
      dsimp only
      cases P.code[j]? with
      | none => exact .ret .host
      | some e => exact eval_alike P ρ hj n m r r' _ _ e _ _ (.cons "p" (.val .undef) hx)
    | noop => exact .ret .undef
    | _ => exact .ret .host
  rcases key L M e e' hS with h | h | ⟨h, _⟩
  · rw [hthrow] at h; cases h
  · exact .inr h
  · rw [hthrow] at h
    generalize (callV P (eval P m) r' f .undef (started c f i t)).1 = o at h
    cases o with
    | val w => exact h.elim
    | exc w => exact .inl ⟨w, rfl, h⟩
    | oom => exact .inr rfl

/-- A derived created during a render that kept an exception (an implementation may do so) throws it at every
  read, whatever its function does (derived.server.error). -/
theorem known_exception (P : Prog) (n : Nat) (r : Bool) (env : Env) (x : String) (c : Nat) (f : Val) (i b : Bool)
    (s : St) (v : Val) (hx : lookup env x = some (.cell c))
    (hc : s.heap c = some (.der f i b none (some (.exc v)))) :
    (eval P (n + 1) r env (.var x) s).1 = .exc v := by
  simp [eval, step, hx, readB, readC, hc]

end SvelteSSR.Pkg05DerivedEffects09
