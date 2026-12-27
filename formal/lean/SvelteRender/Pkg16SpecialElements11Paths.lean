/-
  Annex D.6 (SvelteRender), work package 16-special-elements-11: the way of an exception from the node that threw it to
  the boundary that takes it.

  * `Cr e c ds S ev s T`: the creation of `c` reaches the creation of the node `T`, inside elements, blocks, components
    and boundaries of `c`, and none of these boundaries catches the exception `e`.
  * `Wk p e i ds S s T`: the same for a walk over the instance `i`.
  * `Cr.fails`, `Wk.fails`: then an exception `e` of `T` is the result of the creation, or of the walk.
  * `Cr.up`, `Wk.up`: the boundaries on the way of `up x` are the enclosing ones, and none of them is able.
-/
import SvelteRender.Pkg16SpecialElements11Log

namespace SvelteRender.Pkg16SpecialElements11

variable {V X : Type}

/-- The creation of a node: the node, its scope, the boundaries around it, the parameter of the failed snippet around it,
    and the state before it. -/
structure At (V X : Type) where
  node : Cm V X
  ds : List (D V X)
  S : List (B V)
  ev : Option X
  st : St V X

/-- A walk that comes to a node: its instance, scope, the boundaries around it and the state before it. -/
structure In (V X : Type) where
  node : Inst V X
  ds : List (D V X)
  S : List (B V)
  st : St V X

variable [Vals V] (cfg : Cfg V X) (env : Env V)

mutual
/-- The creation of a node reaches the creation of `T` in it, through boundaries that do not catch `e`. -/
inductive Cr (e : Exn X) : Cm V X → List (D V X) → List (B V) → Option X → St V X → At V X → Prop where
  | here {c ds S ev s} : Cr e c ds S ev s ⟨c, ds, S, ev, s⟩
  | elem {t on cs ds S ev s T} : CrL e cs ds S ev { s with nid := s.nid + 1 } T → Cr e (.elem t on cs) ds S ev s T
  | ife {f a b ds S ev s s1 v seen T} : runR env .block ds S f s = (s1, .ok (v, seen)) →
      CrL e (if cfg.truthy v then a else b) ds S ev s1 T → Cr e (.ife f a b) ds S ev s T
  | comp {dl cs ds S ev s s1 its ds1 T} : mkS env S dl ds s = (s1, .ok (its, ds1)) → CrL e cs ds1 S ev s1 T →
      Cr e (.comp dl cs) ds S ev s T
  | bnd {o f ftbl pu pt cs ds S ev s T} : catches env ⟨s.nb, o, f⟩ S.length e = none →
      CrL e cs ds (⟨s.nb, o, f⟩ :: S) ev { s with nb := s.nb + 1 } T → Cr e (.bnd o f ftbl pu pt cs) ds S ev s T
/-- For a fragment: the nodes before the one with `T` have been created. -/
inductive CrL (e : Exn X) : List (Cm V X) → List (D V X) → List (B V) → Option X → St V X → At V X → Prop where
  | mk {pre c post ds S ev s s1 is T} : mkL cfg env pre ds S ev s = (s1, .ok is) → Cr e c ds S ev s1 T →
      CrL e (pre ++ c :: post) ds S ev s T
end

theorem mkL_split {pre post : List (Cm V X)} {c : Cm V X} {ds : List (D V X)} {S : List (B V)} {ev : Option X} {s s1 s2 : St V X}
    {is : List (Inst V X)} {e : Exn X} (h : mkL cfg env pre ds S ev s = (s1, .ok is)) (h' : mkN cfg env c ds S ev s1 = (s2, .error e)) :
    mkL cfg env (pre ++ c :: post) ds S ev s = (s2, .error e) := by
  induction pre generalizing s is with
  | nil =>
    simp only [mkL, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp only [List.nil_append, mkL, h']
  | cons p pre ih =>
    simp only [mkL] at h
    simp only [List.cons_append, mkL]
    split at h
    · split at h
      · rename_i h1
        simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨rfl, _⟩ := h
        rw [ih h1]
      · simp at h
    · simp at h

/-- A boundary whose content is created with an exception that the boundary does not catch, or does. -/
theorem mkN_bnd_error {o f : Env V → PV} {ftbl : List (Cm V X)} {pu : Env V → PV} {pt cs : List (Cm V X)} {ds : List (D V X)}
    {S : List (B V)} {ev : Option X} {s s1 : St V X} {e : Exn X}
    (h : mkL cfg env cs ds (⟨s.nb, o, f⟩ :: S) ev { s with nb := s.nb + 1 } = (s1, .error e)) :
    mkN cfg env (.bnd o f ftbl pu pt cs) ds S ev s =
      match catches env ⟨s.nb, o, f⟩ S.length e with
      | some x => (s1.take ⟨s.nb, o, f⟩ x, .ok (.bnd ⟨s.nb, o, f⟩ ftbl (.hold x (f env)) [] []))
      | none => (s1, .error e) := by
  simp only [mkN, h, mkB]
  cases catches env ⟨s.nb, o, f⟩ S.length e <;> rfl

mutual
/-- An exception of a node inside is the result of the creation, if no boundary on the way catches it. -/
theorem Cr.fails {e : Exn X} {s1 : St V X} : ∀ {c : Cm V X} {ds : List (D V X)} {S : List (B V)} {ev : Option X} {s : St V X} {T : At V X},
    Cr cfg env e c ds S ev s T → mkN cfg env T.node T.ds T.S T.ev T.st = (s1, .error e) → mkN cfg env c ds S ev s = (s1, .error e)
  | _, _, _, _, _, _, .here, h => h
  | _, _, _, _, _, _, .elem h1, h => by simp only [mkN, h1.fails h]
  | _, _, _, _, _, _, .ife (v := v) h0 h1, h => by
    have h2 := h1.fails h
    simp only [mkN, h0]
    cases hv : cfg.truthy v <;> simp only [hv, Bool.false_eq_true, ite_true, ite_false] at h2 ⊢ <;> rw [h2]
  | _, _, _, _, _, _, .comp h0 h1, h => by simp only [mkN, h0, h1.fails h]
  | _, _, _, _, _, _, .bnd h0 h1, h => by rw [mkN_bnd_error cfg env (h1.fails h), h0]
theorem CrL.fails {e : Exn X} {s1 : St V X} : ∀ {cs : List (Cm V X)} {ds : List (D V X)} {S : List (B V)} {ev : Option X} {s : St V X}
    {T : At V X}, CrL cfg env e cs ds S ev s T → mkN cfg env T.node T.ds T.S T.ev T.st = (s1, .error e) →
    mkL cfg env cs ds S ev s = (s1, .error e)
  | _, _, _, _, _, _, .mk h0 h1, h => mkL_split cfg env h0 (h1.fails h)
end

omit [Vals V] in
theorem catches_up {b : B V} {n : Nat} {x : X} (h : catches env b n (.up x) = none) : b.able env = false := by
  simp only [catches] at h
  split at h <;> simp_all

variable {cfg env}

mutual
/-- The boundaries that `up x` passes are those around the node, and none of them is able to handle errors. -/
theorem Cr.up {x : X} : ∀ {c : Cm V X} {ds : List (D V X)} {S : List (B V)} {ev : Option X} {s : St V X} {T : At V X},
    Cr cfg env (.up x) c ds S ev s T → ∃ inner, T.S = inner ++ S ∧ ∀ b ∈ inner, b.able env = false
  | _, _, _, _, _, _, .here => ⟨[], rfl, by simp⟩
  | _, _, _, _, _, _, .elem h => h.up
  | _, _, _, _, _, _, .ife _ h => h.up
  | _, _, _, _, _, _, .comp _ h => h.up
  | _, _, _, _, _, _, .bnd h0 h => by
    obtain ⟨inner, h1, h2⟩ := h.up
    refine ⟨inner ++ [_], by rw [h1, List.append_assoc]; rfl, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h2 b hb
    · rw [List.mem_singleton.mp hb]; exact catches_up env h0
theorem CrL.up {x : X} : ∀ {cs : List (Cm V X)} {ds : List (D V X)} {S : List (B V)} {ev : Option X} {s : St V X} {T : At V X},
    CrL cfg env (.up x) cs ds S ev s T → ∃ inner, T.S = inner ++ S ∧ ∀ b ∈ inner, b.able env = false
  | _, _, _, _, _, _, .mk _ h => h.up
end

variable (cfg env)

/-! ## Walks -/

mutual
/-- A walk of phase `p` over an instance reaches the node `T` in it, through boundaries that do not catch `e`. The boundary
    of a pending snippet is not among the boundaries around the nodes of the snippet. -/
inductive Wk (p : Phase) (e : Exn X) : Inst V X → List (D V X) → List (B V) → St V X → In V X → Prop where
  | here {i ds S s} : Wk p e i ds S s ⟨i, ds, S, s⟩
  | elem {id t on ks ds S s s1 T} : handlerAt env p id on ds s = (s1, none) → WkL p e ks ds S s1 T →
      Wk p e (.elem id t on ks) ds S s T
  | ife {f seen c a b ev ks ds S s s1 o T} :
      (if p = .render then react env .block ds S f (some seen) s else (s, .ok none)) = (s1, .ok o) →
      (∀ v seen', o = some (v, seen') → cfg.truthy v = c) → WkL p e ks ds S s1 T → Wk p e (.ife f seen c a b ev ks) ds S s T
  | effects {its ks ds S s T} : p = .effects → WkL p e ks (scopeOf S its ds) S s T → Wk p e (.comp its ks) ds S s T
  | comp {its its' ks ds S s s1 T} : p ≠ .effects → stepS env p S its ds s = (its', s1, none) →
      WkL p e ks (scopeOf S its ds) S s1 T → Wk p e (.comp its ks) ds S s T
  | content {b ftbl main alt ds S s T} : catches env b S.length e = none → WkL p e main ds (b :: S) s T →
      Wk p e (.bnd b ftbl .content main alt) ds S s T
  | failed {b ftbl x main alt ds S s T} : catches env b S.length e = none → WkL p e alt ds (b :: S) s T →
      Wk p e (.bnd b ftbl (.failed x) main alt) ds S s T
  | hidden {b ftbl main alt ds S s T} : p ≠ .effects → catches env b S.length e = none → WkL p e main ds (b :: S) s T →
      Wk p e (.bnd b ftbl .pending main alt) ds S s T
  | pending {b ftbl main main' alt ds S s s1 T} :
      (if p = .effects then (main, s, none) else stepL cfg env p main ds (b :: S) s) = (main', s1, none) → WkL p e alt ds S s1 T →
      Wk p e (.bnd b ftbl .pending main alt) ds S s T
/-- For a fragment: the walk over the nodes before the one with `T` was completed. -/
inductive WkL (p : Phase) (e : Exn X) : List (Inst V X) → List (D V X) → List (B V) → St V X → In V X → Prop where
  | mk {pre pre' i post ds S s s1 T} : stepL cfg env p pre ds S s = (pre', s1, none) → Wk p e i ds S s1 T →
      WkL p e (pre ++ i :: post) ds S s T
end

/-- The walk over the instance of a node ends with the exception `e` in the state `s'`. -/
def Fails (p : Phase) (e : Exn X) (T : In V X) (s' : St V X) : Prop := ∃ i', stepN cfg env p T.node T.ds T.S T.st = (i', s', some e)

theorem stepL_split {p : Phase} {pre pre' post : List (Inst V X)} {i i' : Inst V X} {ds : List (D V X)} {S : List (B V)} {s s1 s2 : St V X}
    {e : Exn X} (h : stepL cfg env p pre ds S s = (pre', s1, none)) (h' : stepN cfg env p i ds S s1 = (i', s2, some e)) :
    stepL cfg env p (pre ++ i :: post) ds S s = (pre' ++ i' :: post, s2, some e) := by
  induction pre generalizing s pre' with
  | nil =>
    simp only [stepL, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    simp only [List.nil_append, stepL, h']
  | cons q pre ih =>
    simp only [stepL] at h
    simp only [List.cons_append, stepL]
    split at h
    · simp at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [ih (Prod.ext rfl h2)]
      rfl

mutual
/-- An exception of a node inside is the result of the walk, if no boundary on the way catches it. -/
theorem Wk.fails {p : Phase} {e : Exn X} {s' : St V X} : ∀ {i : Inst V X} {ds : List (D V X)} {S : List (B V)} {s : St V X} {T : In V X},
    Wk cfg env p e i ds S s T → Fails cfg env p e T s' → Fails cfg env p e ⟨i, ds, S, s⟩ s'
  | _, _, _, _, _, .here, h => h
  | _, _, _, _, _, .elem h0 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h0, h2]; rfl⟩
  | _, _, _, _, _, .ife (o := o) h0 h3 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    cases o with
    | none => exact ⟨_, by simp only [stepN, h0, h2]; rfl⟩
    | some o => exact ⟨_, by simp only [stepN, h0, h3 o.1 o.2 rfl, ite_true, h2]; rfl⟩
  | _, _, _, _, _, .effects h0 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h0, ite_true]; rw [h0] at h2; simp only [h2]; rfl⟩
  | _, _, _, _, _, .comp h0 h3 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h0, ite_false, h3, h2]; rfl⟩
  | _, _, _, _, _, .content h0 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h2, guardB, h0]; rfl⟩
  | _, _, _, _, _, .failed h0 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h2, guardB, h0]; rfl⟩
  | _, _, _, _, _, .hidden h3 h0 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h3, ite_false, h2, guardB, h0]; rfl⟩
  | _, _, _, _, _, .pending h0 h1, h => by
    obtain ⟨ks', h2⟩ := h1.fails h
    exact ⟨_, by simp only [stepN, h0, h2]; rfl⟩
theorem WkL.fails {p : Phase} {e : Exn X} {s' : St V X} : ∀ {is : List (Inst V X)} {ds : List (D V X)} {S : List (B V)} {s : St V X} {T : In V X},
    WkL cfg env p e is ds S s T → Fails cfg env p e T s' → ∃ is', stepL cfg env p is ds S s = (is', s', some e)
  | _, _, _, _, _, .mk h0 h1, h => by
    obtain ⟨i', h2⟩ := h1.fails h
    exact ⟨_, stepL_split cfg env h0 h2⟩
end

mutual
/-- No boundary catches `out x`, so `Wk (.out x)` is the way to a node through any boundaries. An exception for a boundary around
    the walk goes this way too: every boundary inside lets it through, able or not. -/
theorem Wk.route {p : Phase} {x : X} {n : Nat} : ∀ {i : Inst V X} {ds : List (D V X)} {S : List (B V)} {s : St V X} {T : In V X},
    n < S.length → Wk cfg env p (.out x) i ds S s T → Wk cfg env p (.to n x) i ds S s T
  | _, _, _, _, _, _, .here => .here
  | _, _, _, _, _, hn, .elem h0 h => .elem h0 (WkL.route hn h)
  | _, _, _, _, _, hn, .ife h0 h1 h => .ife h0 h1 (WkL.route hn h)
  | _, _, _, _, _, hn, .effects h0 h => .effects h0 (WkL.route hn h)
  | _, _, _, _, _, hn, .comp h0 h1 h => .comp h0 h1 (WkL.route hn h)
  | _, _, _, _, _, hn, .content _ h => .content (ite_eq_right (by omega)) (WkL.route (Nat.lt_succ_of_lt hn) h)
  | _, _, _, _, _, hn, .failed _ h => .failed (ite_eq_right (by omega)) (WkL.route (Nat.lt_succ_of_lt hn) h)
  | _, _, _, _, _, hn, .hidden h0 _ h => .hidden h0 (ite_eq_right (by omega)) (WkL.route (Nat.lt_succ_of_lt hn) h)
  | _, _, _, _, _, hn, .pending h0 h => .pending h0 (WkL.route hn h)
theorem WkL.route {p : Phase} {x : X} {n : Nat} : ∀ {is : List (Inst V X)} {ds : List (D V X)} {S : List (B V)} {s : St V X} {T : In V X},
    n < S.length → WkL cfg env p (.out x) is ds S s T → WkL cfg env p (.to n x) is ds S s T
  | _, _, _, _, _, hn, .mk h0 h => .mk h0 (Wk.route hn h)
end

variable {cfg env}

mutual
/-- The boundaries that `up x` passes in a walk are those around the node, and none of them is able to handle errors. -/
theorem Wk.up {p : Phase} {x : X} : ∀ {i : Inst V X} {ds : List (D V X)} {S : List (B V)} {s : St V X} {T : In V X},
    Wk cfg env p (.up x) i ds S s T → ∃ inner, T.S = inner ++ S ∧ ∀ b ∈ inner, b.able env = false
  | _, _, _, _, _, .here => ⟨[], rfl, by simp⟩
  | _, _, _, _, _, .elem _ h | _, _, _, _, _, .ife _ _ h | _, _, _, _, _, .effects _ h | _, _, _, _, _, .comp _ _ h
  | _, _, _, _, _, .pending _ h => h.up
  | _, _, _, _, _, .content h0 h | _, _, _, _, _, .failed h0 h | _, _, _, _, _, .hidden _ h0 h => by
    obtain ⟨inner, h1, h2⟩ := h.up
    refine ⟨inner ++ [_], by rw [h1, List.append_assoc]; rfl, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h2 b hb
    · rw [List.mem_singleton.mp hb]; exact catches_up env h0
theorem WkL.up {p : Phase} {x : X} : ∀ {is : List (Inst V X)} {ds : List (D V X)} {S : List (B V)} {s : St V X} {T : In V X},
    WkL cfg env p (.up x) is ds S s T → ∃ inner, T.S = inner ++ S ∧ ∀ b ∈ inner, b.able env = false
  | _, _, _, _, _, .mk _ h => h.up
end

end SvelteRender.Pkg16SpecialElements11
