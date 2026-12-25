/-
  Annex D.6 (SvelteRender): what BindingInitialization of a pattern gives to each identifier.

  * `parts`: every identifier has the part of the value at its path in the pattern (`Pat.paths`,
    `follow`), a default value applies to an undefined part and sees the identifiers declared before
    it, and a rest element collects what the other properties or elements leave
    (each.context-pattern, await.value-pattern).
  * `restObj_get`, `restObj_order`, `dropV_get`: the contents of rest elements.
  * `tdz`, `tdz_property`, `tdz_direct`: an evaluated default value that refers to a later identifier throws a
    ReferenceError; one that is not evaluated has no effect (each.context-pattern.tdz).
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg09ControlFlow06Binding

namespace SvelteRender.Pkg09ControlFlow06

set_option linter.unusedSectionVars false

open SvelteCore
open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)

/-! ## Paths -/

/-- A step from a value to a part of it (each.context-pattern). `n` is the number of identifiers of
    the pattern that are declared before the step, which its expression can refer to:

* `prop n k`: the property with the key `k`;
* `rest ks`: the object of a rest element, without the properties `ks` that precede it;
* `elem i`: value number `i` of the iterator; `elems i`: the array of the values from `i` on;
* `dflt n e`: the value itself, or that of `e` when it is undefined. -/
inductive Step where
  | prop (n : Nat) (k : Key)
  | rest (ks : List (Nat × Key))
  | elem (i : Nat)
  | elems (i : Nat)
  | dflt (n : Nat) (e : TE)

mutual
/-- The identifiers that a pattern declares, in order, each with the path from the value of the whole
    pattern to its part; `π` is the path to this pattern and `n` the number of identifiers declared
    before it (each.context-pattern). -/
def Pat.paths : Pat → List Step → Nat → List (String × List Step)
  | .id x, π, _ => [(x, π)]
  | .obj ps, π, n => ps.paths π [] n
  | .arr es, π, n => es.paths π 0 n
  | .dflt p e, π, n => p.paths (π ++ [.dflt n e]) n
/-- The paths of the properties of an object pattern (each.context-pattern). -/
def Props.paths : Props → List Step → List (Nat × Key) → Nat → List (String × List Step)
  | .nil, _, _, _ => []
  | .rest x, π, ks, _ => [(x, π ++ [.rest ks])]
  | .cons k p ps, π, ks, n =>
    p.paths (π ++ [.prop n k]) n ++ ps.paths π (ks ++ [(n, k)]) (n + p.names.length)
/-- The paths of the elements of an array pattern (each.context-pattern). -/
def Elems.paths : Elems → List Step → Nat → Nat → List (String × List Step)
  | .nil, _, _, _ => []
  | .rest p, π, i, n => p.paths (π ++ [.elems i]) n
  | .hole es, π, i, n => es.paths π (i + 1) n
  | .cons p es, π, i, n => p.paths (π ++ [.elem i]) n ++ es.paths π (i + 1) (n + p.names.length)
end

section follow
variable (A : Answers) (all : List String) (E : Env)

/-- The keys of the properties that precede a rest element (ECMA-262 14.3.3.1). -/
def keysOf : List (Nat × Key) → Except Val (List PKey)
  | [] => .ok []
  | (n, k) :: ks => (out A (keyP (lookE all (E.take n)) k)).bind fun k' =>
    (keysOf ks).map (k' :: ·)

/-- The part of `v` that one step leads to; `E` has the values of the identifiers of the pattern in
    the order of their declarations, and an expression in the step sees the first `n` of them
    (each.context-pattern, each.context-pattern.tdz). -/
def Step.apply : Step → Val → Except Val Val
  | .prop n k, v => (out A (keyP (lookE all (E.take n)) k)).bind fun k' => out A (getP v k')
  | .rest ks, v => (keysOf A all E ks).bind fun ks' => (out A (ownP v)).map fun c => restObj c ks'
  | .elem i, v => (out A (listP v)).map fun l => propOf l (.idx i)
  | .elems i, v => (out A (listP v)).map fun l => dropV l i
  | .dflt n e, .undef => out A (evalE (lookE all (E.take n)) e)
  | .dflt _ _, v => .ok v

/-- The part of `v` at the end of a path (each.context-pattern). -/
def follow : List Step → Val → Except Val Val
  | [], v => .ok v
  | s :: π, v => (s.apply A all E v).bind (follow π)
end follow

theorem follow_append (A : Answers) (all : List String) (E : Env) (π ρ : List Step) (v : Val) :
    follow A all E (π ++ ρ) v = (follow A all E π v).bind (follow A all E ρ) := by
  induction π generalizing v with
  | nil => rfl
  | cons s π ih =>
    simp only [List.cons_append, follow]
    cases s.apply A all E v with
    | error e => rfl
    | ok w => exact ih w

theorem follow_snoc {A : Answers} {all : List String} {E : Env} {π : List Step} {v0 v : Val} (s : Step)
    (h : follow A all E π v0 = .ok v) : follow A all E (π ++ [s]) v0 = s.apply A all E v := by
  rw [follow_append, h, ebind_ok]
  simp only [follow]
  cases s.apply A all E v <;> rfl

/-! ## The identifiers are those of the pattern -/

theorem ebind_eq_ok {α β : Type} {x : Except Val α} {f : α → Except Val β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

section ext
variable (A : Answers) (all : List String)

mutual
/-- A binding element adds its identifiers, in order (ECMA-262 8.2.1, each.context-bindings). -/
theorem bindP_ext : ∀ (p : Pat) (v : Val) (E E' : Env), out A (bindP all p v E) = .ok E' →
    ∃ N, E' = E ++ N ∧ N.map Prod.fst = p.names
  | .id x, v, E, E', h => by
    simp only [bindP, out_pure, Except.ok.injEq] at h
    exact ⟨[(x, v)], h.symm, rfl⟩
  | .obj ps, v, E, E', h => by
    simp only [bindP, out_bind] at h
    obtain ⟨o, _, h⟩ := ebind_eq_ok h
    exact bindPs_ext ps o [] E E' h
  | .arr es, v, E, E', h => by
    simp only [bindP, out_bind] at h
    obtain ⟨o, _, h⟩ := ebind_eq_ok h
    exact bindEs_ext es o 0 E E' h
  | .dflt p e, v, E, E', h => by
    cases v
    case undef =>
      simp only [bindP, out_bind] at h
      obtain ⟨d, _, h⟩ := ebind_eq_ok h
      exact bindP_ext p d E E' h
    all_goals exact bindP_ext p _ E E' (by simpa only [bindP] using h)
/-- The properties of an object pattern add their identifiers, in order (ECMA-262 8.2.1). -/
theorem bindPs_ext : ∀ (ps : Props) (o : Val) (ks : List PKey) (E E' : Env),
    out A (bindPs all ps o ks E) = .ok E' → ∃ N, E' = E ++ N ∧ N.map Prod.fst = ps.names
  | .nil, o, ks, E, E', h => by
    simp only [bindPs, out_pure, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | .rest x, o, ks, E, E', h => by
    simp only [bindPs, out_bind, out_pure] at h
    obtain ⟨c, _, h⟩ := ebind_eq_ok h
    simp only [Except.ok.injEq] at h
    exact ⟨_, h.symm, rfl⟩
  | .cons k p ps, o, ks, E, E', h => by
    simp only [bindPs, out_bind] at h
    obtain ⟨k', _, h⟩ := ebind_eq_ok h
    obtain ⟨v, _, h⟩ := ebind_eq_ok h
    obtain ⟨E1, h1, h⟩ := ebind_eq_ok h
    obtain ⟨N1, rfl, hn1⟩ := bindP_ext p v E E1 h1
    obtain ⟨N2, rfl, hn2⟩ := bindPs_ext ps o _ _ E' h
    exact ⟨N1 ++ N2, by simp, by simp [Props.names, hn1, hn2]⟩
/-- The elements of an array pattern add their identifiers, in order (ECMA-262 8.2.1). -/
theorem bindEs_ext : ∀ (es : Elems) (l : Val) (n : Nat) (E E' : Env),
    out A (bindEs all es l n E) = .ok E' → ∃ N, E' = E ++ N ∧ N.map Prod.fst = es.names
  | .nil, l, n, E, E', h => by
    simp only [bindEs, out_pure, Except.ok.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | .rest p, l, n, E, E', h => bindP_ext p _ E E' (by simpa only [bindEs] using h)
  | .hole es, l, n, E, E', h => bindEs_ext es l (n + 1) E E' (by simpa only [bindEs] using h)
  | .cons p es, l, n, E, E', h => by
    simp only [bindEs, out_bind] at h
    obtain ⟨E1, h1, h⟩ := ebind_eq_ok h
    obtain ⟨N1, rfl, hn1⟩ := bindP_ext p _ E E1 h1
    obtain ⟨N2, rfl, hn2⟩ := bindEs_ext es l _ _ E' h
    exact ⟨N1 ++ N2, by simp, by simp [Elems.names, hn1, hn2]⟩
end

/-! ## Each identifier has its part of the value -/

/-- The identifiers `N` have the parts of `v0` at the paths `P` (each.context-pattern). -/
def HaveParts (F : Env) (v0 : Val) (N : Env) (P : List (String × List Step)) : Prop :=
  N.map (fun e => (e.1, (Except.ok e.2 : Except Val Val))) =
    P.map (fun q => (q.1, follow A all F q.2 v0))

theorem HaveParts.append {F : Env} {v0 : Val} {N M : Env} {P R : List (String × List Step)}
    (h : HaveParts A all F v0 N P) (h' : HaveParts A all F v0 M R) :
    HaveParts A all F v0 (N ++ M) (P ++ R) := by
  simp only [HaveParts, List.map_append] at h h' ⊢; rw [h, h']

theorem keysOf_snoc {F : Env} {ks : List (Nat × Key)} {ks' : List PKey} {n : Nat} {k : Key} {k' : PKey}
    (h : keysOf A all F ks = .ok ks') (hk : out A (keyP (lookE all (F.take n)) k) = .ok k') :
    keysOf A all F (ks ++ [(n, k)]) = .ok (ks' ++ [k']) := by
  induction ks generalizing ks' with
  | nil => cases h; simp only [List.nil_append, keysOf, hk, ebind_ok]; rfl
  | cons a ks ih =>
    obtain ⟨m, j⟩ := a
    simp only [keysOf] at h
    obtain ⟨j', hj, h⟩ := ebind_eq_ok h
    cases hks : keysOf A all F ks with
    | error e => rw [hks] at h; cases h
    | ok l =>
      rw [hks] at h
      simp only [Except.map, Except.ok.injEq] at h
      subst h
      simp only [List.cons_append, keysOf, hj, ebind_ok, ih hks]
      rfl

theorem take_len (E R : Env) : (E ++ R).take E.length = E := by simp

mutual
/-- `parts` for a binding element at the path `π`, after the identifiers `E` (each.context-pattern). -/
theorem bindP_parts : ∀ (p : Pat) (v v0 : Val) (E N F R : Env) (π : List Step),
    out A (bindP all p v E) = .ok (E ++ N) → F = E ++ N ++ R → follow A all F π v0 = .ok v →
    HaveParts A all F v0 N (p.paths π E.length)
  | .id x, v, v0, E, N, F, R, π, h, _, hπ => by
    simp only [bindP, out_pure, Except.ok.injEq, List.append_cancel_left_eq] at h
    subst h
    simp only [HaveParts, Pat.paths, List.map_cons, List.map_nil, hπ]
  | .obj ps, v, v0, E, N, F, R, π, h, hF, hπ => by
    simp only [bindP, out_bind] at h
    obtain ⟨o, ho, h'⟩ := ebind_eq_ok h
    have : v = o := by
      simp only [coerceP] at ho; split at ho
      · cases ho
      · cases ho; rfl
    exact bindPs_parts ps o v0 [] [] E N F R π h' hF (by rw [hπ, this]) rfl
  | .arr es, v, v0, E, N, F, R, π, h, hF, hπ => by
    simp only [bindP, out_bind] at h
    obtain ⟨l, hl, h⟩ := ebind_eq_ok h
    exact bindEs_parts es l v v0 0 E N F R π h hF hπ hl
  | .dflt p e, v, v0, E, N, F, R, π, h, hF, hπ => by
    simp only [Pat.paths]
    have ht : F.take E.length = E := by rw [hF, List.append_assoc]; exact take_len _ _
    cases v
    case undef =>
      simp only [bindP, out_bind] at h
      obtain ⟨d, hd, h⟩ := ebind_eq_ok h
      refine bindP_parts p d v0 E N F R _ h hF ?_
      rw [follow_snoc _ hπ]
      simp only [Step.apply, ht, hd]
    all_goals
      refine bindP_parts p _ v0 E N F R _ (by simpa only [bindP] using h) hF ?_
      rw [follow_snoc _ hπ]
      simp only [Step.apply]
/-- `parts` for the properties of an object pattern (each.context-pattern). -/
theorem bindPs_parts : ∀ (ps : Props) (o v0 : Val) (ks : List (Nat × Key)) (ks' : List PKey)
    (E N F R : Env) (π : List Step),
    out A (bindPs all ps o ks' E) = .ok (E ++ N) → F = E ++ N ++ R → follow A all F π v0 = .ok o →
    keysOf A all F ks = .ok ks' → HaveParts A all F v0 N (ps.paths π ks E.length)
  | .nil, o, v0, ks, ks', E, N, F, R, π, h, _, _, _ => by
    simp only [bindPs, out_pure, Except.ok.injEq] at h
    have : N = [] := by simpa using h.symm
    subst this; rfl
  | .rest x, o, v0, ks, ks', E, N, F, R, π, h, _, hπ, hk => by
    simp only [bindPs, out_bind, out_pure] at h
    obtain ⟨c, hc, h⟩ := ebind_eq_ok h
    simp only [Except.ok.injEq, List.append_cancel_left_eq] at h
    subst h
    simp only [HaveParts, Props.paths, List.map_cons, List.map_nil, follow_snoc _ hπ, Step.apply, hk,
      ebind_ok, hc, Except.map]
  | .cons k p ps, o, v0, ks, ks', E, N, F, R, π, h, hF, hπ, hk => by
    simp only [bindPs, out_bind] at h
    obtain ⟨k', hk', h⟩ := ebind_eq_ok h
    obtain ⟨v, hv, h⟩ := ebind_eq_ok h
    obtain ⟨E1, h1, h⟩ := ebind_eq_ok h
    obtain ⟨N1, rfl, hn1⟩ := bindP_ext A all p v E E1 h1
    obtain ⟨N2, he, -⟩ := bindPs_ext A all ps o _ _ _ h
    have hN : N = N1 ++ N2 := by simpa using he
    subst hN
    have ht : F.take E.length = E := by rw [hF]; simp
    refine HaveParts.append A all
      (bindP_parts p v v0 E N1 F (N2 ++ R) _ h1 (by rw [hF]; simp) ?_) ?_
    · rw [follow_snoc _ hπ]; simp only [Step.apply, ht, hk', ebind_ok, hv]
    · have := bindPs_parts ps o v0 (ks ++ [(E.length, k)]) (ks' ++ [k']) (E ++ N1) N2 F R π
        (by simpa using h) (by rw [hF]; simp) hπ (keysOf_snoc A all hk (by rw [ht]; exact hk'))
      have hl : (E ++ N1).length = E.length + p.names.length := by
        rw [← hn1]; simp
      rwa [hl] at this
/-- `parts` for the elements of an array pattern (each.context-pattern). -/
theorem bindEs_parts : ∀ (es : Elems) (l v v0 : Val) (i : Nat) (E N F R : Env) (π : List Step),
    out A (bindEs all es l i E) = .ok (E ++ N) → F = E ++ N ++ R → follow A all F π v0 = .ok v →
    out A (listP v) = .ok l → HaveParts A all F v0 N (es.paths π i E.length)
  | .nil, l, v, v0, i, E, N, F, R, π, h, _, _, _ => by
    simp only [bindEs, out_pure, Except.ok.injEq] at h
    have : N = [] := by simpa using h.symm
    subst this; rfl
  | .rest p, l, v, v0, i, E, N, F, R, π, h, hF, hπ, hl => by
    refine bindP_parts p _ v0 E N F R _ (by simpa only [bindEs] using h) hF ?_
    rw [follow_snoc _ hπ]; simp only [Step.apply, hl, Except.map]
  | .hole es, l, v, v0, i, E, N, F, R, π, h, hF, hπ, hl =>
    bindEs_parts es l v v0 (i + 1) E N F R π (by simpa only [bindEs] using h) hF hπ hl
  | .cons p es, l, v, v0, i, E, N, F, R, π, h, hF, hπ, hl => by
    simp only [bindEs, out_bind] at h
    obtain ⟨E1, h1, h⟩ := ebind_eq_ok h
    obtain ⟨N1, rfl, hn1⟩ := bindP_ext A all p _ E E1 h1
    obtain ⟨N2, he, -⟩ := bindEs_ext A all es l _ _ _ h
    have hN : N = N1 ++ N2 := by simpa using he
    subst hN
    refine HaveParts.append A all
      (bindP_parts p _ v0 E N1 F (N2 ++ R) _ h1 (by rw [hF]; simp) ?_) ?_
    · rw [follow_snoc _ hπ]; simp only [Step.apply, hl, Except.map]
    · have := bindEs_parts es l v v0 (i + 1) (E ++ N1) N2 F R π
        (by simpa using h) (by rw [hF]; simp) hπ hl
      have hlen : (E ++ N1).length = E.length + p.names.length := by rw [← hn1]; simp
      rwa [hlen] at this
end
end ext

/-- **each.context-pattern**, **await.value-pattern**: when a pattern is bound to `v`, the identifiers
    of the result are exactly those that the pattern declares, in order, and the value of each is
    the part of `v` at its path in the pattern (`Pat.paths`): from `v`, take the property or the value
    of the iterator that each enclosing pattern names; where the pattern has a default value and the
    part is undefined, take the value of the default value, evaluated with the identifiers
    declared before it (`Step.apply`, `E.take n`); at a rest element, take what remains. -/
theorem parts (A : Answers) (p : Pat) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A p = .ok E) :
    E.map Prod.fst = p.names ∧
    E.map (fun e => (e.1, (Except.ok e.2 : Except Val Val))) =
      (p.paths [] 0).map (fun q => (q.1, follow A p.names E q.2 v)) := by
  rw [server_bind_eq A p v hv] at h
  obtain ⟨N, hN, hn⟩ := bindP_ext A p.names p v [] E h
  simp only [List.nil_append] at hN
  subst hN
  exact ⟨hn, bindP_parts A p.names p v v [] E E [] [] h (by simp) rfl⟩

/-- `parts` for one identifier (each.context-pattern, await.value-pattern). -/
theorem part_of (A : Answers) (p : Pat) (v : Val) (E : Env) (hv : A .elem = .ok v)
    (h : serverBind A p = .ok E) (j : Nat) (x : String) (π : List Step)
    (hj : (p.paths [] 0)[j]? = some (x, π)) :
    ∃ w, E[j]? = some (x, w) ∧ follow A p.names E π v = .ok w := by
  have h2 := congrArg (·[j]?) (parts A p v E hv h).2
  simp only [List.getElem?_map, hj, Option.map_some] at h2
  cases he : E[j]? with
  | none => rw [he] at h2; cases h2
  | some e =>
    rw [he] at h2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    exact ⟨e.2, by rw [← h2.1], h2.2.symm⟩

/-! ## Default values and rest elements -/

/-- A default value applies exactly to an undefined part (each.context-pattern). -/
theorem default_iff (A : Answers) (all : List String) (E : Env) (n : Nat) (e : TE) (v : Val) :
    (v ≠ .undef → (Step.dflt n e).apply A all E v = .ok v) ∧
    (v = .undef → (Step.dflt n e).apply A all E v = out A (evalE (lookE all (E.take n)) e)) := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  cases v <;> first | rfl | exact absurd rfl h

theorem lookup_filter (ks : List PKey) (k : PKey) : ∀ ps : List (PKey × Val),
    (ps.filter (fun e => !ks.contains e.1)).lookup k = if ks.contains k then none else ps.lookup k
  | [] => by simp
  | (j, x) :: ps => by
    have ih := lookup_filter ks k ps
    rw [List.filter_cons]
    by_cases hj : ks.contains j
    · simp only [hj, Bool.not_true, Bool.false_eq_true, ite_false, ih, List.lookup_cons]
      by_cases hk : k == j
      · have : k = j := by simpa using hk
        subst this; simp only [hj, ite_true]
      · simp only [hk]
    · simp only [hj, Bool.not_false, ite_true, List.lookup_cons, ih]
      by_cases hk : k == j
      · have : k = j := by simpa using hk
        subst this; simp only [beq_self_eq_true, hj, Bool.false_eq_true, ite_false]
      · simp only [hk]

/-- The rest element of an object pattern has the own properties of the object that no other property
    of the pattern names, with their values, and no other property (each.context-pattern). -/
theorem restObj_get (c : Val) (ks : List PKey) (k : PKey) :
    (entries (restObj c ks)).lookup k = if k ∈ ks then none else (entries c).lookup k := by
  simp only [restObj, entries, lookup_filter]
  by_cases h : k ∈ ks <;> simp [h]

/-- The properties of the rest element of an object pattern are in the order of the object
    (each.context-pattern). -/
theorem restObj_order (c : Val) (ks : List PKey) : (entries (restObj c ks)).Sublist (entries c) :=
  List.filter_sublist

/-- The rest element of an array pattern after `n` elements has the values from number `n` on, in
    order (each.context-pattern). -/
theorem dropV_get (xs : List Val) (n i : Nat) :
    propOf (dropV (.arr xs) n) (.idx i) = propOf (.arr xs) (.idx (n + i)) := by
  simp [propOf, dropV]

/-- The length of the rest element of an array pattern (each.context-pattern). -/
theorem dropV_length (xs : List Val) (n : Nat) :
    propOf (dropV (.arr xs) n) (.name "length") = .int (xs.length - n : Nat) := by
  simp [propOf, dropV]

/-! ## Identifiers that are not initialized -/

/-- The answers `A`, except that an identifier that is not initialized is a ReferenceError
    (each.context-pattern.tdz). -/
def strictly (A : Answers) : Answers
  | .late _ => .error referenceError
  | q => A q

/-- Server rendering and development mode answer as production mode does, except for the identifiers
    that are not initialized (each.context-pattern.tdz). -/
theorem strictly_world (W : World) (sc : List (String × Val)) (L : String → Val) (v : Val) :
    strictly (W.answers sc (.lenient L) v) = W.answers sc .strict v := by
  funext q; cases q <;> rfl

/-- A computation throws a ReferenceError when it asks for an identifier that is not initialized, and
    otherwise does not see the difference (each.context-pattern.tdz). -/
theorem out_strictly {α : Type} (A : Answers) : ∀ m : Prog α,
    ((∃ x, .late x ∈ asks A m) → out (strictly A) m = .error referenceError) ∧
    ((¬ ∃ x, .late x ∈ asks A m) → out (strictly A) m = out A m)
  | .ret _ => ⟨fun ⟨_, h⟩ => by simp [asks] at h, fun _ => rfl⟩
  | .throw _ => ⟨fun ⟨_, h⟩ => by simp [asks] at h, fun _ => rfl⟩
  | .note _ k => out_strictly A k
  | .ask q k => by
    cases q
    case late x =>
      exact ⟨fun _ => rfl, fun h => absurd ⟨x, by simp [asks]⟩ h⟩
    all_goals
      simp only [asks, out, strictly]
      split
      · rename_i v _
        simp only [List.mem_cons, reduceCtorEq, false_or]
        exact out_strictly A (k v)
      · simp

/-- An identifier of the pattern is asked for as `late` in an expression exactly when it is declared,
    but not among the identifiers `E` that are declared before the expression
    (each.context-pattern.tdz). -/
theorem look_late (all : List String) (E : Env) (x : String) (hx : x ∈ all)
    (hE : x ∉ E.map Prod.fst) : evalE (lookE all E) (.var x) = askQ (.late x) := by
  have : E.lookup x = none := by
    cases h : E.lookup x with
    | none => rfl
    | some v => exact absurd (List.mem_map_of_mem (f := Prod.fst) (lookup_mem h)) hE
  simp [evalE, lookE, this, hx]

/-- **each.context-pattern.tdz** (server rendering, and every eager binding): let the pattern be bound
    to `v` with arbitrary values `L` for identifiers that are not initialized. If that evaluation
    reads such an identifier, then the binding throws a ReferenceError. If it does not, because no
    default value that refers to a later identifier is evaluated, the binding is the same, whatever
    `L` is: a default value that is not evaluated has no effect. -/
theorem tdz (W : World) (sc : List (String × Val)) (L : String → Val) (p : Pat) (v : Val) :
    ((∃ x, .late x ∈ asks (W.answers sc (.lenient L) v) (bindP p.names p v [])) →
      serverBind (W.answers sc .strict v) p = .error referenceError) ∧
    ((¬ ∃ x, .late x ∈ asks (W.answers sc (.lenient L) v) (bindP p.names p v [])) →
      serverBind (W.answers sc .strict v) p = serverBind (W.answers sc (.lenient L) v) p) := by
  rw [server_bind_eq _ p v rfl, server_bind_eq _ p v rfl, ← strictly_world W sc L v]
  exact out_strictly _ _

/-- each.context-pattern.tdz for a property with a default value, as `b = e` in
    `{ ..., b = e, ... }`, after the identifiers `E`: when the property is undefined and the
    evaluation of `e` reads an identifier that is not initialized, the binding of this and the
    following properties throws a ReferenceError; when it is not undefined, the default value has no
    effect. -/
theorem tdz_property (A : Answers) (all : List String) (k : PKey) (p : Pat) (e : TE) (ps : Props) (o v : Val)
    (ks : List PKey) (E : Env) (hv : out (strictly A) (getP o k) = .ok v) :
    (v = .undef → (∃ x, .late x ∈ asks A (evalE (lookE all E) e)) →
      out (strictly A) (bindPs all (.cons (.lit k) (.dflt p e) ps) o ks E) = .error referenceError) ∧
    (v ≠ .undef → out (strictly A) (bindPs all (.cons (.lit k) (.dflt p e) ps) o ks E) =
      out (strictly A) (bindPs all (.cons (.lit k) p ps) o ks E)) := by
  simp only [bindPs, keyP, out_bind, out_ret, ebind_ok, hv]
  constructor
  · rintro rfl hx
    simp only [bindP, out_bind, (out_strictly A _).1 hx, ebind_error]
  · intro hn
    cases v <;> first | rfl | exact absurd rfl hn

/-- each.context-pattern.tdz for a direct reference, as `c` in `{ a, b = c, c }`: when the property of
    `b` is undefined, and `c` is an identifier of the pattern that is not declared before `b`, the
    binding throws a ReferenceError. -/
theorem tdz_direct (A : Answers) (all : List String) (k : PKey) (p : Pat) (c : String) (ps : Props) (o : Val)
    (ks : List PKey) (E : Env) (hv : out (strictly A) (getP o k) = .ok .undef) (hc : c ∈ all)
    (hE : c ∉ E.map Prod.fst) :
    out (strictly A) (bindPs all (.cons (.lit k) (.dflt p (.var c)) ps) o ks E) =
      .error referenceError := by
  refine (tdz_property A all k p (.var c) ps o .undef ks E hv).1 rfl ⟨c, ?_⟩
  rw [look_late all E c hc hE]
  simp [askQ, asks]

end SvelteRender.Pkg09ControlFlow06
