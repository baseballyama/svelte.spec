/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: the names of a parameter, each evaluated by its own
  expression when it is read (`part`), have the values of ECMAScript destructuring
  (snippet.params.destructuring).

  * `part_value`: when BindingInitialization of the pattern (`bindP`, ECMA-262 8.6.2 and 14.3.3.3) completes,
    the expression of every name yields the value that it gives to the name;
  * `bindP_shift`: BindingInitialization of a pattern in a function whose earlier parameters are initialized is
    that of the pattern alone in a scope with these parameters.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags09Eval

namespace SvelteRender.Pkg10TemplateTags09

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers askQ evalE lookE keyP coerceP getP ownP listP bindP bindPs bindEs
  restObj dropV propOf iterate nullish truthy toText typeError referenceError noSlot Pat Props Elems Step Late
  out out_bind out_pure out_ret out_throw out_askQ ebind_ok ebind_error ebind_congr ebind_assoc ebind_eq_ok evalE_same
  SameHeap getP_same ownP_same listP_same bindP_ext bindPs_ext bindEs_ext lookup_mem)

set_option autoImplicit false

/-- The initialized names of a pattern with their values (ECMA-262 9.1.1.1). -/
abbrev Vals := Pkg09ControlFlow06.Env

/-! ## Paths -/

mutual
/-- The paths of a pattern are those of its names, in order. -/
theorem paths_names : ∀ (p : Pat) (π : List Step) (n : Nat), (p.paths π n).map Prod.fst = p.names
  | .id _, _, _ => rfl
  | .obj ps, π, n => pathsP_names ps π [] n
  | .arr es, π, n => pathsE_names es π 0 n
  | .dflt p _, _, n => paths_names p _ n
theorem pathsP_names : ∀ (ps : Props) (π : List Step) (ks : List (Nat × Pkg09ControlFlow06.Key)) (n : Nat),
    (ps.paths π ks n).map Prod.fst = ps.names
  | .nil, _, _, _ => rfl
  | .rest _, _, _, _ => rfl
  | .cons _ p ps, π, ks, n => by
    simp only [Props.paths, Props.names, List.map_append, paths_names p, pathsP_names ps]
theorem pathsE_names : ∀ (es : Elems) (π : List Step) (i n : Nat), (es.paths π i n).map Prod.fst = es.names
  | .nil, _, _, _ => rfl
  | .rest p, _, _, n => paths_names p _ n
  | .hole es, π, i, n => pathsE_names es π (i + 1) n
  | .cons p es, π, i, n => by
    simp only [Elems.paths, Elems.names, List.map_append, paths_names p, pathsE_names es]
end

mutual
/-- The path of a name in a part of a pattern goes on from the path of the part. -/
theorem paths_prefix : ∀ (p : Pat) (ρ π : List Step) (n : Nat),
    p.paths (ρ ++ π) n = (p.paths π n).map (fun q => (q.1, ρ ++ q.2))
  | .id _, _, _, _ => rfl
  | .obj ps, ρ, π, n => pathsP_prefix ps ρ π [] n
  | .arr es, ρ, π, n => pathsE_prefix es ρ π 0 n
  | .dflt p _, ρ, π, n => by simp only [Pat.paths, List.append_assoc, paths_prefix p]
theorem pathsP_prefix : ∀ (ps : Props) (ρ π : List Step) (ks : List (Nat × Pkg09ControlFlow06.Key)) (n : Nat),
    ps.paths (ρ ++ π) ks n = (ps.paths π ks n).map (fun q => (q.1, ρ ++ q.2))
  | .nil, _, _, _, _ => rfl
  | .rest _, _, _, _, _ => by simp [Props.paths]
  | .cons _ p ps, ρ, π, ks, n => by
    simp only [Props.paths, List.append_assoc, paths_prefix p, pathsP_prefix ps, List.map_append]
theorem pathsE_prefix : ∀ (es : Elems) (ρ π : List Step) (i n : Nat),
    es.paths (ρ ++ π) i n = (es.paths π i n).map (fun q => (q.1, ρ ++ q.2))
  | .nil, _, _, _, _ => rfl
  | .rest p, ρ, π, i, n => by simp only [Elems.paths, List.append_assoc, paths_prefix p]
  | .hole es, ρ, π, i, n => pathsE_prefix es ρ π (i + 1) n
  | .cons p es, ρ, π, i, n => by
    simp only [Elems.paths, List.append_assoc, paths_prefix p, pathsE_prefix es, List.map_append]
end

/-- The numbers of declared names that the expressions of a step refer to. -/
def numsOf : Step → List Nat
  | .prop n _ => [n]
  | .rest ks => ks.map Prod.fst
  | .dflt n _ => [n]
  | _ => []

/-- The expressions of the paths `l`, of which the first one is of the name number `n`, refer only to names
    declared before. -/
def Before (l : List (String × List Step)) (n : Nat) : Prop :=
  ∀ i x π, l[i]? = some (x, π) → ∀ s ∈ π, ∀ m ∈ numsOf s, m ≤ n + i

theorem Before.append {a b : List (String × List Step)} {n m : Nat} (h : Before a n) (h' : Before b m)
    (hm : m = n + a.length) : Before (a ++ b) n := by
  intro i x π hi s hs k hk
  by_cases hl : i < a.length
  · rw [List.getElem?_append_left hl] at hi; exact h i x π hi s hs k hk
  · rw [List.getElem?_append_right (by omega)] at hi
    have := h' _ x π hi s hs k hk
    omega

theorem Before.one {x : String} {π : List Step} {n : Nat} (h : ∀ s ∈ π, ∀ m ∈ numsOf s, m ≤ n) :
    Before [(x, π)] n := by
  intro i y ρ hi s hs k hk
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi; exact h s (hi.2 ▸ hs) k hk
  | succ i => simp at hi

theorem snoc_nums {π : List Step} {s : Step} {n : Nat} (h : ∀ s ∈ π, ∀ m ∈ numsOf s, m ≤ n)
    (hs : ∀ m ∈ numsOf s, m ≤ n) : ∀ s' ∈ π ++ [s], ∀ m ∈ numsOf s', m ≤ n := by
  intro s' h' m hm
  rcases List.mem_append.mp h' with h' | h'
  · exact h s' h' m hm
  · cases List.mem_singleton.mp h'; exact hs m hm

theorem names_length (p : Pat) (π : List Step) (n : Nat) : (p.paths π n).length = p.names.length := by
  rw [← paths_names p π n, List.length_map]

mutual
theorem paths_before : ∀ (p : Pat) (π : List Step) (n : Nat), (∀ s ∈ π, ∀ m ∈ numsOf s, m ≤ n) →
    Before (p.paths π n) n
  | .id _, _, _, h => .one h
  | .obj ps, π, n, h => pathsP_before ps π [] n h (by simp)
  | .arr es, π, n, h => pathsE_before es π 0 n h
  | .dflt p _, π, n, h => paths_before p _ n (snoc_nums h (by simp [numsOf]))
theorem pathsP_before : ∀ (ps : Props) (π : List Step) (ks : List (Nat × Pkg09ControlFlow06.Key)) (n : Nat),
    (∀ s ∈ π, ∀ m ∈ numsOf s, m ≤ n) → (∀ k ∈ ks, k.1 ≤ n) → Before (ps.paths π ks n) n
  | .nil, _, _, _, _, _ => by intro i x π hi; simp [Props.paths] at hi
  | .rest _, _, ks, n, h, hk => .one (snoc_nums h (by
      intro m hm; obtain ⟨k, h1, rfl⟩ := List.mem_map.mp hm; exact hk k h1))
  | .cons k p ps, π, ks, n, h, hk => by
    refine (paths_before p _ n (snoc_nums h (by simp [numsOf]))).append
      (pathsP_before ps π _ _ (fun s hs m hm => Nat.le_trans (h s hs m hm) (Nat.le_add_right _ _)) ?_)
      (by rw [names_length])
    intro k' h'
    rcases List.mem_append.mp h' with h' | h'
    · exact Nat.le_trans (hk k' h') (Nat.le_add_right _ _)
    · cases List.mem_singleton.mp h'; exact Nat.le_add_right _ _
theorem pathsE_before : ∀ (es : Elems) (π : List Step) (i n : Nat), (∀ s ∈ π, ∀ m ∈ numsOf s, m ≤ n) →
    Before (es.paths π i n) n
  | .nil, _, _, _, _ => by intro i x π hi; simp [Elems.paths] at hi
  | .rest p, _, _, n, h => paths_before p _ n (snoc_nums h (by simp [numsOf]))
  | .hole es, π, i, n, h => pathsE_before es π (i + 1) n h
  | .cons p es, π, i, n, h =>
    (paths_before p _ n (snoc_nums h (by simp [numsOf]))).append
      (pathsE_before es π (i + 1) _ (fun s hs m hm => Nat.le_trans (h s hs m hm) (Nat.le_add_right _ _)))
      (by rw [names_length])
end

/-! ## The value of a path -/

section value
variable (A : Answers)

theorem keyP_out {look look' : String → P Val} (hl : ∀ x, out A (look x) = out A (look' x))
    (k : Pkg09ControlFlow06.Key) : out A (keyP look k) = out A (keyP look' k) := by
  cases k with
  | lit k => rfl
  | comp e =>
    simp only [keyP, out_bind, out_pure]
    exact ebind_congr (evalE_same ⟨fun _ _ => rfl, fun _ => rfl⟩ hl e) fun _ => rfl

theorem keysP_out {look look' : Nat → String → P Val} : ∀ ks : List (Nat × Pkg09ControlFlow06.Key),
    (∀ n ∈ ks.map Prod.fst, ∀ x, out A (look n x) = out A (look' n x)) →
    out A (keysP look ks) = out A (keysP look' ks)
  | [], _ => rfl
  | (n, k) :: ks, h => by
    simp only [keysP, out_bind, out_pure]
    exact ebind_congr (keyP_out A (h n (by simp)) k) fun _ =>
      ebind_congr (keysP_out ks fun m hm => h m (by simp at hm ⊢; exact .inr hm)) fun _ => rfl

theorem stepP_out {look look' : Nat → String → P Val} (s : Step) (v : Val)
    (h : ∀ n ∈ numsOf s, ∀ x, out A (look n x) = out A (look' n x)) :
    out A (stepP look s v) = out A (stepP look' s v) := by
  cases s with
  | prop n k =>
    simp only [stepP, out_bind]
    exact ebind_congr rfl fun o => ebind_congr (keyP_out A (h n (by simp [numsOf])) k) fun _ => rfl
  | rest ks =>
    simp only [stepP, out_bind, out_pure]
    exact ebind_congr rfl fun o => ebind_congr (keysP_out A ks h) fun _ => rfl
  | elem i => rfl
  | elems i => rfl
  | dflt n e =>
    cases v <;> first | exact evalE_same ⟨fun _ _ => rfl, fun _ => rfl⟩ (h n (by simp [numsOf])) e | rfl

theorem walk_out {look look' : Nat → String → P Val} : ∀ (π : List Step) (v : Val),
    (∀ s ∈ π, ∀ n ∈ numsOf s, ∀ x, out A (look n x) = out A (look' n x)) →
    out A (walk look π v) = out A (walk look' π v)
  | [], _, _ => rfl
  | s :: π, v, h => by
    simp only [walk, out_bind]
    exact ebind_congr (stepP_out A s v (h s (.head _))) fun w => walk_out π w fun s' hs => h s' (.tail _ hs)

theorem walk_snoc (look : Nat → String → P Val) (s : Step) : ∀ (π : List Step) (v : Val),
    out A (walk look (π ++ [s]) v) = (out A (walk look π v)).bind (fun w => out A (stepP look s w))
  | [], v => by
    simp only [List.nil_append, walk, out_bind, out_ret, ebind_ok]
    cases out A (stepP look s v) <;> rfl
  | t :: π, v => by
    simp only [List.cons_append, walk, out_bind, ebind_assoc]
    exact ebind_congr rfl fun w => walk_snoc look s π w

theorem walk_step {look : Nat → String → P Val} {π : List Step} {v0 v : Val} (s : Step)
    (h : out A (walk look π v0) = .ok v) : out A (walk look (π ++ [s]) v0) = out A (stepP look s v) := by
  rw [walk_snoc, h, ebind_ok]

/-! ## The names have the values of BindingInitialization -/

variable (all : List String)

/-- A name in the expressions of a pattern whose names have the values `F`: the first `n` ones are
    initialized. -/
def lookF (F : Vals) (n : Nat) : String → P Val := lookE all (F.take n)

/-- The names `N` have the values at the ends of the paths `R`, from the value `v0`. -/
def Ends (F : Vals) (v0 : Val) (N : Vals) (R : List (String × List Step)) : Prop :=
  N.map (fun e => (e.1, (Except.ok e.2 : Except Val Val))) =
    R.map (fun q => (q.1, out A (walk (lookF all F) q.2 v0)))

theorem Ends.append {F : Vals} {v0 : Val} {N M : Vals} {R T : List (String × List Step)}
    (h : Ends A all F v0 N R) (h' : Ends A all F v0 M T) : Ends A all F v0 (N ++ M) (R ++ T) := by
  simp only [Ends, List.map_append] at h h' ⊢; rw [h, h']

theorem keysP_snoc {F : Vals} {k : Pkg09ControlFlow06.Key} {n : Nat} {k' : PKey}
    (hk : out A (keyP (lookF all F n) k) = .ok k') : ∀ {ks : List (Nat × Pkg09ControlFlow06.Key)} {ks' : List PKey},
    out A (keysP (lookF all F) ks) = .ok ks' → out A (keysP (lookF all F) (ks ++ [(n, k)])) = .ok (ks' ++ [k'])
  | [], ks', h => by
    simp only [keysP, out_pure, Except.ok.injEq] at h
    subst h
    simp only [List.nil_append, keysP, out_bind, hk, ebind_ok, out_pure]
  | (m, j) :: ks, ks', h => by
    simp only [keysP, out_bind, out_pure] at h
    obtain ⟨j', h1, h⟩ := ebind_eq_ok h
    obtain ⟨l, h2, h⟩ := ebind_eq_ok h
    cases h
    simp only [List.cons_append, keysP, out_bind, h1, ebind_ok, keysP_snoc hk h2, out_pure]

theorem coerce_ok {v o : Val} (h : out A (coerceP v) = .ok o) : v = o ∧ out A (coerceP o) = .ok o := by
  have : v = o := by
    simp only [coerceP] at h; split at h
    · cases h
    · cases h; rfl
  subst this; exact ⟨rfl, h⟩

mutual
/-- `part_value` for a pattern at the end of the path `π`, after the names `E`. -/
theorem bindP_walk : ∀ (p : Pat) (v v0 : Val) (E N F R : Vals) (π : List Step),
    out A (bindP all p v E) = .ok (E ++ N) → F = E ++ N ++ R → out A (walk (lookF all F) π v0) = .ok v →
    Ends A all F v0 N (p.paths π E.length)
  | .id x, v, v0, E, N, F, R, π, h, _, hπ => by
    simp only [bindP, out_pure, Except.ok.injEq, List.append_cancel_left_eq] at h
    subst h
    simp only [Ends, Pat.paths, List.map_cons, List.map_nil, hπ]
  | .obj ps, v, v0, E, N, F, R, π, h, hF, hπ => by
    simp only [bindP, out_bind] at h
    obtain ⟨o, ho, h'⟩ := ebind_eq_ok h
    obtain ⟨rfl, ho⟩ := coerce_ok A ho
    exact bindPs_walk ps v v0 [] [] E N F R π h' hF hπ ho rfl
  | .arr es, v, v0, E, N, F, R, π, h, hF, hπ => by
    simp only [bindP, out_bind] at h
    obtain ⟨l, hl, h⟩ := ebind_eq_ok h
    exact bindEs_walk es l v v0 0 E N F R π h hF hπ hl
  | .dflt p e, v, v0, E, N, F, R, π, h, hF, hπ => by
    simp only [Pat.paths]
    have ht : F.take E.length = E := by rw [hF, List.append_assoc]; simp
    cases v
    case undef =>
      simp only [bindP, out_bind] at h
      obtain ⟨d, hd, h⟩ := ebind_eq_ok h
      refine bindP_walk p d v0 E N F R _ h hF ?_
      rw [walk_step A _ hπ]
      simp only [stepP, lookF, ht, hd]
    all_goals
      refine bindP_walk p _ v0 E N F R _ (by simpa only [bindP] using h) hF ?_
      rw [walk_step A _ hπ]
      simp only [stepP, out_ret]
/-- `part_value` for the properties of an object pattern. -/
theorem bindPs_walk : ∀ (ps : Props) (o v0 : Val) (ks : List (Nat × Pkg09ControlFlow06.Key)) (ks' : List PKey)
    (E N F R : Vals) (π : List Step), out A (bindPs all ps o ks' E) = .ok (E ++ N) → F = E ++ N ++ R →
    out A (walk (lookF all F) π v0) = .ok o → out A (coerceP o) = .ok o →
    out A (keysP (lookF all F) ks) = .ok ks' → Ends A all F v0 N (ps.paths π ks E.length)
  | .nil, o, v0, ks, ks', E, N, F, R, π, h, _, _, _, _ => by
    simp only [bindPs, out_pure, Except.ok.injEq] at h
    have : N = [] := by simpa using h.symm
    subst this; rfl
  | .rest x, o, v0, ks, ks', E, N, F, R, π, h, _, hπ, hc, hk => by
    simp only [bindPs, out_bind, out_pure] at h
    obtain ⟨c, ho, h⟩ := ebind_eq_ok h
    simp only [Except.ok.injEq, List.append_cancel_left_eq] at h
    subst h
    simp only [Ends, Props.paths, List.map_cons, List.map_nil, walk_step A _ hπ, stepP, out_bind, hc, hk, ebind_ok,
      ho, out_pure]
  | .cons k p ps, o, v0, ks, ks', E, N, F, R, π, h, hF, hπ, hc, hk => by
    simp only [bindPs, out_bind] at h
    obtain ⟨k', hk', h⟩ := ebind_eq_ok h
    obtain ⟨v, hv, h⟩ := ebind_eq_ok h
    obtain ⟨E1, h1, h⟩ := ebind_eq_ok h
    obtain ⟨N1, rfl, hn1⟩ := bindP_ext A all p v E E1 h1
    obtain ⟨N2, he, -⟩ := bindPs_ext A all ps o _ _ _ h
    have hN : N = N1 ++ N2 := by simpa using he
    subst hN
    have ht : F.take E.length = E := by rw [hF]; simp
    have hk'' : out A (keyP (lookF all F E.length) k) = .ok k' := by simp only [lookF, ht]; exact hk'
    refine Ends.append A all (bindP_walk p v v0 E N1 F (N2 ++ R) _ h1 (by rw [hF]; simp) ?_) ?_
    · rw [walk_step A _ hπ]; simp only [stepP, out_bind, hc, ebind_ok, hk'', hv]
    · have := bindPs_walk ps o v0 (ks ++ [(E.length, k)]) (ks' ++ [k']) (E ++ N1) N2 F R π
        (by simpa using h) (by rw [hF]; simp) hπ hc (keysP_snoc A all hk'' hk)
      have hl : (E ++ N1).length = E.length + p.names.length := by rw [← hn1]; simp
      rwa [hl] at this
/-- `part_value` for the elements of an array pattern. -/
theorem bindEs_walk : ∀ (es : Elems) (l v v0 : Val) (i : Nat) (E N F R : Vals) (π : List Step),
    out A (bindEs all es l i E) = .ok (E ++ N) → F = E ++ N ++ R → out A (walk (lookF all F) π v0) = .ok v →
    out A (listP v) = .ok l → Ends A all F v0 N (es.paths π i E.length)
  | .nil, l, v, v0, i, E, N, F, R, π, h, _, _, _ => by
    simp only [bindEs, out_pure, Except.ok.injEq] at h
    have : N = [] := by simpa using h.symm
    subst this; rfl
  | .rest p, l, v, v0, i, E, N, F, R, π, h, hF, hπ, hl => by
    refine bindP_walk p _ v0 E N F R _ (by simpa only [bindEs] using h) hF ?_
    rw [walk_step A _ hπ]; simp only [stepP, out_bind, hl, ebind_ok, out_pure]
  | .hole es, l, v, v0, i, E, N, F, R, π, h, hF, hπ, hl =>
    bindEs_walk es l v v0 (i + 1) E N F R π (by simpa only [bindEs] using h) hF hπ hl
  | .cons p es, l, v, v0, i, E, N, F, R, π, h, hF, hπ, hl => by
    simp only [bindEs, out_bind] at h
    obtain ⟨E1, h1, h⟩ := ebind_eq_ok h
    obtain ⟨N1, rfl, hn1⟩ := bindP_ext A all p _ E E1 h1
    obtain ⟨N2, he, -⟩ := bindEs_ext A all es l _ _ _ h
    have hN : N = N1 ++ N2 := by simpa using he
    subst hN
    refine Ends.append A all (bindP_walk p _ v0 E N1 F (N2 ++ R) _ h1 (by rw [hF]; simp) ?_) ?_
    · rw [walk_step A _ hπ]; simp only [stepP, out_bind, hl, ebind_ok, out_pure]
    · have := bindEs_walk es l v v0 (i + 1) (E ++ N1) N2 F R π (by simpa using h) (by rw [hF]; simp) hπ hl
      have hlen : (E ++ N1).length = E.length + p.names.length := by rw [← hn1]; simp
      rwa [hlen] at this
end

theorem lookup_find {x : String} : ∀ (F : Vals) (R : List (String × List Step)),
    F.map Prod.fst = R.map Prod.fst → match R.findIdx? (fun q => q.1 == x) with
      | some i => ∃ w, F[i]? = some (x, w) ∧ F.lookup x = some w
      | none => F.lookup x = none
  | [], [], _ => rfl
  | (y, w) :: F, (z, π) :: R, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    have ih := lookup_find (x := x) F R h2
    rw [List.findIdx?_cons, List.lookup_cons]
    by_cases hy : y = x
    · subst hy; simp
    · have h3 : (y == x) = false := by simpa using hy
      have h4 : (x == y) = false := by simpa using fun e => hy (Eq.symm e)
      simp only [h3, h4, Bool.false_eq_true, ite_false]
      cases hf : R.findIdx? (fun q => q.1 == x) with
      | none => rw [hf] at ih; simpa using ih
      | some i => rw [hf] at ih; simpa using ih
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The expression of a name yields the value of ECMAScript destructuring** (snippet.params.destructuring): let
    BindingInitialization of the pattern with the argument `v` complete with the names and values `F`. Then the
    names of `F` are those of the pattern, in order, and the expression of the name number `j`, evaluated alone
    when it is read, yields the value that `F` has for it. -/
theorem part_value {p : Pat} {v : Val} {F : Vals} (hv : A .elem = .ok v)
    (h : out A (bindP all p v []) = .ok F) : F.map Prod.fst = p.names ∧
      ∀ j x w, F[j]? = some (x, w) → out A (part (p.paths [] 0) all j) = .ok w := by
  obtain ⟨N, hN, hn⟩ := bindP_ext A all p v [] F h
  simp only [List.nil_append] at hN
  subst hN
  have he := bindP_walk A all p v v [] F F [] [] h (by simp) rfl
  refine ⟨hn, fun j => ?_⟩
  have hF : F.map Prod.fst = (p.paths [] 0).map Prod.fst := by rw [hn, paths_names]
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro x w hj
    have h1 := congrArg (·[j]?) he
    simp only [List.getElem?_map, hj, Option.map_some, List.length_nil] at h1
    cases hq : (p.paths [] 0)[j]? with
    | none => rw [hq] at h1; cases h1
    | some q =>
      obtain ⟨y, π⟩ := q
      rw [hq] at h1
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, h1⟩ := h1
      rw [part_eq hq, out_bind, out_askQ, hv, ebind_ok, h1]
      refine walk_out A π v fun s hs n hn y => ?_
      have hle := paths_before p [] 0 (by simp) j x π hq s hs n hn
      have h2 := lookup_find (x := y) (F.take n) ((p.paths [] 0).take n) (by rw [List.map_take, hF, List.map_take])
      simp only [lookP, lookF, lookE]
      split
      · rename_i i hi
        rw [hi] at h2
        obtain ⟨u, h3, h4⟩ := h2
        have hin : i < n := by
          have := (List.getElem?_eq_some_iff.mp h3).1
          simp only [List.length_take] at this; omega
        rw [List.getElem?_take_of_lt hin] at h3
        rw [ite_eq_left (by omega), h4, ih i (by omega) y u h3]; rfl
      · rename_i hi
        rw [hi] at h2
        rw [h2]; rfl

end value

/-! ## The earlier parameters -/

section shift
variable {A B : Answers} (hs : SameHeap B A) {all all' : List String} {E : Vals} {T : List String}

/-- `B` answers the names of the pattern alone as `A` does after the names `E`. -/
def Shifts (B A : Answers) (all' all : List String) (E : Vals) (T : List String) : Prop :=
  ∀ M : Vals, (∀ e ∈ M, e.1 ∈ T) → ∀ x, out B (lookE all' M x) = out A (lookE all (E ++ M) x)

theorem ebind_map {α β γ : Type} (x : Except Val α) (f : α → β) (g : β → Except Val γ) :
    (x.map f).bind g = x.bind (fun a => g (f a)) := by cases x <;> rfl
theorem map_ebind {α β γ : Type} (x : Except Val α) (f : β → γ) (g : α → Except Val β) :
    (x.bind g).map f = x.bind (fun a => (g a).map f) := by cases x <;> rfl

include hs in
theorem keyP_shift (h : Shifts B A all' all E T) {M : Vals} (hM : ∀ e ∈ M, e.1 ∈ T) (k : Pkg09ControlFlow06.Key) :
    out B (keyP (lookE all' M) k) = out A (keyP (lookE all (E ++ M)) k) := by
  cases k with
  | lit k => rfl
  | comp e =>
    simp only [keyP, out_bind, out_pure]
    exact ebind_congr (evalE_same hs (h M hM) e) fun _ => rfl

/-- The names after a part of the pattern, given that the part completes. -/
theorem shift_then {x : Except Val Vals} {y : Except Val Vals} {f g : Vals → Except Val Vals}
    (h1 : x.map (E ++ ·) = y) (h2 : ∀ M, x = .ok M → (f M).map (E ++ ·) = g (E ++ M)) :
    (x.bind f).map (E ++ ·) = y.bind g := by
  subst h1
  cases x with
  | error e => rfl
  | ok M => exact h2 M rfl

theorem names_of {M M' : Vals} {names : List String} (hM : ∀ e ∈ M, e.1 ∈ T) (hT : ∀ x ∈ names, x ∈ T)
    (h : ∃ N, M' = M ++ N ∧ N.map Prod.fst = names) : ∀ e ∈ M', e.1 ∈ T := by
  obtain ⟨N, rfl, hn⟩ := h
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hM e he
  · exact hT _ (hn ▸ List.mem_map_of_mem he)

mutual
/-- BindingInitialization of a pattern after the names `E`, and that of the pattern alone. -/
theorem bindP_shift (hs : SameHeap B A) (h : Shifts B A all' all E T) : ∀ (p : Pat) (v : Val) (M : Vals), (∀ x ∈ p.names, x ∈ T) →
    (∀ e ∈ M, e.1 ∈ T) → (out B (bindP all' p v M)).map (E ++ ·) = out A (bindP all p v (E ++ M))
  | .id x, v, M, _, _ => by simp [bindP, out_pure, Except.map]
  | .obj ps, v, M, hT, hM => by
    simp only [bindP, out_bind, map_ebind]
    refine ebind_congr ?_ fun o => bindPs_shift hs h ps o [] M hT hM
    unfold coerceP; split <;> rfl
  | .arr es, v, M, hT, hM => by
    simp only [bindP, out_bind, map_ebind]
    exact ebind_congr (listP_same hs v) fun l => bindEs_shift hs h es l 0 M hT hM
  | .dflt p e, v, M, hT, hM => by
    cases v
    case undef =>
      simp only [bindP, out_bind, map_ebind]
      exact ebind_congr (evalE_same hs (h M hM) e) fun d => bindP_shift hs h p d M hT hM
    all_goals simp only [bindP]; exact bindP_shift hs h p _ M hT hM
theorem bindPs_shift (hs : SameHeap B A) (h : Shifts B A all' all E T) : ∀ (ps : Props) (o : Val) (ks : List PKey) (M : Vals), (∀ x ∈ ps.names, x ∈ T) →
    (∀ e ∈ M, e.1 ∈ T) → (out B (bindPs all' ps o ks M)).map (E ++ ·) = out A (bindPs all ps o ks (E ++ M))
  | .nil, _, _, M, _, _ => rfl
  | .rest x, o, ks, M, _, _ => by
    simp only [bindPs, out_bind, out_pure, map_ebind]
    exact ebind_congr (ownP_same hs o) fun c => by simp [Except.map]
  | .cons k p ps, o, ks, M, hT, hM => by
    simp only [bindPs, out_bind, map_ebind]
    refine ebind_congr (keyP_shift hs h hM k) fun k' => ebind_congr (getP_same hs o k') fun v => ?_
    have hT1 : ∀ x ∈ p.names, x ∈ T := fun x hx => hT x (List.mem_append_left _ hx)
    rw [← map_ebind]
    exact shift_then (bindP_shift hs h p v M hT1 hM) fun M' h' => bindPs_shift hs h ps o _ M'
      (fun x hx => hT x (List.mem_append_right _ hx)) (names_of hM hT1 (bindP_ext B all' p v M M' h'))
theorem bindEs_shift (hs : SameHeap B A) (h : Shifts B A all' all E T) : ∀ (es : Elems) (l : Val) (i : Nat) (M : Vals), (∀ x ∈ es.names, x ∈ T) →
    (∀ e ∈ M, e.1 ∈ T) → (out B (bindEs all' es l i M)).map (E ++ ·) = out A (bindEs all es l i (E ++ M))
  | .nil, _, _, M, _, _ => rfl
  | .rest p, l, i, M, hT, hM => by simp only [bindEs]; exact bindP_shift hs h p _ M hT hM
  | .hole es, l, i, M, hT, hM => by simp only [bindEs]; exact bindEs_shift hs h es l _ M hT hM
  | .cons p es, l, i, M, hT, hM => by
    simp only [bindEs, out_bind]
    have hT1 : ∀ x ∈ p.names, x ∈ T := fun x hx => hT x (List.mem_append_left _ hx)
    exact shift_then (bindP_shift hs h p _ M hT1 hM) fun M' h' => bindEs_shift hs h es l _ M'
      (fun x hx => hT x (List.mem_append_right _ hx)) (names_of hM hT1 (bindP_ext B all' p _ M M' h'))
end
end shift

end SvelteRender.Pkg10TemplateTags09
