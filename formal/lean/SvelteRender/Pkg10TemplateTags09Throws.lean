/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: patterns whose destructuring throws, and what every part
  of the body of a snippet shows.

  * `bindP_fails`, `param_throws`, `param_completes_iff`: when BindingInitialization of the pattern throws, the
    names before a certain one still have a value, and reading this one throws the same exception
    (snippet.params.destructuring);
  * `tag_completes`, `default_tag`, `lazy_default_tag`: the render tag shows the value of a parameter
    (snippet.params.defaults, snippet.params.defaults-tdz.lazy);
  * `inner_shows`, `param_shown`, `default_follows_inner`: the same for every place in the body, at any depth in
    elements, if blocks and each blocks, for text and attachments, and after every update
    (snippet.params.defaults-reactive).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags09Reqs

namespace SvelteRender.Pkg10TemplateTags09

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers askQ evalE lookE keyP coerceP getP ownP listP bindP bindPs bindEs
  restObj dropV propOf iterate nullish typeError referenceError Pat Props Elems Step Late out out_bind out_pure
  out_ret out_askQ ebind_ok ebind_error ebind_congr ebind_assoc ebind_eq_ok bindP_ext)
open SvelteRender.Pkg10TemplateTags06 (Rd Nd In Sn Hp St Ops eval envLook openF mN mL mF uF snipNames declNames Stay
  Frag ShF ShL ShN ShA Opened Wf Below fixedL outer_read itemEnvs reach_shows frag_shows)

set_option autoImplicit false

/-! ## Patterns that bind a name in every part -/

mutual
/-- Every object and array pattern in the pattern binds a name. Without this, as in `{ a: {} }`, destructuring can
    throw although no name depends on the exception. -/
def full : Pat → Prop
  | .id _ => True
  | .obj ps => ps.names ≠ [] ∧ fullP ps
  | .arr es => es.names ≠ [] ∧ fullE es
  | .dflt p _ => full p
/-- `full` for the properties of an object pattern. -/
def fullP : Props → Prop
  | .nil => True
  | .rest _ => True
  | .cons _ p ps => full p ∧ fullP ps
/-- `full` for the elements of an array pattern. -/
def fullE : Elems → Prop
  | .nil => True
  | .rest p => full p
  | .hole es => fullE es
  | .cons p es => full p ∧ fullE es
end

theorem full_names : ∀ (p : Pat), full p → p.names ≠ []
  | .id _, _ => by simp [Pat.names]
  | .obj _, h => by simp only [full] at h; exact h.1
  | .arr _, h => by simp only [full] at h; exact h.1
  | .dflt p _, h => by simp only [full] at h; exact full_names p h

theorem ebind_eq_error {α β : Type} {x : Except Val α} {f : α → Except Val β} {e : Val}
    (h : x.bind f = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩

section fails
variable (A : Answers) (all : List String)

theorem walk_append (look : Nat → String → P Val) (ρ : List Step) : ∀ (π : List Step) (v : Val),
    out A (walk look (π ++ ρ) v) = (out A (walk look π v)).bind (fun w => out A (walk look ρ w))
  | [], v => by simp only [List.nil_append, walk, out_ret, ebind_ok]
  | t :: π, v => by
    simp only [List.cons_append, walk, out_bind, ebind_assoc]
    exact ebind_congr rfl fun w => walk_append look ρ π w

/-- The names `N` have the values at the ends of the first paths of `R`, and the next path of `R` throws `e`. -/
def Fails (F : Vals) (v0 : Val) (N : Vals) (R : List (String × List Step)) (e : Val) : Prop :=
  Ends A all F v0 N (R.take N.length) ∧
    ∃ q, R[N.length]? = some q ∧ out A (walk (lookF all F) q.2 v0) = .error e

variable {A all}

theorem Fails.left {F : Vals} {v0 e : Val} {N : Vals} {R T : List (String × List Step)} (h : Fails A all F v0 N R e) :
    Fails A all F v0 N (R ++ T) e := by
  obtain ⟨h1, q, h2, h3⟩ := h
  have hl := (List.getElem?_eq_some_iff.mp h2).1
  refine ⟨?_, q, by rw [List.getElem?_append_left hl]; exact h2, h3⟩
  rw [List.take_append_of_le_length (Nat.le_of_lt hl)]; exact h1

theorem Ends.length {F : Vals} {v0 : Val} {N : Vals} {R : List (String × List Step)} (h : Ends A all F v0 N R) :
    N.length = R.length := by
  have := congrArg List.length h
  simpa using this

theorem Fails.right {F : Vals} {v0 e : Val} {N M : Vals} {R T : List (String × List Step)} (h : Ends A all F v0 N R)
    (h' : Fails A all F v0 M T e) : Fails A all F v0 (N ++ M) (R ++ T) e := by
  obtain ⟨h1, q, h2, h3⟩ := h'
  have hl := h.length
  refine ⟨?_, q, ?_, h3⟩
  · rw [List.length_append, hl, List.take_length_add_append]; exact h.append A all h1
  · rw [List.length_append, hl, List.getElem?_append_right (by omega)]
    rw [show R.length + M.length - R.length = M.length by omega]; exact h2

/-- When all paths of a list that is not empty throw `e`, the first name does. -/
theorem Fails.first {F : Vals} {v0 e : Val} {R : List (String × List Step)} (hne : R ≠ [])
    (h : ∀ q ∈ R, out A (walk (lookF all F) q.2 v0) = .error e) : Fails A all F v0 [] R e := by
  cases R with
  | nil => exact absurd rfl hne
  | cons q R => exact ⟨rfl, q, rfl, h q (.head _)⟩

/-- An exception on the path to a part of the pattern that binds a name is that of its first name. -/
theorem Fails.path {F : Vals} {v0 e : Val} {π : List Step} {p : Pat} {n : Nat} (hp : p.names ≠ [])
    (h : out A (walk (lookF all F) π v0) = .error e) : Fails A all F v0 [] (p.paths π n) e := by
  refine .first (fun h' => hp (by rw [← paths_names p π n, h']; rfl)) fun q hq => ?_
  rw [show π = π ++ [] by simp, paths_prefix] at hq
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  simp only [walk_append, h, ebind_error]

/-- An exception of the first step of all paths of a pattern. -/
theorem Fails.step {F : Vals} {v0 v e : Val} {π : List Step} {p : Pat} {n : Nat} {S : Step → Prop} (hp : p.names ≠ [])
    (hf : ∀ q ∈ p.paths [] n, ∃ s ρ, q.2 = s :: ρ ∧ S s) (hπ : out A (walk (lookF all F) π v0) = .ok v)
    (h : ∀ s, S s → out A (stepP (lookF all F) s v) = .error e) : Fails A all F v0 [] (p.paths π n) e := by
  refine .first (fun h' => hp (by rw [← paths_names p π n, h']; rfl)) fun q hq => ?_
  rw [show π = π ++ [] by simp, paths_prefix] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨s, ρ, h1, h2⟩ := hf r hr
  simp only [walk_append, hπ, ebind_ok, h1, walk, out_bind, h s h2, ebind_error]

variable (A all)

mutual
/-- When BindingInitialization of a pattern at the end of the path `π`, after the names `E`, throws `e`, the names
    before a certain one have values, and the path of this one throws `e`. -/
theorem bindP_fails : ∀ (p : Pat) (v v0 e : Val) (E : Vals) (π : List Step), full p →
    out A (bindP all p v E) = .error e → (∀ R, out A (walk (lookF all (E ++ R)) π v0) = .ok v) →
    ∃ N, Fails A all (E ++ N) v0 N (p.paths π E.length) e
  | .id x, v, v0, e, E, π, _, h, _ => by simp only [bindP, out_pure] at h; cases h
  | .obj ps, v, v0, e, E, π, hf, h, hπ => by
    have hn := full_names _ hf
    simp only [full] at hf
    simp only [bindP, out_bind] at h
    rcases ebind_eq_error h with h | ⟨o, ho, h⟩
    · refine ⟨[], Fails.step (S := objStep) hn (obj_first ps [] _) (hπ []) fun s hs => ?_⟩
      cases s <;> simp only [objStep] at hs <;> simp only [stepP, out_bind, h, ebind_error]
    · obtain ⟨rfl, ho⟩ := coerce_ok A ho
      exact bindPs_fails ps v v0 e [] [] E π hf.2 h hπ ho (fun _ => rfl)
  | .arr es, v, v0, e, E, π, hf, h, hπ => by
    have hn := full_names _ hf
    simp only [full] at hf
    simp only [bindP, out_bind] at h
    rcases ebind_eq_error h with h | ⟨l, hl, h⟩
    · refine ⟨[], Fails.step (S := arrStep) hn (arr_first es 0 _) (hπ []) fun s hs => ?_⟩
      cases s <;> simp only [arrStep] at hs <;> simp only [stepP, out_bind, h, ebind_error]
    · exact bindEs_fails es l v v0 e 0 E π hf.2 h hπ hl
  | .dflt p d, v, v0, e, E, π, hf, h, hπ => by
    simp only [full] at hf
    simp only [Pat.paths]
    cases v
    case undef =>
      simp only [bindP, out_bind] at h
      rcases ebind_eq_error h with h | ⟨w, hw, h⟩
      · refine ⟨[], Fails.path (full_names p hf) ?_⟩
        rw [walk_step A _ (hπ [])]
        simpa [stepP, lookF] using h
      · refine bindP_fails p w v0 e E _ hf h fun R => ?_
        rw [walk_step A _ (hπ R)]
        simpa [stepP, lookF] using hw
    all_goals
      refine bindP_fails p _ v0 e E _ hf (by simpa only [bindP] using h) fun R => ?_
      rw [walk_step A _ (hπ R)]
      simp only [stepP, out_ret]
/-- `bindP_fails` for the properties of an object pattern. -/
theorem bindPs_fails : ∀ (ps : Props) (o v0 e : Val) (ks : List (Nat × Pkg09ControlFlow06.Key)) (ks' : List PKey)
    (E : Vals) (π : List Step), fullP ps → out A (bindPs all ps o ks' E) = .error e →
    (∀ R, out A (walk (lookF all (E ++ R)) π v0) = .ok o) → out A (coerceP o) = .ok o →
    (∀ R, out A (keysP (lookF all (E ++ R)) ks) = .ok ks') → ∃ N, Fails A all (E ++ N) v0 N (ps.paths π ks E.length) e
  | .nil, _, _, _, _, _, _, _, _, h, _, _, _ => by simp only [bindPs, out_pure] at h; cases h
  | .rest x, o, v0, e, ks, ks', E, π, _, h, hπ, hc, hk => by
    simp only [bindPs, out_bind, out_pure] at h
    rcases ebind_eq_error h with h | ⟨_, _, h⟩
    · refine ⟨[], Fails.first (by simp [Props.paths]) fun q hq => ?_⟩
      simp only [Props.paths, List.mem_singleton] at hq
      subst hq
      simp only [walk_step A _ (hπ []), stepP, out_bind, hc, hk [], ebind_ok, h, ebind_error]
    · cases h
  | .cons k p ps, o, v0, e, ks, ks', E, π, hf, h, hπ, hc, hk => by
    simp only [fullP] at hf
    simp only [bindPs, out_bind] at h
    simp only [Props.paths]
    have hlook : ∀ R, lookF all (E ++ R) E.length = lookE all E := fun R => by simp [lookF]
    have hstep : ∀ R, out A (walk (lookF all (E ++ R)) (π ++ [.prop E.length k]) v0) =
        (out A (keyP (lookE all E) k)).bind (fun k' => out A (getP o k')) := fun R => by
      simp only [walk_step A _ (hπ R), stepP, out_bind, hc, ebind_ok, hlook]
    rcases ebind_eq_error h with h | ⟨k', hk', h⟩
    · exact ⟨[], (Fails.path (full_names p hf.1) (by rw [hstep, h]; rfl)).left⟩
    rcases ebind_eq_error h with h | ⟨v, hv, h⟩
    · exact ⟨[], (Fails.path (full_names p hf.1) (by rw [hstep, hk']; exact h)).left⟩
    have hv' : ∀ R, out A (walk (lookF all (E ++ R)) (π ++ [.prop E.length k]) v0) = .ok v := fun R => by
      rw [hstep, hk']; exact hv
    rcases ebind_eq_error h with h | ⟨E1, h1, h⟩
    · obtain ⟨N, hN⟩ := bindP_fails p v v0 e E _ hf.1 h hv'
      exact ⟨N, hN.left⟩
    · obtain ⟨N1, rfl, hn1⟩ := bindP_ext A all p v E E1 h1
      obtain ⟨N2, h2⟩ := bindPs_fails ps o v0 e (ks ++ [(E.length, k)]) (ks' ++ [k']) (E ++ N1) π hf.2 h
        (fun R => by rw [List.append_assoc]; exact hπ _) hc
        (fun R => keysP_snoc A all (by rw [List.append_assoc, hlook]; exact hk') (by rw [List.append_assoc]; exact hk _))
      have hl : (E ++ N1).length = E.length + p.names.length := by rw [← hn1]; simp
      rw [hl, List.append_assoc] at h2
      exact ⟨N1 ++ N2, .right (bindP_walk A all p v v0 E N1 _ N2 _ h1 (by simp) (hv' _)) h2⟩
/-- `bindP_fails` for the elements of an array pattern. -/
theorem bindEs_fails : ∀ (es : Elems) (l v v0 e : Val) (i : Nat) (E : Vals) (π : List Step), fullE es →
    out A (bindEs all es l i E) = .error e → (∀ R, out A (walk (lookF all (E ++ R)) π v0) = .ok v) →
    out A (listP v) = .ok l → ∃ N, Fails A all (E ++ N) v0 N (es.paths π i E.length) e
  | .nil, _, _, _, _, _, _, _, _, h, _, _ => by simp only [bindEs, out_pure] at h; cases h
  | .rest p, l, v, v0, e, i, E, π, hf, h, hπ, hl => by
    simp only [fullE] at hf
    refine bindP_fails p _ v0 e E _ hf (by simpa only [bindEs] using h) fun R => ?_
    rw [walk_step A _ (hπ R)]; simp only [stepP, out_bind, hl, ebind_ok, out_pure]
  | .hole es, l, v, v0, e, i, E, π, hf, h, hπ, hl => by
    simp only [fullE] at hf
    exact bindEs_fails es l v v0 e (i + 1) E π hf (by simpa only [bindEs] using h) hπ hl
  | .cons p es, l, v, v0, e, i, E, π, hf, h, hπ, hl => by
    simp only [fullE] at hf
    simp only [bindEs, out_bind] at h
    simp only [Elems.paths]
    have hv' : ∀ R, out A (walk (lookF all (E ++ R)) (π ++ [.elem i]) v0) = .ok (propOf l (.idx i)) := fun R => by
      rw [walk_step A _ (hπ R)]; simp only [stepP, out_bind, hl, ebind_ok, out_pure]
    rcases ebind_eq_error h with h | ⟨E1, h1, h⟩
    · obtain ⟨N, hN⟩ := bindP_fails p _ v0 e E _ hf.1 h hv'
      exact ⟨N, hN.left⟩
    · obtain ⟨N1, rfl, hn1⟩ := bindP_ext A all p _ E E1 h1
      obtain ⟨N2, h2⟩ := bindEs_fails es l v v0 e (i + 1) (E ++ N1) π hf.2 h
        (fun R => by rw [List.append_assoc]; exact hπ _) hl
      have hl : (E ++ N1).length = E.length + p.names.length := by rw [← hn1]; simp
      rw [hl, List.append_assoc] at h2
      exact ⟨N1 ++ N2, .right (bindP_walk A all p _ v0 E N1 _ N2 _ h1 (by simp) (hv' _)) h2⟩
end

/-- The expression of a name after names that have the values `N`. -/
theorem part_walk {p : Pat} {v : Val} {N : Vals} (hv : A .elem = .ok v)
    (hE : Ends A all N v N ((p.paths [] 0).take N.length)) : ∀ j ≤ N.length, ∀ x π, (p.paths [] 0)[j]? = some (x, π) →
      out A (part (p.paths [] 0) all j) = out A (walk (lookF all N) π v) := by
  have hF : N.map Prod.fst = ((p.paths [] 0).take N.length).map Prod.fst := by
    have := congrArg (List.map Prod.fst) hE
    simpa [List.map_map, Function.comp_def] using this
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj x π hq
    rw [part_eq hq, out_bind, out_askQ, hv, ebind_ok]
    refine walk_out A π v fun s hs n hn y => ?_
    have hle := paths_before p [] 0 (by simp) j x π hq s hs n hn
    have h2 := lookup_find (x := y) (N.take n) ((p.paths [] 0).take n) (by
      rw [List.map_take, hF, ← List.map_take, List.take_take, Nat.min_eq_left (by omega)])
    simp only [lookP, lookF, lookE]
    split
    · rename_i i hi
      rw [hi] at h2
      obtain ⟨u, h3, h4⟩ := h2
      have hin : i < n := by
        have := (List.getElem?_eq_some_iff.mp h3).1
        simp only [List.length_take] at this; omega
      rw [List.getElem?_take_of_lt hin] at h3
      have h5 := congrArg (·[i]?) hE
      simp only [List.getElem?_map, h3, Option.map_some, List.getElem?_take_of_lt (show i < N.length by omega)] at h5
      cases hq' : (p.paths [] 0)[i]? with
      | none => rw [hq'] at h5; cases h5
      | some q =>
        obtain ⟨z, ρ⟩ := q
        rw [hq'] at h5
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
        rw [ite_eq_left (by omega), h4, ih i (by omega) (by omega) z ρ hq', ← h5.2]; rfl
    · rename_i hi
      rw [hi] at h2
      rw [h2]; rfl

/-- **The expressions of the names throw when ECMAScript destructuring throws** (snippet.params.destructuring): let
    BindingInitialization of the pattern with the argument `v` throw `e`. Then the expression of a certain name
    throws `e`, and those of the names before it complete. -/
theorem part_error {p : Pat} {v e : Val} (hf : full p) (hv : A .elem = .ok v)
    (h : out A (bindP all p v []) = .error e) : ∃ j x, p.names[j]? = some x ∧
      out A (part (p.paths [] 0) all j) = .error e ∧ ∀ i < j, ∃ w, out A (part (p.paths [] 0) all i) = .ok w := by
  obtain ⟨N, h1, ⟨x, π⟩, h2, h3⟩ := bindP_fails A all p v v e [] [] hf h (fun _ => rfl)
  simp only [List.nil_append, List.length_nil] at h1 h2 h3
  refine ⟨N.length, x, by rw [← paths_names p [] 0, List.getElem?_map, h2]; rfl,
    by rw [part_walk A all hv h1 _ (Nat.le_refl _) x π h2, h3], fun i hi => ?_⟩
  have hl := (List.getElem?_eq_some_iff.mp h2).1
  have h4 := List.getElem?_eq_getElem (Nat.lt_trans hi hl)
  have h5 := List.getElem?_eq_getElem hi
  have h6 := congrArg (·[i]?) h1
  simp only [List.getElem?_map, h5, Option.map_some, List.getElem?_take_of_lt hi, h4, Option.some.injEq,
    Prod.mk.injEq] at h6
  exact ⟨_, (part_walk A all hv h1 i (Nat.le_of_lt hi) _ _ h4).trans h6.2.symm⟩

end fails

/-- **[snippet.params.destructuring]**, exceptions: let the argument have the value `v`, and let BindingInitialization
    of the pattern with `v` throw `e`, for example a TypeError for a value in it that is nullish or not iterable, or
    the exception of a default value. Then reading a certain name of the pattern throws `e`; the names before it have
    values. So a body that reads all names throws what ECMAScript destructuring throws. -/
theorem param_throws (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat}
    (hp : ps[i]? = some p) (hf : full p) (E clo : Scope) (args : List (Rd Val Val)) {v e : Val}
    (hv : (argRes σ E args i).2 = .ok v)
    (hF : out (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i))) (bindP (allOf ps i) p v []) = .error e) :
    ∃ (j : Nat) (x : String), p.names[j]? = some x ∧ (envLook ops σ (scopeOf l ps E args clo) x).2 = .error e ∧
      ∀ k < j, ∀ y, p.names[k]? = some y → ∃ w, (envLook ops σ (scopeOf l ps E args clo) y).2 = .ok w := by
  obtain ⟨j, x, h1, h2, h3⟩ := part_error (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i))) (allOf ps i) hf
    (by simp only [ans, rhoOf_arg, hv]) hF
  refine ⟨j, x, h1, by rw [read_name σ l hn hp E clo args h1, rn_out]; exact h2, fun k hk y hy => ?_⟩
  obtain ⟨w, h4⟩ := h3 k hk
  exact ⟨w, by rw [read_name σ l hn hp E clo args hy, rn_out]; exact h4⟩

/-- **[snippet.params.destructuring]**: every name of the pattern can be read without an exception exactly when
    BindingInitialization of the pattern completes. -/
theorem param_completes_iff (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat}
    (hp : ps[i]? = some p) (hf : full p) (E clo : Scope) (args : List (Rd Val Val)) {v : Val}
    (hv : (argRes σ E args i).2 = .ok v) :
    (∀ x ∈ p.names, ∃ w, (envLook ops σ (scopeOf l ps E args clo) x).2 = .ok w) ↔
      ∃ F, out (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i))) (bindP (allOf ps i) p v []) = .ok F := by
  cases hF : out (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i))) (bindP (allOf ps i) p v []) with
  | error e =>
    obtain ⟨j, x, h1, h2, _⟩ := param_throws σ l hn hp hf E clo args hv hF
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => by cases h⟩
    obtain ⟨w, h3⟩ := h x (List.mem_of_getElem? h1)
    rw [h2] at h3; cases h3
  | ok F =>
    obtain ⟨h1, h2⟩ := param_destructured σ l hn hp E clo args hv hF
    refine ⟨fun _ => ⟨F, rfl⟩, fun _ x hx => ?_⟩
    rw [← h1] at hx
    obtain ⟨⟨y, w⟩, h3, rfl⟩ := List.mem_map.mp hx
    exact ⟨w, h2 y w h3⟩

/-! ## Rendering a value -/

section machine
variable {n : Nat} {E : Scope} {l : Late} {callee : Rd Val Val} {opt : Bool} {args : List (Rd Val Val)} {i : Nat}
  {ps : List Pat} {clo : Scope} {pre post : List (Nd Val)} {x : String}

/-- The render tag of a snippet whose body has the expression tag `{x}` completes when `x` has the value `v` and the
    other nodes of the body are instantiated, and `{x}` shows `v`. -/
theorem tag_completes {st : St Val} (ht : Tag l E callee opt st.toHp i ps clo pre post x) {env' : Scope} {own : List Nat}
    {h : Hp Val} (ho : openF ops (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp =
      .ok (env', own, h)) {xs ys : List (In Val)} {st1 st2 : St Val}
    (hpre : mL ops (pre.length + (n + 2)) env' pre { st with toHp := h } = .ok (xs, st1)) {v : Val}
    (hv : (envLook ops st1.cells (scopeOf l ps E args clo) x).2 = .ok v)
    (hpost : mL ops (n + 1) env' post { st1 with next := st1.next + 1 } = .ok (ys, st2)) :
    mN ops (pre.length + (n + 2) + 2) E (.render callee opt args) st =
      .ok (.blk (i + 1) [.fr env' own (xs ++ .text st1.next (ops.text v) :: ys)], st2) := by
  have h1 := outer_read ops (Pkg10TemplateTags06.openF_spec ops ho).1 ht.snip ht.decl st1.cells
  have h3 := mL_text pre n _ st1 xs hpre (e := .read x .ret) (by rw [eval_name, h1]; exact hv) hpost
  have h4 : mF ops (pre.length + (n + 2) + 1) (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) st =
      .ok (.fr env' own (xs ++ .text st1.next (ops.text v) :: ys), st2) := by
    simp only [mF, ho]
    simp only [bind, Except.bind, h3, pure, Except.pure]
  simp only [mN, ht.target]
  simp only [scopeOf] at h4
  simp only [bind, Except.bind, h4, pure, Except.pure]

/-- **[snippet.params.defaults]**, rendering: `{x}` in the body of a snippet with the parameter `x = e` shows the value
    of `e` in the snippet scope when the argument is undefined, and the argument when it has another value. -/
theorem default_tag (hn : (boundNames ps).Nodup) {k : Nat} {e : TE} (hq : ps[k]? = some (.dflt (.id x) e)) {st : St Val}
    (ht : Tag l E callee opt st.toHp i ps clo pre post x) {env' : Scope} {own : List Nat} {h : Hp Val}
    (ho : openF ops (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp = .ok (env', own, h))
    {xs ys : List (In Val)} {st1 st2 : St Val}
    (hpre : mL ops (pre.length + (n + 2)) env' pre { st with toHp := h } = .ok (xs, st1)) {u v : Val}
    (hu : (argRes st1.cells E args k).2 = .ok u)
    (hv : if u = .undef then (dfltRes l st1.cells ps (scopeOf l ps E args clo) k e).2 = .ok v else v = u)
    (hpost : mL ops (n + 1) env' post { st1 with next := st1.next + 1 } = .ok (ys, st2)) :
    mN ops (pre.length + (n + 2) + 2) E (.render callee opt args) st =
      .ok (.blk (i + 1) [.fr env' own (xs ++ .text st1.next (ops.text v) :: ys)], st2) := by
  refine tag_completes ht ho hpre ?_ hpost
  obtain ⟨h1, _, h2⟩ := default_applies st1.cells l hn hq E clo args
  by_cases h0 : u = .undef
  · subst h0; rw [h1 hu]; simpa using hv
  · rw [h2 u h0 hu, hu]; simp only [h0, ite_false] at hv; rw [hv]

/-- **[snippet.params.defaults-tdz.lazy]**, rendering, for every default value `e`: on the client outside development
    mode the render tag of a snippet with a parameter `x = e` completes whenever `e` has a value `v` in a scope in which
    every later parameter is initialized, with the unspecified values `L`; and `{x}` shows `v`. -/
theorem lazy_default_tag (L : String → Val) (hn : (boundNames ps).Nodup) {k : Nat} {e : TE}
    (hq : ps[k]? = some (.dflt (.id x) e)) {st : St Val}
    (ht : Tag (lateOf .client false L) E callee opt st.toHp i ps clo pre post x) {env' : Scope} {own : List Nat} {h : Hp Val}
    (ho : openF ops (scopeOf (lateOf .client false L) ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp =
      .ok (env', own, h)) {xs ys : List (In Val)} {st1 st2 : St Val}
    (hpre : mL ops (pre.length + (n + 2)) env' pre { st with toHp := h } = .ok (xs, st1)) {v : Val}
    (hu : (argRes st1.cells E args k).2 = .ok .undef)
    (hv : (rn .strict (rhoOf st1.cells (scopeOf (lateOf .client false L) ps E args clo) ([], .ok .undef))
      (evalE (lookE (allOf ps k) ((allOf ps k).map fun y => (y, L y))) e)).2 = .ok v)
    (hpost : mL ops (n + 1) env' post { st1 with next := st1.next + 1 } = .ok (ys, st2)) :
    mN ops (pre.length + (n + 2) + 2) E (.render callee opt args) st =
      .ok (.blk (i + 1) [.fr env' own (xs ++ .text st1.next (ops.text v) :: ys)], st2) :=
  default_tag hn hq ht ho hpre hu (by simpa [lateOf, lazy_default] using hv) hpost

end machine

/-! ## Every place in the body -/

/-- `x`, an instance of the fragment `ns`, contains the instance `K` of the fragment `N`, whose scope is `E`, in the
    content of elements, the branches of if blocks and the items of each blocks: the places of the source text of
    `ns` that are not in a snippet block. `l` are the names that are declared in between. -/
inductive Inner : List (Nd Val) → In Val → Scope → List (Nd Val) → List (In Val) → List String → Prop
  | here {ns : List (Nd Val)} {env : Scope} {own : List Nat} {ks : List (In Val)} :
      Inner ns (.fr env own ks) env ns ks (snipNames ns ++ declNames ns)
  | el {ns N kids : List (Nd Val)} {env env0 E : Scope} {own : List Nat} {ks K : List (In Val)} {j id : Nat}
      {tag tag' : String} {att : Option (Rd Val Val)} {acts acts' : List (String × Rd Val Val)}
      {a : Option (Nat × List (Pkg10TemplateTags06.Sg Val) × Val)} {k : In Val} {l : List String} :
      ns[j]? = some (.el tag att acts kids) → ks[j]? = some (.el id tag' a env0 acts' k) → Inner kids k E N K l →
      Inner ns (.fr env own ks) E N K (l ++ (snipNames ns ++ declNames ns))
  | ifb {ns N c a : List (Nd Val)} {env E : Scope} {own : List Nat} {ks K : List (In Val)} {j key : Nat}
      {t : Rd Val Val} {k : In Val} {l : List String} : ns[j]? = some (.ifb t c a) → ks[j]? = some (.blk key [k]) →
      Inner (if key = 1 then c else a) k E N K l → Inner ns (.fr env own ks) E N K (l ++ (snipNames ns ++ declNames ns))
  | each {ns N body : List (Nd Val)} {env E : Scope} {own : List Nat} {ks K xs : List (In Val)} {j key : Nat}
      {coll : Rd Val Val} {ctx : String} {idx : Option String} {k : In Val} {l : List String} :
      ns[j]? = some (.each coll ctx idx body) → ks[j]? = some (.blk key xs) → k ∈ xs → Inner body k E N K l →
      Inner ns (.fr env own ks) E N K (l ++ (ctx :: (idx.toList ++ (snipNames ns ++ declNames ns))))

theorem item_read {σ : List Val} {env E : Scope} {coll : Rd Val Val} {ctx : String} {idx : Option String} {n : Nat}
    (h : E ∈ itemEnvs ops env coll ctx idx n) {y : String} (h1 : y ≠ ctx) (h2 : y ∉ idx.toList) :
    envLook ops σ E y = envLook ops σ env y := by
  simp only [itemEnvs, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  cases idx with
  | none => simp [envLook, Ne.symm h1]
  | some z =>
    simp only [Option.toList, List.mem_singleton] at h2
    simp [envLook, Ne.symm h1, Ne.symm h2]

/-- A fragment inside an instance that shows the store `h` in the scope `S` shows it too, and a name that is not
    declared in between reads in it as in `S`. -/
theorem inner_shows {h : Hp Val} {ns N : List (Nd Val)} {x : In Val} {E : Scope} {K : List (In Val)} {l : List String}
    (hi : Inner ns x E N K l) : ∀ {S : Scope}, ShF ops h S ns x →
      ShL ops h E N K ∧ ∀ y ∉ l, ∀ σ, envLook ops σ E y = envLook ops σ S y := by
  induction hi with
  | here =>
    intro S hs
    cases hs with
    | mk h1 h2 =>
      refine ⟨h2, fun y hy σ => ?_⟩
      simp only [List.mem_append, not_or] at hy
      exact outer_read ops h1 hy.1 hy.2 σ
  | el h1 h2 _ ih =>
    intro S hs
    cases hs with
    | mk h3 h4 =>
      cases h4.get h1 h2 with
      | el _ h5 =>
        obtain ⟨a1, a2⟩ := ih h5
        refine ⟨a1, fun y hy σ => ?_⟩
        simp only [List.mem_append, not_or] at hy
        rw [a2 y hy.1 σ, outer_read ops h3 hy.2.1 hy.2.2 σ]
  | @ifb _ _ _ _ _ _ _ _ _ _ _ _ k _ h1 h2 _ ih =>
    intro S hs
    cases hs with
    | mk h3 h4 =>
      have h5 := h4.get h1 h2
      generalize hx : In.blk _ [k] = y at h5
      cases h5 with
      | @ifb _ _ _ _ v k' h6 h7 =>
        injection hx with h8 h9
        cases h9
        obtain ⟨a1, a2⟩ := ih (by rw [h8]; cases hv : ops.truthy v <;> simpa [hv] using h7)
        refine ⟨a1, fun y hy σ => ?_⟩
        simp only [List.mem_append, not_or] at hy
        rw [a2 y hy.1 σ, outer_read ops h3 hy.2.1 hy.2.2 σ]
  | each h1 h2 hm _ ih =>
    intro S hs
    cases hs with
    | mk h3 h4 =>
      cases h4.get h1 h2 with
      | each _ h5 =>
        obtain ⟨e, he, h6⟩ := h5.mem hm
        obtain ⟨a1, a2⟩ := ih h6
        refine ⟨a1, fun y hy σ => ?_⟩
        simp only [List.mem_append, List.mem_cons, not_or] at hy
        rw [a2 y hy.1 σ, item_read he hy.2.1 hy.2.2.1, outer_read ops h3 hy.2.2.2.1 hy.2.2.2.2 σ]

/-- The nodes of the fragment `N` with the instance `K` that show the name `x`, expression tags `{x}` and elements with
    the attachment `{@attach f(x)}`, show the value `v`: the text node its text, and the last run of the attachment had
    the value `v`. -/
def ShowsAt (N : List (Nd Val)) (K : List (In Val)) (x : String) (r : Except Val Val) : Prop :=
  (∀ q : Nat, N[q]? = some (.text (.read x .ret)) → ∃ v id, r = .ok v ∧ K[q]? = some (.text id (ops.text v))) ∧
    ∀ (q : Nat) (tag : String) (acts : List (String × Rd Val Val)) (kids : List (Nd Val)),
      N[q]? = some (.el tag (some (.read x .ret)) acts kids) →
      ∃ v id i t env k, r = .ok v ∧ K[q]? = some (.el id tag (some (i, t, v)) env acts k)

/-- What an instance of the body of a snippet shows for a name of a parameter, at every place of the body where the name
    is not declared again: the value that the name has in the snippet scope with the present state. With `read_name`,
    `default_applies`, `param_destructured` this is the value that the requirements give. -/
theorem param_shown {h : Hp Val} {S : Scope} {body N : List (Nd Val)} {k : In Val} (hs : ShF ops h S body k) {E : Scope}
    {K : List (In Val)} {l : List String} (hi : Inner body k E N K l) {x : String} (hx : x ∉ l) :
    ShowsAt N K x (envLook ops h.cells S x).2 := by
  obtain ⟨h1, h2⟩ := inner_shows hi hs
  have hr : (eval ops h.cells E (.read x .ret)).2 = (envLook ops h.cells S x).2 := by rw [eval_name, h2 x hx]
  refine ⟨fun q hq => ?_, fun q tag acts kids hq => ?_⟩
  all_goals
    have hlt : q < K.length := by rw [← h1.length]; exact (List.getElem?_eq_some_iff.mp hq).1
    have h3 := List.getElem?_eq_getElem hlt
    have h4 := h1.get hq h3
    generalize K[q] = y at h3 h4
  · cases h4 with
    | @text _ _ id v h5 => exact ⟨v, id, by rw [← hr]; exact h5, h3⟩
  · cases h4 with
    | @el _ _ _ _ _ id a k h5 _ =>
      cases a with
      | none => cases h5
      | some a =>
        obtain ⟨i, t, v⟩ := a
        exact ⟨v, id, i, t, _, k, by rw [← hr, show eval ops h.cells E (.read x .ret) = (t, .ok v) from h5], h3⟩

theorem ans_congr (l : Late) {ρ ρ' : String → Pkg10TemplateTags06.Res Val Val} (h : (ρ "").2 = (ρ' "").2)
    (h' : ∀ x, x ≠ "" → ρ x = ρ' x) : ans l ρ = ans l ρ' := by
  funext q
  cases q with
  | elem => exact h
  | glob x => by_cases h0 : x = "" <;> simp [ans, h0, h']
  | _ => rfl

/-- **[snippet.params.defaults-reactive]** for every pattern `q` with the default value `e` and every place in the body:
    as `default_follows`, a handler assigned any values to any state cells, the component was flushed, and the argument
    number `k` is undefined after the flush. Then the nodes and the effects of the body are the same as before, and
    every expression tag and attachment with the name number `m` of `q`, at any depth, shows the value that the name
    has when `q` is applied to the present value of `e`. -/
theorem default_follows_inner {env : Scope} {ns : List (Nd Val)} {st0 : St Val} (hw0 : Wf st0.toHp) (hb0 : Below st0.toHp env)
    {x x' : In Val} {st st' : St Val} (hr : Pkg10TemplateTags06.Reach ops env ns st0 x st) {ws : List (Nat × Val)} {n : Nat}
    (hu : uF ops n ns x (st.write ws) = .ok (x', st')) {E : Scope} {N : List (Nd Val)} {K : List (In Val)}
    (hs : Stay ops st'.toHp ns x E N K) {j : Nat} {callee : Rd Val Val} {opt : Bool} {args : List (Rd Val Val)}
    (hj : N[j]? = some (.render callee opt args)) {i : Nat} {b : Scope} {own : List Nat} {ks : List (In Val)}
    (hk : K[j]? = some (.blk (i + 1) [.fr b own ks])) (hv : (eval ops st'.cells E callee).2 = .ok (.ref i))
    {l : Late} {ps : List Pat} {body : List (Nd Val)} {clo : Scope} (hi : st'.snips[i]? = some ⟨paramsOf l ps, body, clo⟩)
    (hn : (boundNames ps).Nodup) {k : Nat} {q : Pat} {e : TE} (hp : ps[k]? = some (.dflt q e))
    (ha : (argRes st'.cells E args k).2 = .ok .undef) :
    ∃ K' ks', Frag st'.toHp ns x' E N K' ∧ K'[j]? = some (.blk (i + 1) [.fr b own ks']) ∧ fixedL ks' = fixedL ks ∧
      ∀ {E1 : Scope} {N1 : List (Nd Val)} {K1 : List (In Val)} {l1 : List String}, Inner body (.fr b own ks') E1 N1 K1 l1 →
        ∀ {m : Nat} {y : String}, q.names[m]? = some y → y ∉ l1 →
          ShowsAt N1 K1 y (rn l (rhoOf st'.cells (scopeOf l ps E args clo) (dfltRes l st'.cells ps (scopeOf l ps E args clo) k e))
            (part (q.paths [] 0) (allOf ps k) m)).2 := by
  obtain ⟨s, K', ks', a1, a2, a3, a4, _, a6⟩ :=
    Pkg10TemplateTags06.component_in_place hw0 hb0 hr hu hs hj hk hv (i := i) rfl
  rw [hi] at a1; cases a1
  refine ⟨K', ks', a2, a3, a4, fun h1 m y hy hl => ?_⟩
  have h2 := param_shown a6 h1 hl
  have h3 : (envLook ops st'.cells (scopeOf l ps E args clo) y).2 = (rn l (rhoOf st'.cells (scopeOf l ps E args clo)
      (dfltRes l st'.cells ps (scopeOf l ps E args clo) k e)) (part (q.paths [] 0) (allOf ps k) m)).2 := by
    rw [default_pattern st'.cells l hn hp E clo args hy, rn_out, rn_out]
    rw [ans_congr l (ρ' := rhoOf st'.cells (scopeOf l ps E args clo)
      (dfltRes l st'.cells ps (scopeOf l ps E args clo) k e)) ?_ fun z hz => by simp [rhoOf, hz]]
    simp only [rhoOf_arg]
    generalize argRes st'.cells E args k = r at ha
    obtain ⟨t, r⟩ := r
    simp only at ha; subst ha
    rfl
  rw [← h3]; exact h2

end SvelteRender.Pkg10TemplateTags09
