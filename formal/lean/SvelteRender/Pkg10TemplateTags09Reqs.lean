/-
  Annex D.6 (SvelteRender), package 10-template-tags-09: the requirements on snippet parameters with default
  values and binding patterns.

  `scopeOf l ps E args clo` is the scope in which the machine instantiates the body of a snippet with the
  parameters `ps`, for a render tag in the scope `E` with the arguments `args`. The theorems hold for all
  values `σ` of the state cells, so for every read, before and after any update. The names of the parameters are
  pairwise different, as in every accepted snippet block.

  * `read_name`, `default_param`, `default_pattern`, `default_applies`, `default_name`,
    `default_not_evaluated`: snippet.params.defaults;
  * `default_follows`: snippet.params.defaults-reactive;
  * `tdz_param`, `tdz_default`, `tdz_later`, `tdz_tag`: snippet.params.defaults-tdz;
  * `lazy_default`, `lazy_later`, `lazy_cause`, `lazy_tag`: snippet.params.defaults-tdz.lazy;
  * `param_destructured`, `formals_bound`: snippet.params.destructuring;
  * `nullish_param`, `nullish_tag`: snippet.params.destructuring-nullish;
  * Pkg10TemplateTags09Throws.lean: exceptions of patterns, and what every place of the body shows.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags09Binding

namespace SvelteRender.Pkg10TemplateTags09

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers askQ evalE lookE keyP coerceP getP ownP listP bindP bindEs
  restObj dropV propOf iterate nullish truthy toText typeError referenceError noSlot Pat Props Elems Step Late
  out asks strictly out_strictly out_bind out_pure out_ret out_askQ ebind_ok ebind_eq_ok SameHeap bindP_ext lookup_mem)
open SvelteRender.Pkg10TemplateTags06 (Rd Nd In Sn Hp St Ops Param paramScope paramNames eval envLook Res argOf param_read
  closure_read outer_read Opened openF mN mL mF uF sN sL sF target snipNames declNames Stay Frag ShF ShL ShN Wf
  Below fixedL fixed bndVal)

set_option autoImplicit false

abbrev Scope := Pkg10TemplateTags06.Env Val

/-! ## The parameters in the scope -/

theorem paramsOf_get (l : Late) : ∀ (ps : List Pat) (i : Nat) (p : Pat), ps[i]? = some p →
    (paramsOf l ps)[i]? = some (paramOf l ((ps.drop (i + 1)).flatMap Pat.names) p)
  | [], _, _, h => by simp at h
  | q :: ps, 0, p, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | q :: ps, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [paramsOf] using paramsOf_get l ps i p h

theorem paramsOf_drop (l : Late) : ∀ (ps : List Pat) (i : Nat), (paramsOf l ps).drop i = paramsOf l (ps.drop i)
  | [], i => by simp [paramsOf]
  | _ :: _, 0 => rfl
  | _ :: ps, i + 1 => by simpa [paramsOf] using paramsOf_drop l ps i

theorem paramOf_names (l : Late) (later : List String) (p : Pat) : (paramOf l later p).map Prod.fst = p.names := by
  rw [← paths_names p [] 0]
  simp only [paramOf, List.map_map]
  generalize p.paths [] 0 = xs
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_zipIdx]
  cases xs[i]? <;> rfl

theorem paramNames_of (l : Late) : ∀ ps : List Pat, paramNames (paramsOf l ps) = boundNames ps
  | [] => rfl
  | p :: ps => by
    have := paramNames_of l ps
    simp only [paramNames, boundNames, paramsOf, List.flatMap_cons] at this ⊢
    rw [this]; congr 1; exact paramOf_names l _ p

theorem lookup_nodup {β : Type} {x : String} {s : β} : ∀ (xs : List (String × β)) (j : Nat),
    (xs.map Prod.fst).Nodup → xs[j]? = some (x, s) → xs.lookup x = some s
  | [], _, _, h => by simp at h
  | (y, t) :: xs, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; simp [h]
  | (y, t) :: xs, j + 1, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hn
    have hx : x ≠ y := by rintro rfl; exact hn.1 (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? h))
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 hx]
    exact lookup_nodup xs j hn.2 h

theorem paramOf_lookup (l : Late) (later : List String) {p : Pat} (hn : p.names.Nodup) {j : Nat} {x : String}
    (hx : p.names[j]? = some x) :
    (paramOf l later p).lookup x = some (toRd l (part (p.paths [] 0) (p.names ++ later) j)) := by
  refine lookup_nodup _ j (by rw [paramOf_names]; exact hn) ?_
  rw [← paths_names p [] 0, List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨q, h1, h2⟩ := hx
  simp [paramOf, List.getElem?_zipIdx, h1, ← h2]

theorem scope_split (tag : Scope) : ∀ (i : Nat) (ps : List (Param Val)) (args : List (Rd Val Val)) (clo : Scope),
    paramScope ops tag ps args clo = paramScope ops tag (ps.drop i) (args.drop i)
      (paramScope ops tag (ps.take i) args clo)
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => by simp [paramScope]
  | i + 1, p :: ps, args, clo => by
    simp only [paramScope, List.take_succ_cons, List.drop_succ_cons]
    rw [scope_split tag i ps args.tail]
    simp [List.drop_tail]

section names
variable {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat} (hp : ps[i]? = some p)
include hn hp

omit hn in
theorem names_split : ∃ a, boundNames ps = a ++ (p.names ++ (ps.drop (i + 1)).flatMap Pat.names) ∧
    a = (ps.take i).flatMap Pat.names := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hp
  refine ⟨_, ?_, rfl⟩
  rw [boundNames]
  conv => lhs; rw [← List.take_append_drop i ps]
  rw [List.flatMap_append, List.drop_eq_getElem_cons h1, List.flatMap_cons, h2]

theorem names_nodup : p.names.Nodup ∧ ∀ x ∈ p.names, x ∉ (ps.drop (i + 1)).flatMap Pat.names := by
  obtain ⟨a, h1, _⟩ := names_split hp
  rw [h1] at hn
  have h2 := List.nodup_append.mp (List.nodup_append.mp hn).2.1
  exact ⟨h2.1, fun x hx hx' => h2.2.2 x hx x hx' rfl⟩

omit hn in
theorem allOf_eq : allOf ps i = p.names ++ (ps.drop (i + 1)).flatMap Pat.names := by simp [allOf, hp]
end names

/-- A name that neither the parameter number `i` nor a later one declares is read by the expressions of this
    parameter as by the body of the snippet (sec-rendersnippet step 3.b). -/
theorem early_read (σ : List Val) (l : Late) {ps : List Pat} {i : Nat} {p : Pat} (hp : ps[i]? = some p) (E clo : Scope)
    (args : List (Rd Val Val)) {x : String} (hx : x ∉ allOf ps i) :
    envLook ops σ (paramScope ops E ((paramsOf l ps).take i) args clo) x =
      envLook ops σ (scopeOf l ps E args clo) x := by
  rw [scopeOf, scope_split E i (paramsOf l ps) args clo]
  refine (closure_read ops σ E _ _ _ ?_).symm
  rw [paramsOf_drop, paramNames_of]
  rw [allOf_eq hp] at hx
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hp
  rwa [boundNames, List.drop_eq_getElem_cons h1, List.flatMap_cons, h2]

/-- **What a name of a parameter reads and yields** in the body of a snippet (sec-rendersnippet step 3.b): the
    evaluation of its own expression, which gets the argument from the scope of the render tag and reads the names
    outside of the pattern in the snippet scope itself. -/
theorem read_name (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat}
    (hp : ps[i]? = some p) (E clo : Scope) (args : List (Rd Val Val)) {j : Nat} {x : String}
    (hx : p.names[j]? = some x) :
    envLook ops σ (scopeOf l ps E args clo) x =
      rn l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i)) (part (p.paths [] 0) (allOf ps i) j) := by
  obtain ⟨h1, h2⟩ := names_nodup hn hp
  rw [scopeOf, param_read ops σ E _ args clo i _ (paramsOf_get l ps i p hp)
    (paramOf_lookup l _ h1 hx) (by
      rw [paramsOf_drop, paramNames_of]; exact h2 x (List.mem_of_getElem? hx)), ← allOf_eq hp]
  refine part_rn (all := allOf ps i) ?_ (fun y hy h0 => ?_) _ j
  · simp [envLook, bndVal, rhoOf, argRes, eval]
  · simp only [envLook, rhoOf, ite_eq_right h0, ite_eq_right (Ne.symm h0)]
    exact early_read σ l hp E clo args hy

/-! ## Default values -/

theorem default_eval (l : Late) (σ : List Val) (S : Scope) (ps : List Pat) (i : Nat) (arg : Res Val Val) (e : TE) :
    rn l (rhoOf σ S arg) (evalE (freeQ (allOf ps i)) e) = dfltRes l σ ps S i e :=
  evalE_rn (fun x => freeQ_rn (fun y _ h0 => by simp [rhoOf, h0]) x) e

/-- **[snippet.params.defaults]** for a parameter with a pattern `q` and the default value `e`, `q = e`: every name
    of the pattern reads and yields what it does for the pattern `q` alone when the argument is replaced, if it is
    undefined, by the default value, evaluated in the snippet scope (`dfltRes`). -/
theorem default_pattern (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {q : Pat}
    {e : TE} (hp : ps[i]? = some (.dflt q e)) (E clo : Scope) (args : List (Rd Val Val)) {j : Nat} {x : String}
    (hx : q.names[j]? = some x) :
    envLook ops σ (scopeOf l ps E args clo) x =
      rn l (rhoOf σ (scopeOf l ps E args clo) (orDefault (argRes σ E args i)
        (dfltRes l σ ps (scopeOf l ps E args clo) i e))) (part (q.paths [] 0) (allOf ps i) j) := by
  rw [read_name σ l hn hp E clo args hx]
  have h1 : (Pat.dflt q e).paths [] 0 = (q.paths [] 0).map (fun r => (r.1, .dflt 0 e :: r.2)) := by
    simp only [Pat.paths, List.nil_append]
    rw [show [Step.dflt 0 e] = [Step.dflt 0 e] ++ [] from rfl, paths_prefix]
    rfl
  rw [h1]
  refine part_dflt ?_ (fun y h0 => by simp [rhoOf, h0]) _ j
  rw [default_eval]; simp [rhoOf]

/-- **[snippet.params.defaults], [snippet.params.defaults-reactive]** for the parameter `a = e`: it reads the
    argument, and when the argument is undefined also what the default value reads, whose value it has; a signal
    that the default value reads is a dependency of everything in the body that reads the parameter. -/
theorem default_param (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {a : String}
    {e : TE} (hp : ps[i]? = some (.dflt (.id a) e)) (E clo : Scope) (args : List (Rd Val Val)) :
    envLook ops σ (scopeOf l ps E args clo) a =
      orDefault (argRes σ E args i) (dfltRes l σ ps (scopeOf l ps E args clo) i e) := by
  rw [default_pattern σ l hn hp E clo args (j := 0) (x := a) rfl,
    part_eq (x := a) (π := []) rfl, rn_bind, rn_elem]
  simp only [rhoOf, ite_true, walk, rn_ret]
  generalize orDefault _ _ = r
  obtain ⟨t, r | v⟩ := r <;> simp [rbind]

/-- **[snippet.params.defaults]**: when the argument is undefined, or the render tag has no such argument, the
    parameter has the value of the default value, or throws its exception. When the argument has another value, for
    example null, the parameter has this value, and nothing of the default value is evaluated: the read is exactly
    the read of the argument, whatever the default value is. -/
theorem default_applies (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {a : String}
    {e : TE} (hp : ps[i]? = some (.dflt (.id a) e)) (E clo : Scope) (args : List (Rd Val Val)) :
    ((argRes σ E args i).2 = .ok .undef → (envLook ops σ (scopeOf l ps E args clo) a).2 =
      (dfltRes l σ ps (scopeOf l ps E args clo) i e).2) ∧
    (args.length ≤ i → envLook ops σ (scopeOf l ps E args clo) a =
      dfltRes l σ ps (scopeOf l ps E args clo) i e) ∧
    ∀ v, v ≠ .undef → (argRes σ E args i).2 = .ok v →
      envLook ops σ (scopeOf l ps E args clo) a = argRes σ E args i := by
  rw [default_param σ l hn hp]
  refine ⟨fun h => ?_, fun h => ?_, fun v hv h => ?_⟩
  · generalize argRes σ E args i = r at h ⊢
    obtain ⟨t, r⟩ := r; simp only at h; subst h; rfl
  · have : argRes σ E args i = ([], .ok .undef) := by
      simp [argRes, argOf, List.getElem?_eq_none h, eval, Rd.run, ops]
    rw [this]; simp [orDefault]
  · generalize argRes σ E args i = r at h ⊢
    obtain ⟨t, r⟩ := r; simp only at h; subst h; exact orDefault_ok hv _

theorem set_split {ps : List Pat} {i : Nat} (hi : i < ps.length) (p : Pat) :
    (ps.set i p).take i = ps.take i ∧ (ps.set i p).drop (i + 1) = ps.drop (i + 1) ∧ (ps.set i p)[i]? = some p := by
  refine ⟨?_, ?_, by simp [hi]⟩
  · rw [List.take_set]; exact List.set_eq_of_length_le (by simp; omega)
  · simp [List.drop_set]

theorem paramsOf_take_set (l : Late) (p : Pat) : ∀ (ps : List Pat) (i : Nat) (_ : ((ps[i]?).map Pat.names) = some p.names),
    (paramsOf l (ps.set i p)).take i = (paramsOf l ps).take i ∧ boundNames (ps.set i p) = boundNames ps
  | [], _, h => by simp at h
  | q :: ps, 0, h => by
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h
    simp [boundNames, h]
  | q :: ps, i + 1, h => by
    obtain ⟨h1, h2⟩ := paramsOf_take_set l p ps i (by simpa using h)
    simp only [boundNames] at h2 ⊢
    simp only [List.set_cons_succ, paramsOf, List.take_succ_cons, h1, h2, List.flatMap_cons, and_self]

/-- **[snippet.params.defaults]**, "the default value is not evaluated when the argument is not undefined": every name
    of the parameter `q = e` then reads and yields exactly what it does with any other default value `e'`, for
    example one that throws or that reads other signals. -/
theorem default_not_evaluated (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {q : Pat}
    {e : TE} (hp : ps[i]? = some (.dflt q e)) (E clo : Scope) (args : List (Rd Val Val)) {v : Val} (hv : v ≠ .undef)
    (h : (argRes σ E args i).2 = .ok v) (e' : TE) {x : String} (hx : x ∈ q.names) :
    envLook ops σ (scopeOf l (ps.set i (.dflt q e')) E args clo) x = envLook ops σ (scopeOf l ps E args clo) x := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  obtain ⟨a1, a2, a3⟩ := set_split (List.getElem?_eq_some_iff.mp hp).1 (.dflt q e')
  obtain ⟨b1, b2⟩ := paramsOf_take_set l (.dflt q e') ps i (by rw [hp]; rfl)
  have ha : allOf (ps.set i (.dflt q e')) i = allOf ps i := by rw [allOf_eq a3, allOf_eq hp, a2]; rfl
  rw [default_pattern σ l (b2 ▸ hn) a3 E clo args hj, default_pattern σ l hn hp E clo args hj, ha]
  have h1 : ∀ d, orDefault (argRes σ E args i) d = argRes σ E args i := by
    intro d
    generalize argRes σ E args i = r at h ⊢
    obtain ⟨t, r⟩ := r; simp only at h; subst h; exact orDefault_ok hv d
  rw [h1, h1]
  refine part_rn (by simp [rhoOf]) (fun y hy h0 => ?_) _ j
  simp only [rhoOf, h0, ite_false]
  rw [← early_read σ l a3 E clo args (ha ▸ hy), ← early_read σ l hp E clo args hy, b1]

/-- **[snippet.params.defaults]**, "evaluated in the snippet scope": in the default value of the parameter number `i`
    a name that neither this parameter nor a later one declares, so an earlier parameter or a name of the scope
    around the snippet block, reads as in the body of the snippet; a name that this one or a later one declares is
    not initialized (sec-rendersnippet step 3.c). -/
theorem default_name (σ : List Val) (l : Late) (ps : List Pat) (S : Scope) (i : Nat) {x : String} (h0 : x ≠ "") :
    (x ∉ allOf ps i → dfltRes l σ ps S i (.var x) = envLook ops σ S x) ∧
      (x ∈ allOf ps i → dfltRes l σ ps S i (.var x) = ([], l.answer x)) := by
  simp only [dfltRes, evalE]
  constructor <;> intro h
  · have : lookE (allOf ps i) [] x = askQ (.glob x) := by simp [lookE, h]
    rw [this, rn_glob, ite_eq_right h0]; simp [rhoOf, h0]
  · have : lookE (allOf ps i) [] x = askQ (.late x) := by simp [lookE, h]
    rw [this, rn_late]

/-! ## Destructuring -/

theorem rhoOf_arg (σ : List Val) (S : Scope) (arg : Res Val Val) : rhoOf σ S arg "" = arg := by simp [rhoOf]

/-- **[snippet.params.destructuring]**: let the argument have the value `v`, and let BindingInitialization of the
    pattern with `v` (`bindP`, ECMA-262 14.3.3.3: nested patterns, default values, computed keys, rest elements),
    whose expressions are evaluated in the snippet scope, complete with the names and values `F`. Then `F` has
    exactly the names of the pattern, and each of them reads in the body as the value that `F` has for it, for all
    values `σ` of the state. -/
theorem param_destructured (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat}
    (hp : ps[i]? = some p) (E clo : Scope) (args : List (Rd Val Val)) {v : Val}
    (hv : (argRes σ E args i).2 = .ok v) {F : Vals}
    (hF : out (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i))) (bindP (allOf ps i) p v []) = .ok F) :
    F.map Prod.fst = p.names ∧
      ∀ x w, (x, w) ∈ F → (envLook ops σ (scopeOf l ps E args clo) x).2 = .ok w := by
  obtain ⟨h1, h2⟩ := part_value (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args i))) (allOf ps i)
    (by simp only [ans, rhoOf_arg, hv]) hF
  refine ⟨h1, fun x w hm => ?_⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
  rw [read_name σ l hn hp E clo args (j := j) (by rw [← h1, List.getElem?_map, hj]; rfl), rn_out]
  exact h2 j x w hj

/-- The parameters of a function as the elements of an array pattern: ECMAScript binds the FormalParameters with
    IteratorBindingInitialization of the list of arguments (ECMA-262 8.6.3, 10.2.11). -/
def formals : List Pat → Elems
  | [] => .nil
  | p :: ps => .cons p (formals ps)

theorem heap_same (l : Late) (ρ ρ' : String → Res Val Val) : SameHeap (ans l ρ) (ans l ρ') :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **[snippet.params.destructuring], [snippet.params.defaults]** for all parameters together: let the arguments
    have the values `vs`, and let an ECMAScript function with the parameters `ps`, whose scope is the one that the
    snippet closes over, bind its parameters to `vs` (FunctionDeclarationInstantiation) with the names and values
    `F`. Then `F` has exactly the names of the parameters, and each of them reads in the body as its value in `F`,
    for all values `σ` of the state. The hypothesis `h0`: no identifier is empty. -/
theorem formals_bound (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) (h0 : "" ∉ boundNames ps)
    (E clo : Scope) (args : List (Rd Val Val)) {vs : List Val}
    (hv : ∀ i, i < ps.length → (argRes σ E args i).2 = .ok ((vs[i]?).getD .undef)) {F : Vals}
    (hF : out (ans l (rhoOf σ clo ([], .ok .undef))) (bindEs (boundNames ps) (formals ps) (.arr vs) 0 []) = .ok F) :
    F.map Prod.fst = boundNames ps ∧
      ∀ x w, (x, w) ∈ F → (envLook ops σ (scopeOf l ps E args clo) x).2 = .ok w := by
  have key : ∀ (qs pre : List Pat) (M : Vals), ps = pre ++ qs → M.map Prod.fst = boundNames pre →
      (∀ x w, (x, w) ∈ M → (envLook ops σ (scopeOf l ps E args clo) x).2 = .ok w) →
      out (ans l (rhoOf σ clo ([], .ok .undef))) (bindEs (boundNames ps) (formals qs) (.arr vs) pre.length M) = .ok F →
      F.map Prod.fst = boundNames ps ∧
        ∀ x w, (x, w) ∈ F → (envLook ops σ (scopeOf l ps E args clo) x).2 = .ok w := by
    intro qs
    induction qs with
    | nil =>
      intro pre M he hM hS h
      simp only [formals, bindEs, out_pure, Except.ok.injEq] at h
      subst h
      simp only [List.append_nil] at he
      subst he
      exact ⟨hM, hS⟩
    | cons p qs ih =>
      intro pre M he hM hS h
      simp only [formals, bindEs, out_bind] at h
      obtain ⟨M1, h1, h⟩ := ebind_eq_ok h
      obtain ⟨N, rfl, hN⟩ := bindP_ext _ _ p _ M M1 h1
      have hp : ps[pre.length]? = some p := by rw [he]; simp
      have hall : allOf ps pre.length = p.names ++ boundNames qs := by
        rw [allOf_eq hp, he, boundNames]
        have : (pre ++ p :: qs).drop (pre.length + 1) = qs := by
          rw [show pre ++ p :: qs = (pre ++ [p]) ++ qs by simp, show pre.length + 1 = (pre ++ [p]).length by simp,
            List.drop_left]
        rw [this]
      have hb : boundNames ps = boundNames pre ++ (p.names ++ boundNames qs) := by rw [he]; simp [boundNames]
      have hd := hn
      rw [hb] at hd
      have hd2 := (List.nodup_append.mp hd).2.2
      have harg := hv pre.length (by rw [he]; simp)
      have hS' : ∀ x, x ∉ boundNames ps → envLook ops σ (scopeOf l ps E args clo) x = envLook ops σ clo x :=
        fun x hx => closure_read ops σ E _ args clo (by rw [paramNames_of]; exact hx)
      have hsh : Shifts (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args pre.length)))
          (ans l (rhoOf σ clo ([], .ok .undef))) (allOf ps pre.length) (boundNames ps) M p.names := by
        intro M' hM' x
        by_cases hx : x ∈ boundNames pre
        · have h2 : M'.lookup x = none := by
            cases h3 : M'.lookup x with
            | none => rfl
            | some w =>
              exact absurd rfl (hd2 x hx x (List.mem_append_left _ (hM' _ (lookup_mem h3))))
          have h3 : ∃ w, M.lookup x = some w := by
            rw [← hM] at hx
            obtain ⟨⟨y, w⟩, h4, rfl⟩ := List.mem_map.mp hx
            obtain ⟨j, h5⟩ := List.getElem?_of_mem h4
            exact ⟨w, lookup_nodup M j (by rw [hM]; exact (List.nodup_append.mp hd).1) h5⟩
          obtain ⟨w, h3⟩ := h3
          have h4 : x ∉ allOf ps pre.length := by rw [hall]; exact fun h => hd2 x hx x h rfl
          have h5 : x ≠ "" := fun h => h0 (by rw [hb, ← h]; exact List.mem_append_left _ hx)
          simp only [lookE, h2, List.lookup_append, h3, Option.some_or]
          simp only [List.contains_eq_mem, h4, decide_false, Bool.false_eq_true, ite_false, out_askQ, ans, h5, rhoOf,
            out_ret]
          exact hS x w (lookup_mem h3)
        · have h2 : M.lookup x = none := by
            cases h3 : M.lookup x with
            | none => rfl
            | some w => exact absurd (hM ▸ List.mem_map_of_mem (f := Prod.fst) (lookup_mem h3)) hx
          simp only [lookE, List.lookup_append, h2, Option.none_or]
          cases M'.lookup x with
          | some w => rfl
          | none =>
            have h3 : (x ∈ allOf ps pre.length) ↔ x ∈ boundNames ps := by
              rw [hall, hb, List.mem_append (s := boundNames pre)]; simp [hx]
            simp only [List.contains_eq_mem, h3]
            by_cases h4 : x ∈ boundNames ps
            · simp only [h4, decide_true, ite_true, out_askQ, ans]
            · simp only [h4, decide_false, Bool.false_eq_true, ite_false, out_askQ, ans, rhoOf, hS' x h4]
              split <;> rfl
      have h2 := bindP_shift (heap_same _ _ _) hsh p (propOf (.arr vs) (.idx pre.length)) []
        (fun _ h => h) (by simp)
      rw [List.append_nil, h1] at h2
      have h3 : out (ans l (rhoOf σ (scopeOf l ps E args clo) (argRes σ E args pre.length)))
          (bindP (allOf ps pre.length) p ((vs[pre.length]?).getD .undef) []) = .ok N := by
        simp only [propOf] at h2
        generalize out _ (bindP (allOf ps pre.length) p _ []) = r at h2 ⊢
        cases r with
        | error e => cases h2
        | ok N' => simp only [Except.map, Except.ok.injEq, List.append_cancel_left_eq] at h2; rw [h2]
      obtain ⟨h4, h5⟩ := param_destructured σ l hn hp E clo args harg h3
      refine ih (pre ++ [p]) (M ++ N) (by rw [he]; simp) (by rw [List.map_append, hM, hN]; simp [boundNames])
        (fun x w hm => (List.mem_append.mp hm).elim (hS x w) (h5 x w)) ?_
      simpa using h
  exact key ps [] [] rfl rfl (by simp) hF

/-! ## Nullish arguments -/

/-- A step into an object. -/
def objStep : Step → Prop | .prop _ _ => True | .rest _ => True | _ => False
/-- A step into the values of an iterator. -/
def arrStep : Step → Prop | .elem _ => True | .elems _ => True | _ => False

theorem prefix_first {p : Pat} {s : Step} {n : Nat} : ∀ q ∈ p.paths [s] n, ∃ ρ, q.2 = s :: ρ := by
  intro q hq
  rw [show [s] = [s] ++ [] from rfl, paths_prefix] at hq
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨r.2, rfl⟩

theorem obj_first : ∀ (ps : Props) (ks : List (Nat × Pkg09ControlFlow06.Key)) (n : Nat), ∀ q ∈ ps.paths [] ks n,
    ∃ s ρ, q.2 = s :: ρ ∧ objStep s
  | .nil, _, _, _, h => by simp [Props.paths] at h
  | .rest x, ks, _, _, h => by simp only [Props.paths, List.mem_singleton] at h; subst h; exact ⟨_, _, rfl, trivial⟩
  | .cons k p ps, ks, n, q, h => by
    simp only [Props.paths, List.nil_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨ρ, h⟩ := prefix_first q h; exact ⟨_, ρ, h, trivial⟩
    · exact obj_first ps _ _ q h

theorem arr_first : ∀ (es : Elems) (i n : Nat), ∀ q ∈ es.paths [] i n, ∃ s ρ, q.2 = s :: ρ ∧ arrStep s
  | .nil, _, _, _, h => by simp [Elems.paths] at h
  | .rest p, i, n, q, h => by obtain ⟨ρ, h⟩ := prefix_first q h; exact ⟨_, ρ, h, trivial⟩
  | .hole es, i, n, q, h => arr_first es (i + 1) n q h
  | .cons p es, i, n, q, h => by
    simp only [Elems.paths, List.nil_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨ρ, h⟩ := prefix_first q h; exact ⟨_, ρ, h, trivial⟩
    · exact arr_first es _ _ q h

/-- Whether a parameter is an object pattern or an array pattern without a default value. -/
def isPattern : Pat → Bool
  | .obj _ => true
  | .arr _ => true
  | _ => false

/-- **[snippet.params.destructuring-nullish]**: the parameter number `i` is an object pattern or an array pattern
    without a default value, and its argument is undefined or null. Then reading any name of the pattern throws a
    TypeError, on the server and on the client, in both modes (any `l`): nothing else of the pattern, for example a
    default value or a computed key in it, is evaluated before. The exception is the one of BindingInitialization of
    the pattern in ECMAScript. -/
theorem nullish_param (σ : List Val) (l : Late) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat}
    (hp : ps[i]? = some p) (hi : isPattern p = true) (E clo : Scope) (args : List (Rd Val Val)) {v : Val}
    (hv : (argRes σ E args i).2 = .ok v) (hu : nullish v = true) :
    (∀ x ∈ p.names, envLook ops σ (scopeOf l ps E args clo) x = ((argRes σ E args i).1, .error typeError)) ∧
      ∀ (A : Answers) (all : List String), out A (bindP all p v []) = .error typeError := by
  constructor
  · intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    rw [read_name σ l hn hp E clo args hj]
    have h1 := hj
    rw [← paths_names p [] 0, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨⟨y, π⟩, h2, _⟩ := h1
    rw [part_eq h2, rn_bind, rn_elem, rhoOf_arg]
    generalize argRes σ E args i = r at hv ⊢
    obtain ⟨t, r⟩ := r
    simp only at hv; subst hv
    rw [rbind_ok]
    have h3 : ∃ s ρ, π = s :: ρ ∧ (objStep s ∨ arrStep s) := by
      cases p with
      | id => cases hi
      | dflt => cases hi
      | obj ps => obtain ⟨s, ρ, h, h'⟩ := obj_first ps [] 0 _ (List.mem_of_getElem? h2); exact ⟨s, ρ, h, .inl h'⟩
      | arr es => obtain ⟨s, ρ, h, h'⟩ := arr_first es 0 0 _ (List.mem_of_getElem? h2); exact ⟨s, ρ, h, .inr h'⟩
    obtain ⟨s, ρ, rfl, h4⟩ := h3
    have h5 : ∀ look, rn l (rhoOf σ (scopeOf l ps E args clo) (t, .ok v)) (stepP look s v) = ([], .error typeError) := by
      intro look
      cases s <;> simp only [objStep, arrStep, or_self, or_true, or_false] at h4 <;>
        cases v <;> first | rfl | cases hu
    simp only [walk, rn_bind, h5]
    simp [rbind]
  · intro A all
    cases p with
    | id => cases hi
    | dflt => cases hi
    | obj ps => cases v <;> first | rfl | cases hu
    | arr es => cases v <;> first | rfl | cases hu

/-- A parameter without an argument has the argument undefined (snippet.params.values). -/
theorem arg_missing (σ : List Val) (E : Scope) {args : List (Rd Val Val)} {i : Nat} (h : args.length ≤ i) :
    argRes σ E args i = ([], .ok .undef) := by
  simp [argRes, argOf, List.getElem?_eq_none h, eval, Rd.run, ops]

/-! ## Names that are not initialized -/

theorem strictly_ans (L : String → Val) (ρ : String → Res Val Val) :
    strictly (ans (.lenient L) ρ) = ans .strict ρ := by funext q; cases q <;> rfl

/-- **[snippet.params.defaults-tdz]**, for every default value and computed key in a parameter, at any depth: when the
    evaluation of the name `x` asks for a name `y` that is not initialized, that is one of a later parameter or one
    that the same pattern declares later, then on the server and in development mode reading `x` throws a
    ReferenceError. (`L` gives values with which the evaluation could go on; the first such name decides.) -/
theorem tdz_param (σ : List Val) (L : String → Val) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {p : Pat}
    (hp : ps[i]? = some p) (E clo : Scope) (args : List (Rd Val Val)) {j : Nat} {x : String}
    (hx : p.names[j]? = some x)
    (h : ∃ y, .late y ∈ asks (ans (.lenient L) (rhoOf σ (scopeOf .strict ps E args clo) (argRes σ E args i)))
      (part (p.paths [] 0) (allOf ps i) j)) :
    (envLook ops σ (scopeOf .strict ps E args clo) x).2 = .error referenceError := by
  rw [read_name σ .strict hn hp E clo args hx, rn_out, ← strictly_ans L]
  exact (out_strictly _ _).1 h

/-- **[snippet.params.defaults-tdz]** for a parameter `q = e` whose argument is undefined: when the evaluation of `e`
    in the snippet scope asks for a name `y` that is not initialized, for example a parameter that follows,
    then on the server and in development mode reading any name of the parameter throws a ReferenceError. -/
theorem tdz_default (σ : List Val) (L : String → Val) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {q : Pat}
    {e : TE} (hp : ps[i]? = some (.dflt q e)) (E clo : Scope) (args : List (Rd Val Val))
    (hu : (argRes σ E args i).2 = .ok .undef)
    (h : ∃ y, .late y ∈ asks (ans (.lenient L) (rhoOf σ (scopeOf .strict ps E args clo) ([], .ok .undef)))
      (evalE (lookE (allOf ps i) []) e)) {x : String} (hx : x ∈ q.names) :
    (envLook ops σ (scopeOf .strict ps E args clo) x).2 = .error referenceError := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  have h1 : (dfltRes .strict σ ps (scopeOf .strict ps E args clo) i e).2 = .error referenceError := by
    rw [dfltRes, rn_out, ← strictly_ans L]; exact (out_strictly _ _).1 h
  rw [default_pattern σ .strict hn hp E clo args hj]
  have h2 := hj
  rw [← paths_names q [] 0, List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨⟨y, π⟩, h3, _⟩ := h2
  rw [part_eq h3, rn_bind, rn_elem, rhoOf_arg]
  generalize dfltRes .strict σ ps (scopeOf .strict ps E args clo) i e = d at h1 ⊢
  generalize argRes σ E args i = r at hu ⊢
  obtain ⟨t, r⟩ := r; obtain ⟨s, d⟩ := d
  simp only at hu h1; subst hu; subst h1
  rfl

/-- **[snippet.params.defaults-tdz]** for `{#snippet f(q = y, ..., y, ...)}`: a default value that is a name of a
    later parameter (or of `q` itself) always throws a ReferenceError when it is used, on the server and in
    development mode, whatever the later parameter is. -/
theorem tdz_later (σ : List Val) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat} {q : Pat}
    {y : String} (hp : ps[i]? = some (.dflt q (.var y))) (hy : y ∈ allOf ps i) (E clo : Scope)
    (args : List (Rd Val Val)) (hu : (argRes σ E args i).2 = .ok .undef) {x : String} (hx : x ∈ q.names) :
    (envLook ops σ (scopeOf .strict ps E args clo) x).2 = .error referenceError := by
  refine tdz_default σ (fun _ => .undef) hn hp E clo args hu ⟨y, ?_⟩ hx
  have : lookE (allOf ps i) [] y = askQ (.late y) := by simp [lookE, hy]
  simp only [evalE, this]
  simp [askQ, asks]

/-- **[snippet.params.defaults-tdz.lazy]**: on the client outside development mode a default value `e` is evaluated as
    if every name `y` that is not initialized were initialized with a value `L y`: the right side is the
    evaluation of `e` with these values, where the mode does not matter (`.strict`), as no name in it is
    uninitialized. So no read of a later parameter throws. -/
theorem lazy_default (σ : List Val) (L : String → Val) (ps : List Pat) (S : Scope) (i : Nat) (e : TE) :
    dfltRes (.lenient L) σ ps S i e =
      rn .strict (rhoOf σ S ([], .ok .undef)) (evalE (lookE (allOf ps i) ((allOf ps i).map fun y => (y, L y))) e) := by
  refine evalE_rn (fun x => ?_) e
  have key : ∀ all : List String, (all.map fun y => (y, L y)).lookup x = if x ∈ all then some (L x) else none := by
    intro all
    induction all with
    | nil => simp
    | cons a all ih =>
      rw [List.map_cons, List.lookup_cons, ih]
      by_cases h : x = a
      · subst h; simp
      · rw [beq_eq_false_iff_ne.2 h]; simp [h]
  simp only [lookE, List.lookup_nil, key]
  by_cases h : x ∈ allOf ps i
  · simp only [h, List.contains_eq_mem, decide_true, ite_true, rn_late, rn_ret]; rfl
  · simp only [h, List.contains_eq_mem, decide_false, Bool.false_eq_true, ite_false, rn_glob]

/-- **[snippet.params.defaults-tdz.lazy]** for `{#snippet f(a = y, ..., y, ...)}`: reading `a` yields the unspecified
    value, and no exception. -/
theorem lazy_later (σ : List Val) (L : String → Val) {ps : List Pat} (hn : (boundNames ps).Nodup) {i : Nat}
    {a y : String} (hp : ps[i]? = some (.dflt (.id a) (.var y))) (hy : y ∈ allOf ps i) (h0 : y ≠ "") (E clo : Scope)
    (args : List (Rd Val Val)) (hu : (argRes σ E args i).2 = .ok .undef) :
    (envLook ops σ (scopeOf (.lenient L) ps E args clo) a).2 = .ok (L y) := by
  rw [(default_applies σ (.lenient L) hn hp E clo args).1 hu, (default_name σ _ ps _ i h0).2 hy]; rfl

/-- The question whose answer is the exception of a computation, if it does not throw itself. -/
def cause {α : Type} (A : Answers) : P α → Option Q
  | .ret _ => none
  | .throw _ => none
  | .note _ k => cause A k
  | .ask q k => match A q with
    | .ok v => cause A (k v)
    | .error _ => some q

/-- **[snippet.params.defaults-tdz.lazy]** for every name of every parameter, at any depth: when reading it throws on the
    client outside development mode, the exception is not that of a read of a name that is not initialized. -/
theorem lazy_cause {α : Type} (L : String → Val) (ρ : String → Res Val Val) (y : String) : ∀ m : P α,
    cause (ans (.lenient L) ρ) m ≠ some (.late y)
  | .ret _ => nofun
  | .throw _ => nofun
  | .note _ k => lazy_cause L ρ y k
  | .ask q k => by
    simp only [cause]
    split
    · exact lazy_cause L ρ y _
    · rename_i h
      intro h'
      cases h'
      simp [ans, Late.answer] at h

/-! ## Rendering -/

section machine
variable {n : Nat} {E : Scope}

theorem mL_cons (env : Scope) (nd : Nd Val) (ns : List (Nd Val)) (st : St Val) :
    mL ops (n + 1) env (nd :: ns) st = (mN ops n env nd st).bind fun r =>
      (mL ops n env ns r.2).bind fun s => .ok (r.1 :: s.1, s.2) := by
  simp only [mL]; rfl

theorem sL_cons (env : Scope) (nd : Nd Val) (ns : List (Nd Val)) (h : Hp Val) :
    sL ops (n + 1) env (nd :: ns) h = (sN ops n env nd h).bind fun r =>
      (sL ops n env ns r.2).bind fun s => .ok (r.1 ++ s.1, s.2) := by
  simp only [sL]; rfl

/-- An expression tag after nodes that are instantiated, on the client: its exception stops the instantiation. -/
theorem mL_throws {env : Scope} {e : Rd Val Val} {post : List (Nd Val)} {err : Val} : ∀ (pre : List (Nd Val)) (n : Nat)
    (st st1 : St Val) (xs : List (In Val)), mL ops n env pre st = .ok (xs, st1) → pre.length + 2 ≤ n →
    (eval ops st1.cells env e).2 = .error err → mL ops n env (pre ++ .text e :: post) st = .error (.js err)
  | [], n + 2, st, st1, xs, h, _, he => by
    simp only [mL, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rw [List.nil_append, mL_cons]
    simp only [mN, Pkg10TemplateTags06.lift, he]; rfl
  | nd :: pre, n + 1, st, st1, xs, h, hl, he => by
    rw [mL_cons] at h
    rw [List.cons_append, mL_cons]
    simp only [List.length_cons] at hl
    cases h1 : mN ops n env nd st with
    | error x => rw [h1] at h; cases h
    | ok r =>
      rw [h1] at h
      simp only [Except.bind] at h ⊢
      cases h2 : mL ops n env pre r.2 with
      | error x => rw [h2] at h; cases h
      | ok s =>
        rw [h2] at h
        cases h
        rw [mL_throws pre n r.2 _ s.1 h2 (by omega) he]

/-- An expression tag after nodes that are output, on the server. -/
theorem sL_throws {env : Scope} {e : Rd Val Val} {post : List (Nd Val)} {err : Val} : ∀ (pre : List (Nd Val)) (n : Nat)
    (h h1 : Hp Val) (xs : List Pkg10TemplateTags06.Ht), sL ops n env pre h = .ok (xs, h1) → pre.length + 2 ≤ n →
    (eval ops h1.cells env e).2 = .error err → sL ops n env (pre ++ .text e :: post) h = .error (.js err)
  | [], n + 2, st, st1, xs, h, _, he => by
    simp only [sL, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rw [List.nil_append, sL_cons]
    simp only [sN, Pkg10TemplateTags06.lift, he]; rfl
  | nd :: pre, n + 1, st, st1, xs, h, hl, he => by
    rw [sL_cons] at h
    rw [List.cons_append, sL_cons]
    simp only [List.length_cons] at hl
    cases h1 : sN ops n env nd st with
    | error x => rw [h1] at h; cases h
    | ok r =>
      rw [h1] at h
      simp only [Except.bind] at h ⊢
      cases h2 : sL ops n env pre r.2 with
      | error x => rw [h2] at h; cases h
      | ok s =>
        rw [h2] at h
        cases h
        rw [sL_throws pre n r.2 _ s.1 h2 (by omega) he]

theorem eval_name {σ : List Val} {env : Scope} {x : String} : eval ops σ env (.read x .ret) = envLook ops σ env x := by
  simp only [eval, Rd.run]
  generalize envLook ops σ env x = r
  obtain ⟨t, r | v⟩ := r <;> simp

/-- The snippet that a render tag shows, its parameters and its body: `{@render callee(args)}` evaluates to the snippet
    number `i` with the parameters `ps`, the body `pre {x} post` and the scope `clo`, and the body does not declare
    `x` again. -/
structure Tag (l : Late) (E : Scope) (callee : Rd Val Val) (opt : Bool) (h : Hp Val) (i : Nat) (ps : List Pat) (clo : Scope)
    (pre post : List (Nd Val)) (x : String) : Prop where
  target : target ops h E callee opt = .ok (some (i, ⟨paramsOf l ps, pre ++ .text (.read x .ret) :: post, clo⟩))
  snip : x ∉ snipNames (pre ++ .text (.read x .ret) :: post)
  decl : x ∉ declNames (pre ++ .text (.read x .ret) :: post)

variable {l : Late} {callee : Rd Val Val} {opt : Bool} {args : List (Rd Val Val)} {i : Nat} {ps : List Pat} {clo : Scope}
  {pre post : List (Nd Val)} {x : String}

/-- **An exception of a parameter is the exception of the render tag** on the client: the nodes before `{x}` in the body
    are instantiated, and reading the name `x` of a parameter then throws `err`. So the render tag throws `err`. -/
theorem tag_throws {st : St Val} (ht : Tag l E callee opt st.toHp i ps clo pre post x) {env' : Scope} {own : List Nat}
    {h : Hp Val} (ho : openF ops (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp = .ok (env', own, h))
    {xs : List (In Val)} {st1 : St Val} (hp : mL ops n env' pre { st with toHp := h } = .ok (xs, st1))
    (hl : pre.length + 2 ≤ n) {err : Val} (he : (envLook ops st1.cells (scopeOf l ps E args clo) x).2 = .error err) :
    mN ops (n + 2) E (.render callee opt args) st = .error (.js err) := by
  have h1 := outer_read ops (Pkg10TemplateTags06.openF_spec ops ho).1 ht.snip ht.decl st1.cells
  have h2 := mL_throws (post := post) pre n _ st1 xs hp hl (e := .read x .ret) (by rw [eval_name, h1]; exact he)
  have h3 : mF ops (n + 1) (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) st = .error (.js err) := by
    simp only [mF, ho]
    simp only [bind, Except.bind, h2]
  simp only [mN, ht.target]
  simp only [scopeOf] at h3
  simp only [bind, Except.bind, h3]

/-- `tag_throws` on the server. -/
theorem server_throws {h0 : Hp Val} (ht : Tag l E callee opt h0 i ps clo pre post x) {env' : Scope} {own : List Nat}
    {h : Hp Val} (ho : openF ops (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) h0 = .ok (env', own, h))
    {xs : List Pkg10TemplateTags06.Ht} {h1 : Hp Val} (hp : sL ops n env' pre h = .ok (xs, h1))
    (hl : pre.length + 2 ≤ n) {err : Val} (he : (envLook ops h1.cells (scopeOf l ps E args clo) x).2 = .error err) :
    sN ops (n + 2) E (.render callee opt args) h0 = .error (.js err) := by
  have h2 := outer_read ops (Pkg10TemplateTags06.openF_spec ops ho).1 ht.snip ht.decl h1.cells
  have h3 := sL_throws (post := post) pre n _ h1 xs hp hl (e := .read x .ret) (by rw [eval_name, h2]; exact he)
  have h4 : sF ops (n + 1) (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) h0 = .error (.js err) := by
    simp only [sF, ho]
    simp only [bind, Except.bind, h3]
  simp only [sN, ht.target]
  simp only [scopeOf] at h4
  simp only [bind, Except.bind, h4]

/-- **[snippet.params.defaults-tdz]**, rendering: a render tag of a snippet whose body shows the name `x` of a parameter
    `q = e` without an argument value, where the evaluation of `e` asks for a parameter that follows, throws a
    ReferenceError, on the client in development mode and on the server. -/
theorem tdz_tag (side : Side) (dev : Bool) (hs : side = .server ∨ dev = true) (L L' : String → Val)
    (hn : (boundNames ps).Nodup) {k : Nat} {q : Pat} {e : TE} (hq : ps[k]? = some (.dflt q e)) (hx : x ∈ q.names) :
    (∀ {st : St Val} {env' : Scope} {own : List Nat} {h : Hp Val} {xs : List (In Val)} {st1 : St Val},
      Tag (lateOf side dev L) E callee opt st.toHp i ps clo pre post x →
      openF ops (scopeOf (lateOf side dev L) ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp = .ok (env', own, h) →
      mL ops n env' pre { st with toHp := h } = .ok (xs, st1) → pre.length + 2 ≤ n →
      (argRes st1.cells E args k).2 = .ok .undef →
      (∃ y, .late y ∈ asks (ans (.lenient L') (rhoOf st1.cells (scopeOf (lateOf side dev L) ps E args clo) ([], .ok .undef)))
        (evalE (lookE (allOf ps k) []) e)) →
      mN ops (n + 2) E (.render callee opt args) st = .error (.js referenceError)) ∧
    (∀ {h0 : Hp Val} {env' : Scope} {own : List Nat} {h : Hp Val} {xs : List Pkg10TemplateTags06.Ht} {h1 : Hp Val},
      Tag (lateOf side dev L) E callee opt h0 i ps clo pre post x →
      openF ops (scopeOf (lateOf side dev L) ps E args clo) (pre ++ .text (.read x .ret) :: post) h0 = .ok (env', own, h) →
      sL ops n env' pre h = .ok (xs, h1) → pre.length + 2 ≤ n →
      (argRes h1.cells E args k).2 = .ok .undef →
      (∃ y, .late y ∈ asks (ans (.lenient L') (rhoOf h1.cells (scopeOf (lateOf side dev L) ps E args clo) ([], .ok .undef)))
        (evalE (lookE (allOf ps k) []) e)) →
      sN ops (n + 2) E (.render callee opt args) h0 = .error (.js referenceError)) := by
  have hl : lateOf side dev L = .strict := by
    rcases hs with rfl | rfl
    · rfl
    · cases side <;> rfl
  rw [hl]
  exact ⟨fun ht ho hp hle hu hy => tag_throws ht ho hp hle (tdz_default _ L' hn hq E clo args hu hy hx),
    fun ht ho hp hle hu hy => server_throws ht ho hp hle (tdz_default _ L' hn hq E clo args hu hy hx)⟩

/-- **[snippet.params.destructuring-nullish]**, rendering: a render tag of a snippet whose body shows a name of a
    destructuring pattern without a default value, whose argument is undefined, null or missing, throws a TypeError,
    on the client and on the server, in both modes. -/
theorem nullish_tag (hn : (boundNames ps).Nodup) {k : Nat} {q : Pat} (hq : ps[k]? = some q) (hi : isPattern q = true)
    (hx : x ∈ q.names) {v : Val} (hu : nullish v = true) :
    (∀ {st : St Val} {env' : Scope} {own : List Nat} {h : Hp Val} {xs : List (In Val)} {st1 : St Val},
      Tag l E callee opt st.toHp i ps clo pre post x →
      openF ops (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp = .ok (env', own, h) →
      mL ops n env' pre { st with toHp := h } = .ok (xs, st1) → pre.length + 2 ≤ n →
      (argRes st1.cells E args k).2 = .ok v →
      mN ops (n + 2) E (.render callee opt args) st = .error (.js typeError)) ∧
    (∀ {h0 : Hp Val} {env' : Scope} {own : List Nat} {h : Hp Val} {xs : List Pkg10TemplateTags06.Ht} {h1 : Hp Val},
      Tag l E callee opt h0 i ps clo pre post x →
      openF ops (scopeOf l ps E args clo) (pre ++ .text (.read x .ret) :: post) h0 = .ok (env', own, h) →
      sL ops n env' pre h = .ok (xs, h1) → pre.length + 2 ≤ n → (argRes h1.cells E args k).2 = .ok v →
      sN ops (n + 2) E (.render callee opt args) h0 = .error (.js typeError)) :=
  ⟨fun ht ho hp hle hv => tag_throws ht ho hp hle (by
      rw [(nullish_param _ l hn hq hi E clo args hv hu).1 x hx]),
    fun ht ho hp hle hv => server_throws ht ho hp hle (by
      rw [(nullish_param _ l hn hq hi E clo args hv hu).1 x hx])⟩

theorem mL_text {env : Scope} {e : Rd Val Val} {post : List (Nd Val)} {v : Val} {ys : List (In Val)} {st2 : St Val} :
    ∀ (pre : List (Nd Val)) (n : Nat) (st st1 : St Val) (xs : List (In Val)),
    mL ops (pre.length + (n + 2)) env pre st = .ok (xs, st1) → (eval ops st1.cells env e).2 = .ok v →
    mL ops (n + 1) env post { st1 with next := st1.next + 1 } = .ok (ys, st2) →
    mL ops (pre.length + (n + 2)) env (pre ++ .text e :: post) st =
      .ok (xs ++ .text st1.next (ops.text v) :: ys, st2)
  | [], n, st, st1, xs, h, he, hp => by
    simp only [mL, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_nil, Nat.zero_add, List.nil_append]
    rw [mL_cons]
    simp only [mN, Pkg10TemplateTags06.lift, he]
    simp only [bind, Except.bind, pure, Except.pure, hp]
  | nd :: pre, n, st, st1, xs, h, he, hp => by
    simp only [List.length_cons, Nat.add_right_comm pre.length 1] at h ⊢
    rw [mL_cons] at h
    rw [List.cons_append, mL_cons]
    cases h1 : mN ops (pre.length + (n + 2)) env nd st with
    | error x => rw [h1] at h; cases h
    | ok r =>
      rw [h1] at h
      simp only [Except.bind] at h ⊢
      cases h2 : mL ops (pre.length + (n + 2)) env pre r.2 with
      | error x => rw [h2] at h; cases h
      | ok s =>
        rw [h2] at h
        cases h
        rw [mL_text pre n r.2 _ s.1 h2 he hp]; rfl

/-- **[snippet.params.defaults-tdz.lazy]**, rendering: on the client outside development mode a render tag of a snippet
    with a parameter `a = y`, where `y` is a parameter that follows, renders the body, also the expression tag
    `{a}`: when the other nodes of the body are instantiated, the render tag completes, and `{a}` shows the
    unspecified value `L y`. -/
theorem lazy_tag (L : String → Val) (hn : (boundNames ps).Nodup) {k : Nat} {y : String}
    (hq : ps[k]? = some (.dflt (.id x) (.var y))) (hy : y ∈ allOf ps k) (h0 : y ≠ "") {st : St Val}
    (ht : Tag (lateOf .client false L) E callee opt st.toHp i ps clo pre post x) {env' : Scope} {own : List Nat} {h : Hp Val}
    (ho : openF ops (scopeOf (lateOf .client false L) ps E args clo) (pre ++ .text (.read x .ret) :: post) st.toHp =
      .ok (env', own, h)) {xs ys : List (In Val)} {st1 st2 : St Val}
    (hpre : mL ops (pre.length + (n + 2)) env' pre { st with toHp := h } = .ok (xs, st1))
    (hu : (argRes st1.cells E args k).2 = .ok .undef)
    (hpost : mL ops (n + 1) env' post { st1 with next := st1.next + 1 } = .ok (ys, st2)) :
    mN ops (pre.length + (n + 2) + 2) E (.render callee opt args) st =
      .ok (.blk (i + 1) [.fr env' own (xs ++ .text st1.next (ops.text (L y)) :: ys)], st2) := by
  have h1 := outer_read ops (Pkg10TemplateTags06.openF_spec ops ho).1 ht.snip ht.decl st1.cells
  have h2 : (eval ops st1.cells env' (.read x .ret)).2 = .ok (L y) := by
    rw [eval_name, h1]; exact lazy_later st1.cells L hn hq hy h0 E clo args hu
  have h3 := mL_text pre n _ st1 xs hpre h2 hpost
  have h4 : mF ops (pre.length + (n + 2) + 1) (scopeOf (lateOf .client false L) ps E args clo)
      (pre ++ .text (.read x .ret) :: post) st = .ok (.fr env' own (xs ++ .text st1.next (ops.text (L y)) :: ys), st2) := by
    simp only [mF, ho]
    simp only [bind, Except.bind, h3, pure, Except.pure]
  simp only [mN, ht.target]
  simp only [scopeOf] at h4
  simp only [bind, Except.bind, h4, pure, Except.pure]

end machine

/-! ## Updates -/

/-- **[snippet.params.defaults-reactive]**: an event handler assigns any values to any state cells, and the component is
    flushed. A render tag, at any depth, which every block around it still shows (`Stay`) and whose callee still
    evaluates to the snippet `i`, shows this snippet, whose parameter number `k` is `a = e`; its argument is undefined
    after the flush. Then the DOM nodes and the effects of the body are the same as before (`fixedL`), and every
    expression tag `{a}` of the body, the node number `q` of it, shows the value that the default value has with the
    present values `st'.cells` of the state, in the same text node. -/
theorem default_follows {env : Scope} {ns : List (Nd Val)} {st0 : St Val} (hw0 : Wf st0.toHp) (hb0 : Below st0.toHp env)
    {x x' : In Val} {st st' : St Val} (hr : Pkg10TemplateTags06.Reach ops env ns st0 x st) {ws : List (Nat × Val)} {n : Nat}
    (hu : uF ops n ns x (st.write ws) = .ok (x', st')) {E : Scope} {N : List (Nd Val)} {K : List (In Val)}
    (hs : Stay ops st'.toHp ns x E N K) {j : Nat} {callee : Rd Val Val} {opt : Bool} {args : List (Rd Val Val)}
    (hj : N[j]? = some (.render callee opt args)) {i : Nat} {b : Scope} {own : List Nat} {ks : List (In Val)}
    (hk : K[j]? = some (.blk (i + 1) [.fr b own ks])) (hv : (eval ops st'.cells E callee).2 = .ok (.ref i))
    {l : Late} {ps : List Pat} {body : List (Nd Val)} {clo : Scope} (hi : st'.snips[i]? = some ⟨paramsOf l ps, body, clo⟩)
    (hn : (boundNames ps).Nodup) {k : Nat} {a : String} {e : TE} (hp : ps[k]? = some (.dflt (.id a) e))
    (ha : (argRes st'.cells E args k).2 = .ok .undef) (h1 : a ∉ snipNames body) (h2 : a ∉ declNames body) :
    ∃ K' ks', Frag st'.toHp ns x' E N K' ∧ K'[j]? = some (.blk (i + 1) [.fr b own ks']) ∧ fixedL ks' = fixedL ks ∧
      ∀ q : Nat, body[q]? = some (.text (.read a .ret)) → ∃ v id,
        (dfltRes l st'.cells ps (scopeOf l ps E args clo) k e).2 = .ok v ∧ ks'[q]? = some (.text id (ops.text v)) := by
  obtain ⟨s, K', ks', a1, a2, a3, a4, _, a6⟩ :=
    Pkg10TemplateTags06.component_in_place hw0 hb0 hr hu hs hj hk hv (i := i) rfl
  rw [hi] at a1; cases a1
  refine ⟨K', ks', a2, a3, a4, fun q hq => ?_⟩
  cases a6 with
  | mk b1 b2 =>
    have hlt : q < ks'.length := by rw [← b2.length]; exact (List.getElem?_eq_some_iff.mp hq).1
    have h3 := List.getElem?_eq_getElem hlt
    have h4 := b2.get hq h3
    generalize ks'[q] = y at h3 h4
    cases h4 with
    | @text _ _ id v h5 =>
      refine ⟨v, id, ?_, h3⟩
      rw [eval_name, outer_read ops b1 h1 h2] at h5
      rw [← (default_applies st'.cells l hn hp E clo args).1 ha]
      exact h5

end SvelteRender.Pkg10TemplateTags09
