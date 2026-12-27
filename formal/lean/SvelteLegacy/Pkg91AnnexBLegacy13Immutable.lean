/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): objects passed as props
  (legacy.lifecycle.immutable-props): when the callbacks of a child run after a mutation by the parent, and
  after the parent passes a different object, for immutable components and others.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy13Reqs

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (jsSet setAt)
open Pkg91AnnexBLegacy07 (Val O seq)

variable {p : Prog}

/-! ## InternalSet on the values of the model -/

theorem jsSet_val (imm : Bool) (c : Val × Nat) (v : Val) : (jsSet O imm c v).1 = v := by
  obtain ⟨o, n⟩ := c
  cases imm <;> cases o <;> cases v <;>
    simp [jsSet, legacyEquals, safeEquals, strictEquals, O, seq, Pkg91AnnexBLegacy07.valTypeOf]
  all_goals (split <;> simp_all)

theorem jsSet_same {v : Val} (hv : v ≠ .nan) (n : Nat) : jsSet O true (v, n) v = (v, n) := by
  cases v <;> simp_all [jsSet, legacyEquals, strictEquals, O, seq]

theorem jsSet_obj (r n : Nat) : jsSet O false (.obj r, n) (.obj r) = (.obj r, n + 1) := by
  simp [jsSet, legacyEquals, safeEquals, O, seq, Pkg91AnnexBLegacy07.valTypeOf]
  rfl

theorem setCell_val (imm : Bool) (env : E) (s : Src) (v : Val) : ∃ n, setCell imm env s v = .val v n := by
  unfold setCell
  split
  · rename_i old n _; exact ⟨(jsSet O imm (old, n) v).2, by simp only [jsSet_val]⟩
  · exact ⟨0, rfl⟩

/-! ## Mutations -/

theorem changed_seqW {s : Src} {g : E → W} {bs : List (E → W)} : ∀ {as : List (E → W)} {env : E},
    s ∈ changed (applyW env (seqW as env)) (g (applyW env (seqW as env))) → s ∈ changed env (seqW (as ++ g :: bs) env)
  | [], env, h => by
    simp only [List.nil_append, seqW, changed_append, List.mem_append]; exact Or.inl h
  | f :: as, env, h => by
    simp only [List.cons_append, seqW, changed_append, List.mem_append, applyW_append] at h ⊢
    exact Or.inr (changed_seqW h)

/-- A mutation of the object of a variable invalidates the source of the variable, in a component that is not
    immutable (sec-legacymutate, sec-safeequals). -/
theorem mutate_changes {q : Nat} {o k : String} {a : Expr} {env : E} {r : Nat} (hv : valOf env (src p q o) = .obj r)
    (hs : ∀ j y, src p q o ≠ .raw j y) (him : (p.comp q).immutable = false) :
    src p q o ∈ changed env (stmtW p q (.mut o k a) env) := by
  simp only [stmtW, hv, seqW, changed_append, List.mem_append, List.append_nil]
  refine Or.inr ?_
  have hne : src p q o ≠ .field r k := by
    rcases src_cases p q o with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
  have hk : applyW env (fieldW p r k (evalE p q env a) env) (src p q o) = env (src p q o) :=
    applyW_keep (by simp only [fieldW, List.mem_singleton, forall_eq]; exact hne.symm)
  generalize applyW env (fieldW p r k (evalE p q env a) env) = env1 at hk
  have hv1 : valOf env1 (src p q o) = .obj r := by rw [← hv]; exact valOf_congr hk
  have hi : invalidateW p q o env1 = [(src p q o, setCell false env1 (src p q o) (.obj r))] := by
    unfold invalidateW
    split
    · rename_i j y h; exact absurd h (hs j y)
    · rw [him, hv1]; rfl
  rw [hi]
  obtain ⟨n, hn⟩ : ∃ n, env1 (src p q o) = some (.val (.obj r) n) := by
    unfold valOf at hv1; split at hv1
    · rename_i v n h; exact ⟨n, by rw [h, hv1]⟩
    · cases hv1
  simp [changed, setCell, hn, jsSet_obj]

theorem mut_not_raw {q : Nat} {o k : String} {a : Expr} (hm : .mut o k a ∈ (p.comp q).fnStmts)
    (hd : (p.comp q).declares o = true ∨ (p.comp q).imports.contains o = true) (ht : p.inTemplate q o = true) :
    ∀ j y, src p q o ≠ .raw j y := by
  intro j y h
  have hraw : src p q o = .raw q o := by obtain ⟨rfl, rfl⟩ := src_eq_raw h; exact h
  have hu : (p.comp q).fnStmts.any (·.mutates o) = true :=
    List.any_eq_true.mpr ⟨_, hm, by simp [Stmt.mutates]⟩
  by_cases hdc : (p.comp q).declares o = true
  · refine reactive_of_updated hdc ?_ ht hraw
    simp only [Comp.updated, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨_, hm, by simp [Stmt.mutates]⟩
  · have hi := hd.resolve_left hdc
    simp only [Comp.declares, Bool.or_eq_true, not_or, Bool.not_eq_true] at hdc
    rcases src_cases p q o with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3, _⟩
    · rw [h1] at hraw; cases hraw
    · rw [h1] at hraw; cases hraw
    · simp only [reactive, Bool.or_eq_false_iff] at h3
      have : (p.comp q).mutImport o = true := by
        unfold Comp.mutImport; rw [hi, hdc.1.1, hdc.1.2, hu]; rfl
      rw [this] at h3; cases h3.2

/-- **A mutation by the parent runs the callbacks of a child that is not immutable**
    (legacy.lifecycle.immutable-props, legacy.lifecycle.triggers): if a function of a parent `q` that is not
    immutable mutates the object of the variable of an attribute `n={o}` or `n={o.k}` of the child, every
    callback of both lists of the child is called in the next flush. -/
theorem mutation_runs {st : St} (h : p.Reach st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (himq : (p.comp q).immutable = false) (him : (p.comp i).immutable = false) {k : Which} (hk : k.cbs p i ≠ [])
    {a : String × Expr} (ha : a ∈ p.args i) (hsi : a.2.simple = true) {o : String} (ho : o ∈ a.2.refs)
    (hd : (p.comp q).declares o = true ∨ (p.comp q).imports.contains o = true)
    {hn : Nat} {A B : List Stmt} {key : String} {b : Expr}
    (hh : (p.comp q).handlers[hn]? = some (A ++ .mut o key b :: B)) {r : Nat}
    (hv : valOf (applyW st.env (seqW (A.map (stmtW p q)) st.env)) (src p q o) = .obj r) (f : Nat) :
    Calls p i k st (p.flush (f + 1) (p.event (.call q hn) st)) := by
  have hmem : Stmt.mut o key b ∈ (p.comp q).fnStmts :=
    List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? hh, by simp⟩)
  have hnr := mut_not_raw hmem hd (inTemplate_attr hq ha ho)
  refine triggers_prop h hq him hk ha hsi ho (s := src p q o) ?_ ?_ f
  · rcases src_cases p q o with ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _⟩
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
    · exact absurd h1 (hnr _ _)
  · refine changed_total ?_
    simp only [evW0, evStmts, hh, Option.getD_some, List.map_append, List.map_cons]
    exact changed_seqW (mutate_changes hv hnr himq)

/-! ## The deriveds have the current values -/

theorem par_script {e : Nat} {l : Lab} {q : Nat} (hl : (p.entries .client)[e]? = some l) (hp : l.par = some q) :
    ∃ j, j < e ∧ At p j q .script := by
  rcases (flat_order hl).2 with h | ⟨q', h, h2⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
    obtain ⟨j, hj, a, h1, h2, h3⟩ := h2 .script trivial
    exact ⟨j, hj, a, h1, h2, h3⟩

theorem argsAt_some {i q : Nat} {r : Role} : argsAt p ⟨some q, i, r⟩ = (p.args i).map fun a => (q, a.2) := rfl

theorem propVals_some {l : Lab} {q : Nat} (hq : l.par = some q) (env : E) :
    propVals p l env = (p.args l.i).map fun a => evalE p q env a.2 := by
  simp [propVals, argsAt, hq]

theorem verW_prev (l : Lab) (env : E) :
    applyW env (verW p l env) (.prev l.i) = some (.vals (propVals p l env)) := by
  unfold verW
  split
  · simp [applyW, upd]
  · rename_i h
    simp only [Bool.not_eq_true] at h
    rw [applyW_nil]
    cases hc : env (.prev l.i) with
    | none => rw [hc] at h; cases h
    | some c =>
      cases c with
      | vals old => rw [hc] at h; rw [(propsChanged_false.mp h).1]
      | val _ _ => rw [hc] at h; cases h
      | log _ => rw [hc] at h; cases h

/-- The attributes that a derived evaluates. -/
def derArgs (p : Prog) (l : Lab) : List (String × Expr) :=
  match l.role with
  | .prop k => ((p.args l.i)[k]?).toList
  | .ver => p.args l.i
  | _ => []

theorem derArgs_mem {l : Lab} {a : String × Expr} (h : a ∈ derArgs p l) : a ∈ p.args l.i := by
  unfold derArgs at h
  split at h
  · exact List.mem_of_getElem? (Option.mem_toList.mp h)
  · exact h
  · cases h

theorem derReads_mem {l : Lab} {q : Nat} (hq : l.par = some q) {a : String × Expr} (ha : a ∈ derArgs p l) {x : String}
    (hx : x ∈ a.2.refs) {s : Src} (hs : s ∈ sig p q x) (env : E) : s ∈ derReads p l env := by
  unfold derArgs at ha
  unfold derReads
  split at ha
  · rename_i k hr
    simp only [Option.mem_toList] at ha
    simp only [hr, argsAt, hq, List.getElem?_map, ha, Option.map_some]
    exact sigT_mem hx hs
  · rename_i hr
    simp only [hr, argsAt, hq, List.mem_flatMap, List.mem_map]
    exact ⟨(q, a.2), ⟨a, ha, rfl⟩, sigT_mem hx hs⟩
  · cases ha

/-- The locations of a derived. -/
def Loc (p : Prog) (l : Lab) (s : Src) : Prop :=
  (∃ k x a, l.role = .prop k ∧ (p.args l.i)[k]? = some (x, a) ∧ s = .prop l.i x) ∨
    (l.role = .ver ∧ (s = .ver l.i ∨ s = .prev l.i))

theorem bodyL_loc {l : Lab} (hd : l.role.isDer = true) {env : E} {w : Src × Cell} (h : w ∈ bodyL p .client l env) :
    Loc p l w.1 := by
  cases hr : l.role with
  | prop k =>
    simp only [bodyL, hr] at h
    split at h
    · rename_i x a _ h1 _
      simp only [propW, List.mem_singleton] at h; subst h; exact Or.inl ⟨k, x, a, hr, h1, rfl⟩
    · cases h
  | ver =>
    have := der_tgt hd h
    generalize w.1 = s at this
    cases this with
    | prop _ _ h => rw [hr] at h; cases h
    | ver _ => exact Or.inr ⟨hr, Or.inl rfl⟩
    | prev _ => exact Or.inr ⟨hr, Or.inr rfl⟩
  | _ => rw [hr] at hd; cases hd

theorem entry_eq (hd : p.Distinct) {l l' : Lab} (h : l ∈ p.entries .client) (h' : l' ∈ p.entries .client)
    (h1 : l.i = l'.i) (h2 : l.role = l'.role) : l = l' := by
  obtain ⟨e, he, h3⟩ := List.getElem_of_mem h
  obtain ⟨e', he', h4⟩ := List.getElem_of_mem h'
  have g1 : (p.entries .client)[e]? = some l := by rw [← h3]; exact List.getElem?_eq_getElem he
  have g2 : (p.entries .client)[e']? = some l' := by rw [← h4]; exact List.getElem?_eq_getElem he'
  cases entries_unique hd g1 g2 h1 h2
  rw [g1] at g2; exact Option.some.inj g2

/-- Two deriveds have different locations. -/
theorem loc_unique (hw : p.Wf) {l l' : Lab} (h : l ∈ p.entries .client) (h' : l' ∈ p.entries .client) {s : Src}
    (h1 : Loc p l s) (h2 : Loc p l' s) : l = l' := by
  rcases h1 with ⟨k, x, a, r1, g1, rfl⟩ | ⟨r1, h1⟩ <;> rcases h2 with ⟨k', x', a', r2, g2, h2⟩ | ⟨r2, h2⟩
  · simp only [Src.prop.injEq] at h2
    obtain ⟨hi, rfl⟩ := h2
    refine entry_eq hw.distinct h h' hi ?_
    rw [r1, r2]
    have hn := hw.attrs l.i (flat_mem h).1
    rw [← hi] at g2
    obtain ⟨l1, g3⟩ := List.getElem?_eq_some_iff.mp g1
    obtain ⟨l2, g4⟩ := List.getElem?_eq_some_iff.mp g2
    have l1' : k < ((p.args l.i).map Prod.fst).length := by simpa using l1
    have l2' : k' < ((p.args l.i).map Prod.fst).length := by simpa using l2
    have := (hn.getElem_inj (hi := l1') (hj := l2')).mp (by simp [g3, g4])
    rw [this]
  · rcases h2 with h2 | h2 <;> cases h2
  · rcases h1 with rfl | rfl <;> cases h2
  · refine entry_eq hw.distinct h h' ?_ (r1.trans r2.symm)
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2 <;> exact h2

/-- The entry of a role before the script of the parent comes before the entries of a child. -/
theorem par_before (hd : p.Distinct) {e j : Nat} {l l' : Lab} (hl : (p.entries .client)[e]? = some l)
    (hj : (p.entries .client)[j]? = some l') (hp : l.par = some l'.i) (hr : InPre p .client l'.i l'.role) : j < e := by
  rcases (flat_order hl).2 with h | ⟨q', h, h2⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
    obtain ⟨j', hj', a, h3, h4, h5⟩ := h2 _ hr
    rw [entries_unique hd hj h3 h4.symm h5.symm]; exact hj'

theorem inPre_prop {l : Lab} (h : l ∈ p.entries .client) {k : Nat} (hr : l.role = .prop k) :
    InPre p .client l.i l.role := (flat_mem h).2.1.resolve_right (by rw [hr]; exact id)

/-- The deriveds are in an order in which the props of the parent of `l` are not after `l`. -/
theorem derLabs_split (hd : p.Distinct) {l : Lab} (h : l ∈ derLabs p) : ∃ A B, derLabs p = A ++ l :: B ∧ l ∉ A ∧ l ∉ B ∧
    ∀ l' ∈ B, ∀ k, l'.role = .prop k → l.par ≠ some l'.i := by
  have hp : (p.entries .client).Pairwise fun a b => a ≠ b ∧ ∀ k, b.role = .prop k → a.par ≠ some b.i := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have g1 : (p.entries .client)[i]? = some (p.entries .client)[i] := List.getElem?_eq_getElem hi
    have g2 : (p.entries .client)[j]? = some (p.entries .client)[j] := List.getElem?_eq_getElem hj
    refine ⟨fun hc => ?_, fun k hk hc => ?_⟩
    · have := entries_unique hd g1 g2 (by rw [hc]) (by rw [hc]); omega
    · have := par_before hd g1 g2 hc (inPre_prop (List.getElem_mem hj) hk); omega
  have hp' : (derLabs p).Pairwise fun a b => a ≠ b ∧ ∀ k, b.role = .prop k → a.par ≠ some b.i := hp.filter _
  obtain ⟨A, B, hs⟩ := List.append_of_mem h
  rw [hs, List.pairwise_append, List.pairwise_cons] at hp'
  obtain ⟨_, ⟨h1, _⟩, h2⟩ := hp'
  exact ⟨A, B, hs, fun ha => (h2 l ha l List.mem_cons_self).1 rfl, fun hb => (h1 l hb).1 rfl, fun l' hl' => (h1 l' hl').2⟩

theorem derGo_append {env0 : E} {C : List Lab} : ∀ {A : List Lab} {ch : List Src} {env : E},
    derGo p env0 (A ++ C) ch env = derGo p env0 A ch env ++
      derGo p env0 C (ch ++ changed env (derGo p env0 A ch env)) (applyW env (derGo p env0 A ch env))
  | [], ch, env => by simp [derGo, changed, applyW_nil]
  | l :: A, ch, env => by
    simp only [List.cons_append, derGo]
    split
    · rw [derGo_append (A := A)]
      simp only [changed_append, applyW_append, List.append_assoc]
    · exact derGo_append (A := A)

/-- A derived has the value that its computation gives for the current values. -/
def Cur (p : Prog) (l : Lab) (q : Nat) (env : E) : Prop :=
  (∃ k x a n, l.role = .prop k ∧ (p.args l.i)[k]? = some (x, a) ∧
      env (.prop l.i x) = some (.val (evalE p q env a) n)) ∨
    (l.role = .ver ∧ env (.prev l.i) = some (.vals (propVals p l env)))

theorem Cur.keep {l : Lab} {q : Nat} (hq : l.par = some q) (hm : ∀ a ∈ p.args l.i, a.2.hasMem = false) {env env' : E}
    (h : Cur p l q env) (hv : ∀ a ∈ derArgs p l, ∀ x ∈ a.2.refs, env' (src p q x) = env (src p q x))
    (hl : ∀ s, Loc p l s → env' s = env s) : Cur p l q env' := by
  have hev : ∀ a ∈ derArgs p l, evalE p q env' a.2 = evalE p q env a.2 := fun a ha =>
    evalE_congr (hm a (derArgs_mem ha)) fun x hx => valOf_congr (hv a ha x hx)
  rcases h with ⟨k, x, a, n, h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨k, x, a, n, h1, h2, ?_⟩
    rw [hl _ (Or.inl ⟨k, x, a, h1, h2, rfl⟩), h3]
    have := hev (x, a) (by simp [derArgs, h1, h2])
    simp only at this; rw [this]
  · refine Or.inr ⟨h1, ?_⟩
    rw [hl _ (Or.inr ⟨h1, Or.inr rfl⟩), h2, propVals_some hq, propVals_some hq]
    simp only [Option.some.injEq, Cell.vals.injEq]
    exact List.map_congr_left fun a ha => (hev a (by simpa [derArgs, h1] using ha)).symm

/-- A derived does not write what it reads. -/
theorem own_refs {l : Lab} (hd : l.role.isDer = true) {q : Nat} (hne : l.i ≠ q) {x : String} (env : E) :
    applyW env (bodyL p .client l env) (src p q x) = env (src p q x) := by
  refine applyW_keep fun w hw hc => ?_
  have := der_tgt hd hw
  rw [hc] at this
  rcases src_cases p q x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at this <;> cases this
  exact hne rfl

theorem Cur.self {l : Lab} (hl : l ∈ derLabs p) {q : Nat} (hq : l.par = some q) (hne : l.i ≠ q)
    (hm : ∀ a ∈ p.args l.i, a.2.hasMem = false) (env : E) : Cur p l q (applyW env (bodyL p .client l env)) := by
  obtain ⟨hl, hd⟩ := mem_derLabs.mp hl
  have hev : ∀ a ∈ p.args l.i, evalE p q (applyW env (bodyL p .client l env)) a.2 = evalE p q env a.2 := fun a ha =>
    evalE_congr (hm a ha) fun x _ => valOf_congr (own_refs hd hne env)
  cases hr : l.role with
  | prop k =>
    have hk : k < (p.args l.i).length := by have := inPre_prop hl hr; rw [hr] at this; exact this
    have h1 : (p.args l.i)[k]? = some ((p.args l.i)[k].1, (p.args l.i)[k].2) := List.getElem?_eq_getElem hk
    have h2 : (argsAt p l)[k]? = some (q, (p.args l.i)[k].2) := by
      simp [argsAt, hq, List.getElem?_eq_getElem hk]
    obtain ⟨n, hn⟩ := setCell_val (p.comp l.i).immutable env (.prop l.i (p.args l.i)[k].1) (evalE p q env (p.args l.i)[k].2)
    refine Or.inl ⟨k, _, _, n, hr, h1, ?_⟩
    rw [hev _ (List.getElem_mem hk)]
    simp only [bodyL, hr, h1, h2, propW, applyW, List.foldl_cons, List.foldl_nil, upd, ↓reduceIte, hn]
  | ver =>
    refine Or.inr ⟨hr, ?_⟩
    have h1 : propVals p l (applyW env (bodyL p .client l env)) = propVals p l env := by
      rw [propVals_some hq, propVals_some hq]; exact List.map_congr_left hev
    rw [h1]
    simp only [bodyL, hr]; exact verW_prev l env
  | _ => rw [hr] at hd; cases hd

theorem Cur.done {l : Lab} {q : Nat} {env : E} (h : Cur p l q env) : derDone p l env = true := by
  rcases h with ⟨k, x, a, n, h1, h2, h3⟩ | ⟨h1, h2⟩
  · simp [derDone, h1, h2, h3]
  · simp [derDone, h1, h2]

/-- The deriveds that come after `l`, and those before that no derived of `l` reads, do not write what `l`
    reads. -/
theorem derGo_refs {env0 : E} {ls : List Lab} (hd : ∀ l' ∈ ls, l'.role.isDer = true) {l : Lab} {q : Nat}
    (hq : l.par = some q) (hls : ∀ l' ∈ ls, ∀ k, l'.role = .prop k → l.par ≠ some l'.i) {ch : List Src} {env : E}
    (x : String) : applyW env (derGo p env0 ls ch env) (src p q x) = env (src p q x) := by
  refine applyW_keep fun w hw hc => ?_
  obtain ⟨l', h1, _, h2⟩ := mem_derGo hd hw
  rw [hc] at h2
  generalize hs : src p q x = s at h2
  cases h2 with
  | prop k y hk => exact hls l' h1 k hk (by rw [hq, (src_eq_prop hs).1])
  | ver _ => exact src_ne.2.1 _ hs
  | prev _ => exact src_ne.2.2.1 _ hs

theorem derGo_loc (hw : p.Wf) {env0 : E} {ls : List Lab} (hls : ∀ l' ∈ ls, l' ∈ derLabs p) {l : Lab}
    (hl : l ∈ derLabs p) (hn : l ∉ ls) {ch : List Src} {env : E} {w : Src × Cell} (h : w ∈ derGo p env0 ls ch env) :
    ¬ Loc p l w.1 := by
  intro hc
  obtain ⟨l', h1, ⟨_, h2⟩, _⟩ := mem_derGo (fun l' h => (mem_derLabs.mp (hls l' h)).2) h
  obtain ⟨h3, h4⟩ := mem_derLabs.mp (hls l' h1)
  exact hn (loc_unique hw (mem_derLabs.mp hl).1 h3 hc (bodyL_loc h4 h2) ▸ h1)

/-- **A derived stays current**: after any writes, with the changes of the deriveds that they cause, it has the
    value for the new values. -/
theorem Cur.total (hw : p.Wf) {l : Lab} (hl : l ∈ derLabs p) {q : Nat} (hq : l.par = some q) (hne : l.i ≠ q)
    (hm : ∀ a ∈ p.args l.i, a.2.hasMem = false) {env : E} {ws : W} (hc : Cur p l q env)
    (hraw : ∀ a ∈ p.args l.i, ∀ x ∈ a.2.refs, src p q x = .raw q x → ∀ w ∈ ws, w.1 ≠ .raw q x)
    (hloc : ∀ w ∈ ws, ¬ Loc p l w.1) : Cur p l q (applyW env (total p env ws)) := by
  obtain ⟨A, B, hs, hA, hB, hord⟩ := derLabs_split hw.distinct hl
  have hsub : ∀ {L : List Lab}, (∀ l' ∈ L, l' ∈ derLabs p) → ∀ l' ∈ L, l'.role.isDer = true :=
    fun h l' h' => (mem_derLabs.mp (h l' h')).2
  have hAs : ∀ l' ∈ A, l' ∈ derLabs p := fun l' h => by rw [hs]; simp [h]
  have hBs : ∀ l' ∈ B, l' ∈ derLabs p := fun l' h => by rw [hs]; simp [h]
  unfold Pkg91AnnexBLegacy13.total
  rw [hs, derGo_append]
  generalize hG : derGo p env A (changed env ws) (applyW env ws) = G
  have hGt : ∀ w ∈ G, (∃ l' ∈ A, (∃ env', w ∈ bodyL p .client l' env') ∧ DerTgt l' w.1) := fun w h => by
    rw [← hG] at h; exact mem_derGo (hsub hAs) h
  have hEq : applyW (applyW env ws) G = applyW env (ws ++ G) := (applyW_append env ws G).symm
  rw [← changed_append, hEq, ← List.append_assoc, applyW_append env (ws ++ G)]
  generalize hE : applyW env (ws ++ G) = E1
  -- the deriveds after `l`
  have fin : ∀ {ch : List Src} {E2 : E}, Cur p l q E2 → Cur p l q (applyW E2 (derGo p env B ch E2)) := fun h =>
    h.keep hq hm (fun a _ x _ => derGo_refs (hsub hBs) hq hord x)
      fun s hs' => applyW_keep fun w hw' e => derGo_loc hw hBs hl hB hw' (e ▸ hs')
  unfold derGo
  split
  · rw [applyW_append]; exact fin (Cur.self hl hq hne hm E1)
  · rename_i ht
    refine fin (hc.keep hq hm (fun a ha x hx => ?_) fun s hs' => ?_)
    · have hns : ∀ s ∈ sig p q x, s ∉ changed env (ws ++ G) := by
        intro s hs1 hs2
        apply ht
        unfold trig
        rw [hc.done, Bool.true_and, List.any_eq_true]
        exact ⟨s, derReads_mem hq ha hx hs1 env, decide_eq_true hs2⟩
      rw [← hE]
      rcases src_cases p q x with ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _⟩
      · rw [h1]; exact not_changed (hns _ (by rw [h2]; simp))
      · rw [h1]; exact not_changed (hns _ (by rw [h2]; simp))
      · rw [h1]
        refine applyW_keep fun w hw' => ?_
        rcases List.mem_append.mp hw' with hw' | hw'
        · exact hraw a (derArgs_mem ha) x hx h1 w hw'
        · obtain ⟨_, _, _, h⟩ := hGt w hw'; exact h.ne.2.1 _ _
    · rw [← hE]
      refine applyW_keep fun w hw' e => ?_
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact hloc w hw' (e ▸ hs')
      · rw [← hG] at hw'; exact derGo_loc hw hAs hl hA hw' (e ▸ hs')

/-- What a derived needs to be current in every state: its attributes have no member expressions, and a prop is
    declared and not updated by the instance. -/
structure Plain (p : Prog) (l : Lab) : Prop where
  noMem : ∀ a ∈ p.args l.i, a.2.hasMem = false
  prop : ∀ k x a, l.role = .prop k → (p.args l.i)[k]? = some (x, a) →
    (p.comp l.i).updated x = false ∧ (p.comp l.i).props.contains x = true

/-- **In every reachable state every such derived is current**. -/
theorem cur_reach (hw : p.Wf) {st : St} (h : p.Reach st) {l : Lab} (hl : l ∈ derLabs p) {q : Nat}
    (hq : l.par = some q) (hpl : Plain p l) : Cur p l q st.env := by
  obtain ⟨hle, hd⟩ := mem_derLabs.mp hl
  obtain ⟨e, he, hel⟩ := List.getElem_of_mem hle
  have hen : (p.entries .client)[e]? = some l := by rw [← hel]; exact List.getElem?_eq_getElem he
  have hkid := par_kids hle hq
  obtain ⟨hqi, hii, hne⟩ := kids_ne hw.distinct hkid
  have hraw : ∀ a ∈ p.args l.i, ∀ x ∈ a.2.refs, src p q x = .raw q x → (p.comp q).assigned x = false :=
    fun a ha x hx => raw_unassigned hw hqi (inTemplate_attr hkid ha hx)
  have key : st.last e = none ∨ Cur p l q st.env := by
    refine h.induct_ord (fun st => st.last e = none ∨ Cur p l q st.env) (Or.inl rfl) ?_ (fun _ h => h) ?_
    · intro ph j st hj hord ih
      obtain ⟨lj, hlj⟩ := sys_label hj
      have hljm := List.mem_of_getElem? hlj
      by_cases hje : j = e
      · subst hje
        right
        rw [runEff_env, sys_body hen]
        unfold bodyT
        simp only [hd, ↓reduceIte]
        exact Cur.self hl hq hne hpl.noMem _
      · have hlast : (runEff (sysOf p) ph j st).last e = st.last e := by
          rw [runEff_last]; simp [setAt, Ne.symm hje]
        rw [hlast]
        by_cases hn : st.last e = none
        · exact Or.inl hn
        right
        have ih := ih.resolve_left hn
        rw [runEff_env, sys_body hlj]
        have hlt : lj.role.isDer = true ∨ lj.role = .script → e < j := by
          intro hr
          rcases hord with h1 | ⟨h1, h2⟩
          · exact Nat.lt_of_not_le fun hle => hn (h1 e hle)
          · exfalso
            rcases hr with hr | hr
            · exact h2 (der_quiet hlj hr)
            · rw [sys_once hlj, hr] at h1; cases h1
        unfold bodyT
        split
        · rename_i hdj
          have hlt := hlt (Or.inl hdj)
          refine ih.keep hq hpl.noMem (fun a _ x _ => applyW_keep fun w hw' hc => ?_)
            fun s hs => applyW_keep fun w hw' hc => ?_
          · have := der_tgt hdj hw'
            rw [hc] at this
            generalize hs : src p q x = s at this
            cases this with
            | prop k y hk =>
              have := par_before hw.distinct hen hlj (by rw [hq, (src_eq_prop hs).1]) (inPre_prop hljm hk)
              omega
            | ver _ => exact src_ne.2.1 _ hs
            | prev _ => exact src_ne.2.2.1 _ hs
          · have := loc_unique hw hle hljm hs (hc ▸ bodyL_loc hdj hw')
            subst this
            exact hje (entries_unique hw.distinct hlj hen rfl rfl)
        · rename_i hdj
          refine ih.total hw hl hq hne hpl.noMem (fun a ha x hx hsr w hw' hc => ?_) fun w hw' hc => ?_
          · have ht := body_target hw'
            rw [hc] at ht
            obtain ⟨h1, _, h2 | h2⟩ := ht.raw
            · have := par_before hw.distinct hen hlj (by rw [hq, h1]) (by rw [h2]; exact trivial)
              have := hlt (Or.inr h2)
              omega
            · rw [hraw a ha x hx hsr] at h2; cases h2
          · rcases hc with ⟨k, x, a, h1, h2, h3⟩ | ⟨_, h3 | h3⟩
            · obtain ⟨h4, h5⟩ := hpl.prop k x a h1 h2
              obtain ⟨h6, ⟨_, _, h7, _⟩ | h7 | h7⟩ := body_prop hw' h3
              · rw [h7] at hdj; exact hdj rfl
              · exact script_not_prop hw hii h6 h7 hw' h5 h3
              · rw [h4] at h7; cases h7
            · have ht := body_target hw'
              rw [h3] at ht; rw [ht.ver_role.2] at hdj; exact hdj rfl
            · have ht := body_target hw'
              rw [h3] at ht; rw [ht.prev_role.2] at hdj; exact hdj rfl
    · rintro ws st ⟨ev, rfl⟩ ih
      rw [external_eq]
      refine ih.imp id fun ih => ih.total hw hl hq hne hpl.noMem (fun a ha x hx hsr w hw' hc => ?_) fun w hw' hc => ?_
      · obtain ⟨i, s, ht, hs⟩ := ev_target0 hw'
        rw [hc] at ht
        generalize h : Src.raw q x = t at ht
        cases ht with
        | set y hy =>
          obtain ⟨rfl, rfl⟩ := src_eq_raw h.symm
          rcases hs with hs | hs
          · have h1 := hraw a ha _ hx hsr
            have : (p.comp i).assigned y = true := by
              simp only [Comp.assigned, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨s, hs, hy⟩
            rw [h1] at this; cases this
          · have := hw.insts _ hqi; omega
        | inval y _ hn => exact hn _ _ h.symm
        | _ => cases h
      · obtain ⟨i, s, ht, hs⟩ := ev_target0 hw'
        rcases hc with ⟨k, x, a, h1, h2, h3⟩ | ⟨_, h3 | h3⟩
        · rcases hs with hs | hs
          · obtain ⟨rfl, h6⟩ := ht.updated hs h3
            rw [(hpl.prop k x a h1 h2).1] at h6; cases h6
          · have := hw.insts _ hii
            rw [h3] at ht
            generalize h : Src.prop l.i x = t at ht
            cases ht with
            | set y _ => have := (src_eq_prop h.symm).1; omega
            | inval y _ _ => have := (src_eq_prop h.symm).1; omega
            | _ => cases h
        · exact ht.ne.2.1 _ h3
        · exact ht.ne.2.2.1 _ h3
  refine key.resolve_left fun hn => ?_
  obtain ⟨env, h1⟩ := Reach.ran h (sys_lt hen) (der_quiet hen hd).1
  rw [hn] at h1; cases h1

/-- The label of a derived of a child. -/
theorem der_lab {q i : Nat} (hq : i ∈ p.tree.kids q) {r : Role} (hr : InPre p .client i r) (hd : r.isDer = true) :
    (⟨some q, i, r⟩ : Lab) ∈ derLabs p :=
  mem_derLabs.mpr ⟨flat_par (p := p) (sd := .client) (par := none) hq (Or.inl hr), hd⟩

/-- **The props of a child are current** (legacy.lifecycle.triggers): in every reachable state, a declared prop
    that the child does not update has the value of its attribute in the parent. -/
theorem prop_current (hw : p.Wf) {st : St} (h : p.Reach st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (hm : ∀ a ∈ p.args i, a.2.hasMem = false) {k : Nat} {x : String} {a : Expr} (hk : (p.args i)[k]? = some (x, a))
    (hu : (p.comp i).updated x = false) (hx : (p.comp i).props.contains x = true) :
    ∃ n, st.env (.prop i x) = some (.val (evalE p q st.env a) n) := by
  have hkl : k < (p.args i).length := (List.getElem?_eq_some_iff.mp hk).1
  rcases cur_reach hw h (der_lab hq (r := .prop k) hkl rfl) rfl ⟨hm, fun k' x' a' h1 h2 => by
      cases h1; simp only [hk, Option.some.injEq, Prod.mk.injEq] at h2; rw [← h2.1]; exact ⟨hu, hx⟩⟩ with
    ⟨k', x', a', n, h1, h2, h3⟩ | ⟨h1, _⟩
  · cases h1
    simp only [hk, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨n, h3⟩
  · cases h1

/-- The props that an immutable child compares with are the current ones, in every reachable state. -/
theorem prev_current (hw : p.Wf) {st : St} (h : p.Reach st) {q i : Nat}
    (hq : i ∈ p.tree.kids q) (him : (p.comp i).immutable = true) (hm : ∀ a ∈ p.args i, a.2.hasMem = false) :
    st.env (.prev i) = some (.vals ((p.args i).map fun a => evalE p q st.env a.2)) := by
  rcases cur_reach hw h (der_lab hq (r := .ver) him rfl) rfl ⟨hm, fun _ _ _ h => by cases h⟩ with
    ⟨_, _, _, _, h1, _⟩ | ⟨_, h1⟩
  · cases h1
  · rw [propVals_some rfl] at h1; exact h1

/-! ## The version of the props -/

/-- The version exists if the previous props do. -/
def VerOk (i : Nat) (env : E) : Prop := env (.prev i) = none ∨ ∃ v n, env (.ver i) = some (.val v n)

/-- The version only grows, and the previous props change only with it. -/
def Mono (i : Nat) (env env' : E) : Prop := ∀ v n, env (.ver i) = some (.val v n) →
  ∃ m, env' (.ver i) = some (.val v m) ∧ n ≤ m ∧ (m = n → env' (.prev i) = env (.prev i))

theorem Mono.trans {i : Nat} {a b c : E} (h1 : Mono i a b) (h2 : Mono i b c) : Mono i a c := by
  intro v n h
  obtain ⟨m, g1, g2, g3⟩ := h1 v n h
  obtain ⟨m', g4, g5, g6⟩ := h2 v m g1
  exact ⟨m', g4, Nat.le_trans g2 g5, fun hc => by rw [g6 (by omega), g3 (by omega)]⟩

/-- A step keeps these two properties. -/
def VerStep (i : Nat) (env env' : E) : Prop := (VerOk i env → VerOk i env') ∧ Mono i env env'

theorem VerStep.trans {i : Nat} {a b c : E} (h1 : VerStep i a b) (h2 : VerStep i b c) : VerStep i a c :=
  ⟨fun h => h2.1 (h1.1 h), h1.2.trans h2.2⟩

theorem VerStep.keep {i : Nat} {env env' : E} (h1 : env' (.ver i) = env (.ver i)) (h2 : env' (.prev i) = env (.prev i)) :
    VerStep i env env' :=
  ⟨fun h => by unfold VerOk; rw [h1, h2]; exact h, fun v n h => ⟨n, h1.trans h, Nat.le_refl _, fun _ => h2⟩⟩

theorem der_ver {l : Lab} (hd : l.role.isDer = true) (i : Nat) (env : E) :
    VerStep i env (applyW env (bodyL p .client l env)) := by
  by_cases hv : l.i = i ∧ l.role = .ver
  · obtain ⟨rfl, hr⟩ := hv
    simp only [bodyL, hr]
    unfold verW
    split
    · refine ⟨fun _ => Or.inr ?_, fun v n h => ⟨n + 1, ?_, Nat.le_succ _, fun h => by omega⟩⟩
      · simp only [applyW, List.foldl_cons, List.foldl_nil, upd, ↓reduceIte]
        split
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      · simp [applyW, upd, h]
    · exact .keep rfl rfl
  · refine .keep ?_ ?_ <;> refine applyW_keep fun w hw e => hv ?_ <;> have := der_tgt hd hw <;> rw [e] at this <;>
      cases this <;> exact ⟨rfl, by assumption⟩

theorem derGo_ver (i : Nat) {env0 : E} : ∀ {ls : List Lab} {ch : List Src} {env : E}, (∀ l ∈ ls, l.role.isDer = true) →
    VerStep i env (applyW env (derGo p env0 ls ch env))
  | [], _, _, _ => .keep rfl rfl
  | l :: ls, ch, env, hd => by
    have hd' := fun l' h' => hd l' (List.mem_cons_of_mem _ h')
    unfold derGo
    split
    · rw [applyW_append]; exact (der_ver (hd l List.mem_cons_self) i env).trans (derGo_ver i hd')
    · exact derGo_ver i hd'

theorem total_ver (i : Nat) {env : E} {ws : W} (h : ∀ w ∈ ws, w.1 ≠ .ver i ∧ w.1 ≠ .prev i) :
    VerStep i env (applyW env (total p env ws)) := by
  unfold total
  rw [applyW_append]
  exact (VerStep.keep (applyW_keep fun w hw => (h w hw).1) (applyW_keep fun w hw => (h w hw).2)).trans
    (derGo_ver i fun l hl => (mem_derLabs.mp hl).2)

theorem run_ver (i j : Nat) (env : E) : VerStep i env (applyW env ((sysOf p).body j env)) := by
  by_cases hn : j < (sysOf p).n
  · obtain ⟨l, hl⟩ := sys_label hn
    rw [sys_body hl]
    unfold bodyT
    split
    · rename_i hd; exact der_ver hd i env
    · rename_i hd
      refine total_ver i fun w hw => ⟨fun e => hd ?_, fun e => hd ?_⟩ <;> have := body_target hw <;> rw [e] at this
      · rw [this.ver_role.2]; rfl
      · rw [this.prev_role.2]; rfl
  · rw [sys_body_none hn]; exact .keep rfl rfl

theorem ev_ver (i : Nat) (ev : Ev) (env : E) : VerStep i env (applyW env (evW p ev env)) :=
  total_ver i fun _ hw => by obtain ⟨_, _, h, _⟩ := ev_target0 hw; exact ⟨h.ne.2.1 i, h.ne.2.2.1 i⟩

theorem ver_exists {st : St} (h : p.Reach st) (i : Nat) : VerOk i st.env := by
  refine h.induct (fun st => VerOk i st.env) (Or.inl rfl) ?_ (fun _ h => h) ?_
  · intro ph j st ih; rw [runEff_env]; exact (run_ver i j st.env).1 ih
  · rintro ws st ⟨ev, rfl⟩ ih; rw [external_eq]; exact (ev_ver i ev st.env).1 ih

theorem path_ver {st st' : St} {l} (hp : Path (sysOf p) st l st') (i : Nat) : Mono i st.env st'.env :=
  (hp.inv (fun s => Mono i st.env s.env) (VerStep.keep rfl rfl).2
    (fun ph j s _ _ ih => by rw [runEff_env]; exact ih.trans (run_ver i j s.env).2) (fun _ h => h)).1

/-- **A different object runs the callbacks of an immutable child** (legacy.lifecycle.immutable-props,
    legacy.lifecycle.triggers): if after an event and its flush the value of an attribute without member
    expressions is another one than before the event, then every callback of both lists of the child was called
    in between. This holds for every program: no assumption on what the other effects do. -/
theorem immutable_new (hw : p.Wf) {st : St} (h : p.Reach st) (hs : Settled p st) {ev : Ev} {f : Nat}
    (hs' : Settled p (p.flush f (p.event ev st))) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (him : (p.comp i).immutable = true) (hm : ∀ a ∈ p.args i, a.2.hasMem = false) {k : Which}
    (hk : k.cbs p i ≠ []) {a : String × Expr} (ha : a ∈ p.args i)
    (hc : evalE p q (p.flush f (p.event ev st)).env a.2 ≠ evalE p q st.env a.2) :
    Calls p i k st (p.flush f (p.event ev st)) := by
  obtain ⟨e, he⟩ := child_entry hq hk
  have hat : At p e i k.role := ⟨_, he, rfl, rfl⟩
  obtain ⟨runs, hp⟩ := flush_path (M := sysOf p) f (p.event ev st)
  by_cases hme : e ∈ runs.map Prod.snd
  · exact Calls.of_event (path_calls hp hat hme)
  · exfalso
    have h1 := event_reach h ev
    have h2 := flush_reach h1 f
    obtain ⟨n1, n2⟩ := hp.not_run hme
    have hst : (p.event ev st).last e = st.last e ∧ (p.event ev st).deps e = st.deps e := by
      unfold Prog.event; rw [external_eq]; exact ⟨rfl, rfl⟩
    obtain ⟨env, g1, g2⟩ := settled_agrees hw h hs hat k.ne_script
    obtain ⟨env', g3, g4⟩ := settled_agrees hw h2 hs' hat k.ne_script
    rw [show (p.flush f (p.event ev st)).last e = _ from n1, hst.1, g1] at g3
    cases g3
    have hd : Src.ver i ∈ st.deps e := by
      rw [update_signals h he rfl g1]
      exact List.mem_append_left _ (mem_updateSignals.mpr (Or.inr (Or.inr (Or.inl ⟨him, rfl⟩))))
    have g5 := g2 (.ver i) (Or.inl hd)
    have g6 := g4 (.ver i) (Or.inl (by
      rw [show (p.flush f (p.event ev st)).deps e = _ from n2, hst.2]; exact hd))
    have p1 := prev_current hw h hq him hm
    have p2 := prev_current hw h2 hq him hm
    have hmono : Mono i st.env (p.flush f (p.event ev st)).env :=
      Mono.trans (by rw [event_env]; exact (ev_ver i ev st.env).2) (path_ver hp i)
    rcases ver_exists h i with hx | ⟨v, n, hx⟩
    · rw [p1] at hx; cases hx
    · obtain ⟨m, g7, _, g8⟩ := hmono v n hx
      rw [g6, ← g5, hx] at g7
      simp only [Option.some.injEq, Cell.val.injEq, true_and] at g7
      have := g8 g7.symm
      rw [p1, p2] at this
      simp only [Option.some.injEq, Cell.vals.injEq] at this
      exact hc (List.map_inj_left.mp this a ha)

/-! ## A mutation and an immutable child -/

/-- What the lists of callbacks of an immutable instance record if their code has no statements. -/
theorem immutable_reads {l : Lab} {k : Which} (hr : l.role = k.role) (him : (p.comp l.i).immutable = true)
    (hb : ∀ cb ∈ k.cbs p l.i, cb.body = []) {env : E} {s : Src} (h : s ∈ readsL p .client l env) :
    s = .ver l.i ∨ (∃ x, s = .var l.i x) ∨ (∃ t, s = .sub l.i t ∧ (env s).isSome) ∨
      ∃ x, (p.comp l.i).props.contains x = true ∧ s = .prop l.i x := by
  rw [which_reads hr, List.mem_append, mem_updateSignals] at h
  rcases h with (⟨x, _, h, _⟩ | ⟨t, _, h, h2⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨x, h1, h⟩) | h
  · exact Or.inr (Or.inl ⟨x, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, h, h2⟩))
  · exact Or.inl h
  · rw [him] at h; cases h
  · exact Or.inr (Or.inr (Or.inr ⟨x, h1, h⟩))
  · obtain ⟨cb, h1, h⟩ := List.mem_flatMap.mp h
    simp only [cbReads, hb cb h1, List.flatMap_nil, List.append_nil, List.mem_flatMap] at h
    obtain ⟨x, _, h⟩ := h
    rcases src_cases p l.i x with ⟨_, h1, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;> rw [h2] at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h
    · exact Or.inr (Or.inr (Or.inr ⟨x, h1, h⟩))
    · exact Or.inr (Or.inl ⟨x, h⟩)

/-- A mutation leaves the value of every variable. -/
theorem mut_keeps {q : Nat} {o k : String} {a : Expr} {env : E} (i : Nat) (x : String) :
    valOf (applyW env (stmtW p q (.mut o k a) env)) (src p i x) = valOf env (src p i x) := by
  simp only [stmtW]
  split
  · rename_i r hv
    refine seqW_inv (fun e => valOf e (src p i x) = valOf env (src p i x)) (fun f hf e he => ?_) rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · rw [← he]
      refine valOf_congr (applyW_keep fun w hw => ?_)
      simp only [fieldW, List.mem_singleton] at hw; subst hw
      rcases src_cases p i x with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
    · rw [← he]
      unfold invalidateW
      split
      · rfl
      · obtain ⟨n, hn⟩ := setCell_val ((p.comp q).immutable && !(p.comp q).mutImport o) e (src p q o)
          (valOf e (src p q o))
        simp only [applyW, List.foldl_cons, List.foldl_nil, hn]
        by_cases hs : src p i x = src p q o
        · rw [hs]; simp [valOf, upd]
        · exact valOf_congr (by simp [upd, hs])
  · rfl

/-- **A derived with the same value does not change**: in an immutable instance, if some writes leave the values
    of the attributes that a derived evaluates, they do not change the derived. -/
theorem der_unchanged (hw : p.Wf) {l : Lab} (hl : l ∈ derLabs p) {q : Nat} (hq : l.par = some q) (hne : l.i ≠ q)
    (him : (p.comp l.i).immutable = true) (hm : ∀ a ∈ p.args l.i, a.2.hasMem = false) {env : E} (hc : Cur p l q env)
    (hnan : ∀ a ∈ p.args l.i, evalE p q env a.2 ≠ .nan) {ws : W} (hloc : ∀ w ∈ ws, ¬ Loc p l w.1)
    (hval : ∀ a ∈ p.args l.i, evalE p q (applyW env (total p env ws)) a.2 = evalE p q env a.2) {s : Src}
    (hs : Loc p l s) : s ∉ changed env (total p env ws) := by
  obtain ⟨A, B, hsp, hA, hB, hord⟩ := derLabs_split hw.distinct hl
  have hd := (mem_derLabs.mp hl).2
  have hAs : ∀ l' ∈ A, l' ∈ derLabs p := fun l' h => by rw [hsp]; simp [h]
  have hBs : ∀ l' ∈ B, l' ∈ derLabs p := fun l' h => by rw [hsp]; simp [h]
  unfold Pkg91AnnexBLegacy13.total at hval ⊢
  rw [hsp, derGo_append] at hval ⊢
  generalize hG : derGo p env A (changed env ws) (applyW env ws) = G at hval ⊢
  have hfirst : ∀ s, Loc p l s → ∀ w ∈ ws ++ G, w.1 ≠ s := by
    intro s hs w hw' e
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact hloc w hw' (e ▸ hs)
    · rw [← hG] at hw'; exact derGo_loc hw hAs hl hA hw' (e ▸ hs)
  have hEq : applyW (applyW env ws) G = applyW env (ws ++ G) := (applyW_append env ws G).symm
  rw [← changed_append, hEq, ← List.append_assoc, applyW_append env (ws ++ G)] at hval
  rw [← changed_append, hEq, ← List.append_assoc, changed_append env (ws ++ G), List.mem_append, not_or]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨w, hw', e⟩ := changed_mem h; exact hfirst s hs w hw' e
  have hE1 : ∀ s, Loc p l s → applyW env (ws ++ G) s = env s := fun s hs => applyW_keep (hfirst s hs)
  generalize applyW env (ws ++ G) = E1 at hval hE1 ⊢
  generalize changed env (ws ++ G) = ch at hval ⊢
  unfold derGo at hval ⊢
  split
  · rename_i ht
    rw [ite_eq_left ht, applyW_append] at hval
    have hv1 : ∀ a ∈ p.args l.i, evalE p q E1 a.2 = evalE p q env a.2 := fun a ha => by
      rw [← hval a ha]
      refine evalE_congr (hm a ha) fun x _ => valOf_congr ?_
      rw [derGo_refs (fun l' h => (mem_derLabs.mp (hBs l' h)).2) hq hord x, own_refs hd hne]
    rw [changed_append, List.mem_append, not_or]
    refine ⟨?_, fun h => ?_⟩
    · rcases hc with ⟨k, x, a, n, h1, h2, h3⟩ | ⟨h1, h2⟩
      · have ha : (x, a) ∈ p.args l.i := List.mem_of_getElem? h2
        have h4 : (argsAt p l)[k]? = some (q, a) := by simp [argsAt, hq, h2]
        have h5 := hE1 _ (Or.inl ⟨k, x, a, h1, h2, rfl⟩)
        have h6 := hv1 _ ha
        simp only at h6
        simp only [bodyL, h1, h2, h4, propW, h6]
        have : setCell (p.comp l.i).immutable E1 (.prop l.i x) (evalE p q env a) = .val (evalE p q env a) n := by
          simp only [setCell, h5, h3, him, jsSet_same (hnan _ ha)]
        rw [this]
        simp [changed, h5, h3]
      · have h5 := hE1 _ (Or.inr ⟨h1, Or.inr rfl⟩)
        have h6 : propVals p l E1 = propVals p l env := by
          rw [propVals_some hq, propVals_some hq]; exact List.map_congr_left hv1
        have : propsChanged (E1 (.prev l.i)) (propVals p l E1) = false := by
          rw [h5, h2, h6]
          refine propsChanged_false.mpr ⟨rfl, fun v hv => ?_⟩
          rw [propVals_some hq] at hv
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
          exact hnan a ha
        simp [bodyL, h1, verW, this, changed]
    · obtain ⟨w, hw', e⟩ := changed_mem h
      exact derGo_loc hw hBs hl hB hw' (e ▸ hs)
  · intro h
    obtain ⟨w, hw', e⟩ := changed_mem h
    exact derGo_loc hw hBs hl hB hw' (e ▸ hs)

/-- **The callbacks of an immutable child do not run while its props stay the same**
    (legacy.lifecycle.immutable-props): in a program whose effects make no other changes, an event that is not a
    function of the child, that changes no store subscription of it, and after which every attribute has the value
    that it had before, calls no callback of the lists of the child `i`: whatever the event mutates, also if the
    object is itself a prop of the parent. The attributes are expressions without members, the child does not
    write its props, and no prop is `NaN` (which is not the same as itself, sec-strictequals). -/
theorem immutable_same (hw : p.Wf) {ex : Nat → Kind → Prop} (hsi : Silent p ex) (hex : ∀ i k, ¬ ex i k)
    {st : St} (h : p.Reach st) (hs : Settled p st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (him : (p.comp i).immutable = true) (hm : ∀ a ∈ p.args i, a.2.hasMem = false)
    (hchild : ∀ x ∈ (p.comp i).props, (p.comp i).updated x = false)
    (hnan : ∀ a ∈ p.args i, evalE p q st.env a.2 ≠ .nan) {ev : Ev} (hev : (evStmts p ev).1 ≠ i)
    (hsub : ∀ t, Src.sub i t ∉ changed st.env (evW p ev st.env))
    (hval : ∀ a ∈ p.args i, evalE p q (p.event ev st).env a.2 = evalE p q st.env a.2) (k : Which) (f : Nat) :
    NoCalls i k st (p.flush f (p.event ev st)) := by
  obtain ⟨hqi, hii, hne⟩ := kids_ne hw.distinct hq
  refine silent_no_run hsi hex h hs (k := k) (fun e hat s h1 h2 => ?_) f
  obtain ⟨l, hle, rfl, hr⟩ := id hat
  have hbody : ∀ cb ∈ k.cbs p l.i, cb.body = [] := by
    obtain ⟨_, h2, _, h4⟩ := hsi l.i
    cases k
    · exact h2 (hex _ _)
    · exact h4 (hex _ _)
  -- the statements of the event write no source of the child
  have hws : ∀ w ∈ evW0 p ev st.env, (∀ x, w.1 ≠ .var l.i x) ∧ (∀ x, w.1 ≠ .prop l.i x) ∧ w.1 ≠ .ver l.i ∧
      w.1 ≠ .prev l.i := by
    intro w hw'
    obtain ⟨g, hg, env', hw'⟩ := mem_seqW hw'
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
    have ht := stmtW_tgt hw'
    refine ⟨fun x e => ?_, fun x e => ?_, ht.ne.2.1 _, ht.ne.2.2.1 _⟩ <;> rw [e] at ht
    · generalize he : Src.var l.i x = t at ht
      cases ht with
      | set y _ => exact hev (src_eq_var he.symm).1
      | inval y _ _ => exact hev (src_eq_var he.symm).1
      | _ => cases he
    · generalize he : Src.prop l.i x = t at ht
      cases ht with
      | set y _ => exact hev (src_eq_prop he.symm).1
      | inval y _ _ => exact hev (src_eq_prop he.symm).1
      | _ => cases he
  have hloc : ∀ l' ∈ derLabs p, l'.i = l.i → ∀ w ∈ evW0 p ev st.env, ¬ Loc p l' w.1 := by
    rintro l' _ hi w hw' (⟨_, x, _, _, _, e⟩ | ⟨_, e | e⟩) <;> rw [hi] at e
    · exact (hws w hw').2.1 x e
    · exact (hws w hw').2.2.1 e
    · exact (hws w hw').2.2.2 e
  -- a derived of the child does not change
  have hder : ∀ s, s = .ver l.i ∨ (∃ x, (p.comp l.i).props.contains x = true ∧ s = .prop l.i x) →
      s ∉ changed st.env (evW p ev st.env) := by
    intro s hs' h3
    obtain ⟨w, hw', rfl⟩ := changed_mem h3
    rcases mem_total hw' with h4 | ⟨l', h4, ⟨_, h5⟩, _⟩
    · rcases hs' with hs' | ⟨x, _, hs'⟩
      · exact (hws w h4).2.2.1 hs'
      · exact (hws w h4).2.1 x hs'
    · obtain ⟨h6, h7⟩ := mem_derLabs.mp h4
      have h8 := bodyL_loc h7 h5
      have hi : l'.i = l.i := by
        rcases h8 with ⟨_, _, _, _, _, e⟩ | ⟨_, e | e⟩ <;> rcases hs' with hs' | ⟨_, _, hs'⟩ <;> rw [hs'] at e <;>
          simp at e <;> first | exact e.symm | exact e.1.symm
      have hpar : l'.par = some q := flat_par_unique hw.distinct h6
        (flat_par (p := p) (sd := .client) (par := none) hq (r := .script) (Or.inl trivial)) hi
      have hpl : Plain p l' := by
        refine ⟨by rw [hi]; exact hm, fun k x a h9 h10 => ?_⟩
        rcases h8 with ⟨k', x', a', g1, g2, g3⟩ | ⟨g1, _⟩
        · rw [h9] at g1; cases g1
          rw [h10] at g2; cases g2
          rcases hs' with hs' | ⟨y, hy, hs'⟩ <;> rw [hs'] at g3
          · cases g3
          simp only [Src.prop.injEq] at g3
          obtain ⟨_, rfl⟩ := g3
          rw [hi]; exact ⟨hchild _ (List.contains_iff_mem.mp hy), hy⟩
        · rw [h9] at g1; cases g1
      refine der_unchanged hw h4 hpar (by rw [hi]; exact hne) (by rw [hi]; exact him) (by rw [hi]; exact hm)
        (cur_reach hw h h4 hpar hpl) (by rw [hi]; exact hnan) (hloc l' h4 hi) ?_ h8 h3
      rw [hi]
      intro a ha
      have := hval a ha
      rw [event_env] at this; exact this
  rcases h.recorded e with ⟨_, h3⟩ | ⟨env', _, h3⟩
  · rw [h3] at h2; cases h2
  · rw [h3, sys_reads hle] at h2
    rcases immutable_reads hr him hbody h2 with h4 | ⟨x, h4⟩ | ⟨t, h4, _⟩ | ⟨x, h5, h4⟩
    · exact hder s (Or.inl h4) h1
    · subst h4
      obtain ⟨w, hw', e⟩ := changed_mem h1
      rcases mem_total hw' with h4 | ⟨_, _, _, h4⟩
      · exact (hws w h4).1 x e
      · exact h4.ne.2.2.2.1 _ _ e
    · subst h4; exact hsub t h1
    · exact hder s (Or.inr ⟨x, h5, h4⟩) h1

/-- **A mutation by the parent does not run the callbacks of an immutable child**
    (legacy.lifecycle.immutable-props): in a program whose effects make no other changes, an event whose
    statements mutate objects of variables of the parent `q` calls no callback of the lists of the child `i`,
    whether the parent is immutable or not. The attributes are expressions without members, of variables of
    the parent that are not props of it (`immutable_same` has no such condition), the child does not write its
    props, and no prop is `NaN`. (In other programs `triggers_cause` and `update_signals_version` say which other
    change makes the callbacks run.) -/
theorem immutable_mutation (hw : p.Wf) {ex : Nat → Kind → Prop} (hsi : Silent p ex) (hex : ∀ i k, ¬ ex i k)
    {st : St} (h : p.Reach st) (hs : Settled p st) {q i : Nat} (hq : i ∈ p.tree.kids q)
    (him : (p.comp i).immutable = true) (hm : ∀ a ∈ p.args i, a.2.hasMem = false)
    (hown : ∀ a ∈ p.args i, ∀ x ∈ a.2.refs, (p.comp q).props.contains x = false)
    (hchild : ∀ x ∈ (p.comp i).props, (p.comp i).updated x = false)
    (hnan : ∀ a ∈ p.args i, evalE p q st.env a.2 ≠ .nan) {ev : Ev} {ss : List Stmt} (hev : evStmts p ev = (q, ss))
    (hmut : ∀ s ∈ ss, ∃ o k a, s = .mut o k a) (k : Which) (f : Nat) :
    NoCalls i k st (p.flush f (p.event ev st)) := by
  obtain ⟨_, _, hne⟩ := kids_ne hw.distinct hq
  refine immutable_same hw hsi hex h hs hq him hm hchild hnan (by rw [hev]; exact Ne.symm hne) (fun t ht => ?_)
    (fun a ha => ?_) k f
  · obtain ⟨w, hw', e⟩ := changed_mem ht
    rcases mem_total hw' with h4 | ⟨_, _, _, h4⟩
    · obtain ⟨g, hg, env', hw'⟩ := mem_seqW h4
      rw [hev] at hg
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hg
      obtain ⟨o, k, a, rfl⟩ := hmut s hs'
      simp only [stmtW] at hw'
      split at hw'
      · obtain ⟨g, hg, env'', hw'⟩ := mem_seqW hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · simp only [fieldW, List.mem_singleton] at hw'; subst hw'; cases e
        · rw [(invalidateW_fst hw').1] at e; exact src_ne.2.2.2.2 _ _ e
      · cases hw'
    · exact h4.ne.2.2.2.2.1 _ _ e
  · refine evalE_congr (hm a ha) fun x hx => ?_
    rw [event_env]
    unfold evW
    have hnd : ∀ l, ¬ DerTgt l (src p q x) := by
      intro l hd
      rcases src_cases p q x with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hown a ha x hx] at h1; cases h1
      · rw [h1] at hd; exact hd.ne.2.2.2.1 _ _ rfl
      · rw [h1] at hd; exact hd.ne.2.1 _ _ rfl
    rw [valOf_congr (total_keep hnd)]
    unfold evW0; rw [hev]
    refine seqW_inv (fun e => valOf e (src p q x) = valOf st.env (src p q x)) (fun g hg e he => ?_) rfl
    obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hg
    obtain ⟨o, k, b, rfl⟩ := hmut s hs'
    rw [mut_keeps]; exact he

end SvelteLegacy.Pkg91AnnexBLegacy13
