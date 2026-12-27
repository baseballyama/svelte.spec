/-
  Annex D.6 (SvelteRender), package 10-template-tags-11: the runs of the initializers of const tags
  (`SvelteRender/Pkg10TemplateTags11Get.lean`).

  * `prog_reads`: a run of a const tag reads only names that occur in its initializer or its pattern;
  * `commit`: the store after a run;
  * `get_spec`, `getS_spec`: a read yields the value of the binding for the present state variables and
    leaves it valid; `valid_get`: a valid binding is read without a run.

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags11Get

namespace SvelteRender.Pkg10TemplateTags11

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow05 (PKey toKey)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat Props Elems Key askQ evalE evalL evalPs bindP bindPs
  bindEs lookE out getP ownP keyP coerceP listP binop jsonP collectP referenceError noSlot strictEq)

set_option autoImplicit false

/-! ## The names that a run reads -/

/-- A computation reads only the names `R` of the scope. -/
def Only {α : Type} (R : List String) : P α → Prop
  | .ret _ | .throw _ => True
  | .note _ k => Only R k
  | .ask q k => (∀ x, q = .glob x → x ∈ R) ∧ ∀ v, Only R (k v)

theorem Only.bind {α β : Type} {R : List String} : ∀ {p : P α} {f : α → P β}, Only R p → (∀ a, Only R (f a)) →
    Only R (p >>= f)
  | .ret a, _, _, hf => hf a
  | .throw _, _, _, _ => trivial
  | .note _ k, _, h, hf => Only.bind (p := k) h hf
  | .ask _ k, _, h, hf => ⟨h.1, fun v => Only.bind (p := k v) (h.2 v) hf⟩

theorem Only.pure {α : Type} {R : List String} (a : α) : Only R (Pure.pure a : P α) := trivial

/-- The questions that are not about a name of the scope. -/
theorem Only.askQ {R : List String} {q : Q} (h : ∀ x, q ≠ .glob x) : Only R (askQ q) :=
  ⟨fun x hx => absurd hx (h x), fun _ => trivial⟩

theorem only_getP {R : List String} (v : Val) (k : PKey) : Only R (getP v k) := by
  cases v <;> first | trivial | exact Only.askQ (fun _ h => by cases h)

theorem only_ownP {R : List String} (v : Val) : Only R (ownP v) := by
  cases v <;> first | trivial | exact Only.askQ (fun _ h => by cases h)

theorem only_binop {R : List String} (op : String) (a b : Val) : Only R (binop op a b) := by
  unfold binop
  repeat' split
  all_goals trivial

theorem only_collect {α : Type} {R : List String} {f : α → P (Option String)} (h : ∀ a, Only R (f a)) :
    ∀ l : List α, Only R (collectP f l)
  | [] => trivial
  | a :: l => by
    simp only [collectP]
    exact Only.bind (h a) fun _ => Only.bind (only_collect h l) fun _ => trivial

theorem only_json {R : List String} : ∀ (n : Nat) (v : Val), Only R (jsonP n v)
  | 0, _ => trivial
  | n + 1, v => by
    simp only [jsonP]
    refine Only.bind (only_ownP v) fun c => ?_
    split
    · trivial
    · refine Only.bind (only_collect (fun e => ?_) _) fun _ => trivial
      exact Only.bind (only_json n _) fun _ => trivial
    · refine Only.bind (only_collect (fun e => ?_) _) fun _ => trivial
      exact Only.bind (only_json n _) fun _ => trivial
    all_goals trivial

section
variable {R : List String} {lk : String → P Val}

mutual
theorem only_evalE : ∀ (e : TE), (∀ x ∈ refs e, Only R (lk x)) → Only R (evalE lk e)
  | .lit _, _ => by simp only [evalE]; trivial
  | .var x, h => by simp only [evalE]; exact h x (by simp [refs])
  | .arr es, h => by
    simp only [evalE]
    exact Only.bind (only_evalL es (by simpa only [refs] using h)) fun _ => trivial
  | .obj kvs, h => by
    simp only [evalE]
    exact Only.bind (only_evalPs kvs (by simpa only [refs] using h)) fun _ => trivial
  | .mem e k o, h => by
    simp only [evalE]
    refine Only.bind (only_evalE e (by simpa only [refs] using h)) fun v => ?_
    split
    · trivial
    · exact only_getP _ _
  | .idx e i, h => by
    simp only [refs, List.mem_append] at h
    simp only [evalE]
    exact Only.bind (only_evalE e fun x hx => h x (.inl hx)) fun v =>
      Only.bind (only_evalE i fun x hx => h x (.inr hx)) fun _ => only_getP _ _
  | .un op e, h => by
    simp only [evalE]
    refine Only.bind (only_evalE e (by simpa only [refs] using h)) fun v => ?_
    split
    · trivial
    · split <;> trivial
  | .bin op a b, h => by
    simp only [refs, List.mem_append] at h
    have ha := only_evalE a fun x hx => h x (.inl hx)
    have hb := only_evalE b fun x hx => h x (.inr hx)
    simp only [evalE]
    refine Only.bind ha fun v => ?_
    repeat' split
    all_goals first
      | trivial
      | exact hb
      | exact Only.bind hb fun _ => only_binop _ _ _
  | .cond c a b, h => by
    simp only [refs, List.mem_append] at h
    simp only [evalE]
    refine Only.bind (only_evalE c fun x hx => h x (.inl hx)) fun v => ?_
    split
    · exact only_evalE a fun x hx => h x (.inr (.inl hx))
    · exact only_evalE b fun x hx => h x (.inr (.inr hx))
  | .call f args, h => by
    simp only [refs, List.mem_append] at h
    simp only [evalE]
    refine Only.bind (only_evalL args fun x hx => h x (.inr hx)) fun v => ?_
    split
    · exact Only.bind (only_json _ _) fun _ => trivial
    · trivial
theorem only_evalL : ∀ (es : List TE), (∀ x ∈ refsL es, Only R (lk x)) → Only R (evalL lk es)
  | [], _ => by simp only [evalL]; trivial
  | e :: es, h => by
    simp only [refsL, List.mem_append] at h
    simp only [evalL]
    exact Only.bind (only_evalE e fun x hx => h x (.inl hx)) fun _ =>
      Only.bind (only_evalL es fun x hx => h x (.inr hx)) fun _ => trivial
theorem only_evalPs : ∀ (kvs : List (String × TE)), (∀ x ∈ refsP kvs, Only R (lk x)) → Only R (evalPs lk kvs)
  | [], _ => by simp only [evalPs]; trivial
  | (k, e) :: kvs, h => by
    simp only [refsP, List.mem_append] at h
    simp only [evalPs]
    exact Only.bind (only_evalE e fun x hx => h x (.inl hx)) fun _ =>
      Only.bind (only_evalPs kvs fun x hx => h x (.inr hx)) fun _ => trivial
end
end

theorem only_glob {R : List String} {x : String} (h : x ∈ R) : Only R (askQ (.glob x)) :=
  ⟨fun y hy => by cases hy; exact h, fun _ => trivial⟩

theorem only_lookE {R all : List String} {E : Vals} {x : String} (h : x ∈ R) : Only R (lookE all E x) := by
  unfold lookE
  split
  · trivial
  · split
    · exact Only.askQ (fun _ h => by cases h)
    · exact only_glob h

section
variable {R all : List String}

theorem only_coerce (v : Val) : Only R (coerceP v) := by unfold coerceP; split <;> trivial
theorem only_listP (v : Val) : Only R (listP v) := by
  unfold listP
  refine Only.bind (only_ownP v) fun _ => ?_
  split <;> trivial

mutual
theorem only_bindP : ∀ (p : Pat) (v : Val) (E : Vals), (∀ x ∈ patRefs p, x ∈ R) → Only R (bindP all p v E)
  | .id _, _, _, _ => by simp only [bindP]; trivial
  | .obj ps, v, E, h => by
    simp only [bindP]
    exact Only.bind (only_coerce v) fun o => only_bindPs ps o [] E (by simpa only [patRefs] using h)
  | .arr es, v, E, h => by
    simp only [bindP]
    exact Only.bind (only_listP v) fun l => only_bindEs es l 0 E (by simpa only [patRefs] using h)
  | .dflt p e, v, E, h => by
    simp only [patRefs, List.mem_append] at h
    have h1 : ∀ v, Only R (bindP all p v E) := fun v => only_bindP p v E fun x hx => h x (.inr hx)
    cases v with
    | undef =>
      simp only [bindP]
      exact Only.bind (only_evalE e fun x hx => only_lookE (h x (.inl hx))) h1
    | _ => simp only [bindP]; exact h1 _
theorem only_bindPs : ∀ (ps : Props) (o : Val) (ks : List PKey) (E : Vals), (∀ x ∈ propRefs ps, x ∈ R) →
    Only R (bindPs all ps o ks E)
  | .nil, _, _, _, _ => by simp only [bindPs]; trivial
  | .rest _, o, _, _, _ => by simp only [bindPs]; exact Only.bind (only_ownP o) fun _ => trivial
  | .cons (.lit k) p ps, o, ks, E, h => by
    simp only [propRefs, List.mem_append] at h
    simp only [bindPs]
    refine Only.bind (show Only R (keyP (lookE all E) (.lit k)) from trivial) fun k' =>
      Only.bind (only_getP _ _) fun v => Only.bind (only_bindP p v E fun x hx => h x (.inl hx)) fun E' =>
      only_bindPs ps o _ E' fun x hx => h x (.inr hx)
  | .cons (.comp e) p ps, o, ks, E, h => by
    simp only [propRefs, List.mem_append] at h
    simp only [bindPs]
    refine Only.bind (Only.bind (only_evalE e fun x hx => only_lookE (h x (.inl hx))) fun _ => trivial) fun k' =>
      Only.bind (only_getP _ _) fun v => Only.bind (only_bindP p v E fun x hx => h x (.inr (.inl hx))) fun E' =>
      only_bindPs ps o _ E' fun x hx => h x (.inr (.inr hx))
theorem only_bindEs : ∀ (es : Elems) (l : Val) (n : Nat) (E : Vals), (∀ x ∈ elemRefs es, x ∈ R) →
    Only R (bindEs all es l n E)
  | .nil, _, _, _, _ => by simp only [bindEs]; trivial
  | .rest p, l, n, E, h => by
    simp only [bindEs]; exact only_bindP p _ E (by simpa only [elemRefs] using h)
  | .hole es, l, n, E, h => by
    simp only [bindEs]; exact only_bindEs es l _ E (by simpa only [elemRefs] using h)
  | .cons p es, l, n, E, h => by
    simp only [elemRefs, List.mem_append] at h
    simp only [bindEs]
    exact Only.bind (only_bindP p _ E fun x hx => h x (.inl hx)) fun E' =>
      only_bindEs es l _ E' fun x hx => h x (.inr hx)
end
end

theorem only_prog (d : Tag) : Only d.refs d.prog :=
  Only.bind (only_evalE d.init fun _ hx => only_glob (List.mem_append_left _ hx)) fun v =>
    only_bindP d.pat v [] fun _ hx => List.mem_append_right _ hx

theorem trace_only {α : Type} {R : List String} {p : P α} {ds : List Dep} {a : Except Val α} (h : Trace p ds a) :
    Only R p → ∀ dep ∈ ds, dep.1 ∈ R := by
  induction h with
  | ret | throw | askLate | other => exact fun _ _ h => by cases h
  | askThrow => exact fun ho dep hd => by cases List.mem_singleton.mp hd; exact ho.1 _ rfl
  | note _ ih => exact ih
  | ask _ ih =>
    intro ho dep hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ho.1 _ rfl
    · exact ih (ho.2 _) dep hd

/-- A run of a const tag reads only names that occur in the tag. -/
theorem prog_reads {d : Tag} {ds : List Dep} {V : Except Val Vals} (h : Trace d.prog ds V) : ∀ dep ∈ ds, dep.1 ∈ d.refs :=
  trace_only h (only_prog d)

/-! ## The store after a run -/

/-- Equal values that are not objects are the same value. -/
theorem strictEq_eq {a b : Val} (h : strictEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [strictEq, Val.beq] at h ⊢ <;> assumption

theorem same_eq {C : Cfg} {V W : Except Val Vals} (h : C.same V W = true) : V = W := by
  unfold Cfg.same at h
  split at h
  · simp only [Cfg.eqv, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, strictEq_eq h.2.1]
  · cases h

theorem next_spec (C : Cfg) (d : Tag) (m : Memo) (V : Except Val Vals) :
    m.ver ≤ C.next d (some m) V ∧ (C.next d (some m) V = m.ver → V = m.value) := by
  unfold Cfg.next
  split
  · cases ‹some m = none›
  · rename_i h _
    cases h
    split
    · exact ⟨Nat.le_refl _, fun _ => (same_eq ‹_›).symm⟩
    · exact ⟨Nat.le_succ _, fun h => by omega⟩
  · rename_i h _
    cases h
    exact ⟨Nat.le_succ _, fun h => by omega⟩

theorem sum_le {α : Type} (f g : α → Nat) (h : ∀ x, f x ≤ g x) : ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => Nat.le_refl _
  | x :: l => by simp only [List.map_cons, List.sum_cons]; have := h x; have := sum_le f g h l; omega

theorem sum_lt {α : Type} {f g : α → Nat} (h : ∀ x, f x ≤ g x) {y : α} (hy : f y < g y) :
    ∀ {l : List α}, y ∈ l → (l.map f).sum < (l.map g).sum
  | x :: l, hm => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · have := sum_le f g h l; omega
    · have := h x; have := sum_lt h hy hm; omega

section
variable {C : Cfg}

/-- The store after a completed run of the initializer of the cell `c`. -/
def Store.put (s : Store) (c : Nat) (d : Tag) (env : Scope) (m : Memo) : Store :=
  { s with cells := s.cells.set c (.live d env (some m)), log := s.log ++ [(c, d.label)] }

theorem put_self {s : Store} {c : Nat} {d : Tag} {env : Scope} {m : Memo} (hc : c < s.cells.length) :
    (s.put c d env m).cells[c]? = some (.live d env (some m)) := by
  simp [Store.put, hc]

theorem put_other {s : Store} {c c' : Nat} {d : Tag} {env : Scope} {m : Memo} (h : c' ≠ c) :
    (s.put c d env m).cells[c']? = s.cells[c']? := by
  simp only [Store.put]; exact List.getElem?_set_ne (Ne.symm h)

theorem put_runs (s : Store) (c c' : Nat) (d : Tag) (env : Scope) (m : Memo) :
    (s.put c d env m).runs c' = s.runs c' + if c = c' then 1 else 0 := by
  simp only [Store.runs, Store.put, List.filter_append, List.length_append]
  by_cases h : c = c' <;> simp [h]

mutual
/-- The change of a cell that is not valid keeps the valid bindings. -/
theorem put_valid {s : Store} {c : Nat} {d : Tag} {env : Scope} {m : Memo}
    (hn : ∀ m0, s.cells[c]? = some (.live d env (some m0)) → ∃ dep ∈ m0.deps, ¬ ValidS s env dep.1 dep.2.1)
    (hd : ∀ d' env' m0, s.cells[c]? = some (.live d' env' m0) → d' = d ∧ env' = env) :
    ∀ (b : Bnd) (k n : Nat), WfB s k b → Valid s b n → Valid (s.put c d env m) b n
  | .sig i, _, n, _, h => by simp only [Valid, Store.sig, Store.put] at h ⊢; exact h
  | .value _, _, _, _, h => by simp only [Valid] at h ⊢; exact h
  | .late c' _, _, _, _, h => by
    simp only [Valid] at h ⊢
    refine ⟨h.1, ?_⟩
    obtain ⟨d', env', m', h1⟩ := h.2
    by_cases hc : c' = c
    · subst hc; exact ⟨_, _, _, put_self (List.getElem?_eq_some_iff.mp h1).1⟩
    · exact ⟨_, _, _, (put_other hc).trans h1⟩
  | .tag c' d' x' env', k, n, hw, h => by
    simp only [WfB] at hw
    simp only [Valid] at h ⊢
    obtain ⟨m', h1, h2, h3⟩ := h
    by_cases hc : c' = c
    · subst hc
      obtain ⟨rfl, rfl⟩ := hd _ _ _ h1
      obtain ⟨dep, h4, h5⟩ := hn _ h1
      exact absurd (h3 dep h4) h5
    · exact ⟨m', by rw [put_other hc]; exact h1, h2,
        fun dep hm => put_validS hn hd env' c' dep.1 dep.2.1 hw.2.2 (h3 dep hm)⟩
theorem put_validS {s : Store} {c : Nat} {d : Tag} {env : Scope} {m : Memo}
    (hn : ∀ m0, s.cells[c]? = some (.live d env (some m0)) → ∃ dep ∈ m0.deps, ¬ ValidS s env dep.1 dep.2.1)
    (hd : ∀ d' env' m0, s.cells[c]? = some (.live d' env' m0) → d' = d ∧ env' = env) :
    ∀ (e : List (String × Bnd)) (k : Nat) (x : String) (n : Nat), WfS s k e → ValidS s e x n →
      ValidS (s.put c d env m) e x n
  | [], _, _, _, _, h => by simpa only [ValidS] using h
  | (y, b) :: e, k, x, n, hw, h => by
    simp only [WfS] at hw
    simp only [ValidS] at h ⊢
    split at h
    · rw [ite_eq_left ‹_›]; exact put_valid hn hd b k n hw.1 h
    · rw [ite_eq_right ‹_›]; exact put_validS hn hd e k x n hw.2 h
end

/-- A name has a version in the scope only with one value of the version. -/
theorem validS_ver {s : Store} {env : Scope} {x : String} {n : Nat} (h : ValidS s env x n) :
    verS C s env x = n := by
  obtain ⟨w, h⟩ := validS_cur (C := C) h
  simp [verS, h]

/-- The store after a run, which gave the values or the exception `V`: the new value has another version unless it is the same, only the cell of the
    run changes, and the invariant holds (const.lazy: the run is the first one, or a dependency has changed since
    the last one). -/
theorem commit {s : Store} {c : Nat} {d : Tag} {env : Scope} {old : Option Memo} {V : Except Val Vals} {ds : List Dep}
    (hi : Inv C s) (hc : c < s.cells.length) (hw : WfS s c env)
    (hcell : s.cells[c]? = some .uninit ∧ old = none ∨ s.cells[c]? = some (.live d env old))
    (hold : ∀ m, old = some m → ∃ dep ∈ m.deps, ∃ n w, curS C s env dep.1 = some (n, w) ∧ dep.2.1 < n)
    (ht : Trace d.prog ds V) (hr : Reads C s env ds) :
    Rel C s (s.put c d env ⟨V, C.next d old V, ds⟩) ∧ Inv C (s.put c d env ⟨V, C.next d old V, ds⟩) ∧
    Reads C (s.put c d env ⟨V, C.next d old V, ds⟩) env ds := by
  have hn : ∀ m0, s.cells[c]? = some (.live d env (some m0)) →
      ∃ dep ∈ m0.deps, ¬ ValidS s env dep.1 dep.2.1 := fun m0 h => by
    rcases hcell with ⟨h1, _⟩ | h1
    · rw [h1] at h; cases h
    · rw [h1] at h
      cases h
      obtain ⟨dep, h2, n, w, h3, h4⟩ := hold _ rfl
      refine ⟨dep, h2, fun hv => ?_⟩
      obtain ⟨w', h5⟩ := validS_cur (C := C) hv
      rw [h3] at h5
      cases h5
      exact Nat.lt_irrefl _ h4
  have hd : ∀ d' env' m0, s.cells[c]? = some (.live d' env' m0) → d' = d ∧ env' = env := fun d' env' m0 h => by
    rcases hcell with ⟨h1, _⟩ | h1
    · rw [h1] at h; cases h
    · rw [h1] at h; cases h; exact ⟨rfl, rfl⟩
  generalize hm : (⟨V, C.next d old V, ds⟩ : Memo) = m
  have hrel : Rel C s (s.put c d env m) := by
    refine ⟨rfl, fun c' d' env' m' h => ?_, fun b n w h => ?_, fun k b n hwb hv => put_valid hn hd b k n hwb hv,
      ⟨[(c, d.label)], rfl, by simp, fun e he => ?_, fun e he k d' x env' n hwb hv => ?_⟩,
      fun ho c' d' env' m' h => ?_⟩
    · by_cases hcc : c' = c
      · subst hcc
        obtain ⟨rfl, rfl⟩ := hd _ _ _ h
        exact ⟨_, put_self hc⟩
      · exact ⟨m', by rw [put_other hcc]; exact h⟩
    · cases b with
      | sig i => exact ⟨n, w, h, Nat.le_refl _, fun _ => rfl⟩
      | value v => exact ⟨n, w, h, Nat.le_refl _, fun _ => rfl⟩
      | late c' x => exact ⟨n, w, h, Nat.le_refl _, fun _ => rfl⟩
      | tag c' d' x env' =>
        by_cases hcc : c' = c
        · subst hcc
          simp only [cur, put_self hc]
          simp only [cur] at h
          rcases hcell with ⟨h1, _⟩ | h1
          · simp only [h1] at h; cases h
          · simp only [h1] at h
            cases old with
            | none => cases h
            | some m0 =>
              cases h
              obtain ⟨h2, h3⟩ := next_spec C d m0 V
              refine ⟨_, _, rfl, by rw [← hm]; exact h2, fun he => ?_⟩
              rw [← hm] at he ⊢
              rw [show V = m0.value from h3 he]
        · simp only [cur, put_other hcc] at h ⊢
          exact ⟨n, w, h, Nat.le_refl _, fun _ => rfl⟩
    · cases List.mem_singleton.mp he
      have hl : Lives s (s.put c d env m) := fun c' d' env' m' h => by
        by_cases hcc : c' = c
        · subst hcc
          obtain ⟨rfl, rfl⟩ := hd _ _ _ h
          exact ⟨_, put_self hc⟩
        · exact ⟨m', by rw [put_other hcc]; exact h⟩
      refine ⟨c + 1, d, "", env, m.ver, ?_, ?_⟩
      · simp only [WfB]
        exact ⟨Nat.lt_succ_self _, ⟨_, put_self hc⟩, WfS.mono hl (Nat.le_refl _) hw⟩
      · simp only [Valid]
        refine ⟨m, put_self hc, rfl, fun dep hdep => ?_⟩
        rw [← hm] at hdep
        exact put_validS hn hd _ _ _ _ hw (hr dep hdep).2
    · cases List.mem_singleton.mp he
      simp only [Valid] at hv
      obtain ⟨m0, h1, _, h2⟩ := hv
      obtain ⟨rfl, rfl⟩ := hd _ _ _ h1
      obtain ⟨dep, h3, h4⟩ := hn _ h1
      exact h4 (h2 dep h3)
    · by_cases hcc : c' = c
      · subst hcc
        rw [put_self hc] at h
        cases h
        have h0 : s.runs c' = 0 := by
          rcases hcell with ⟨h1, _⟩ | h1
          · exact hi.zero c' fun ⟨_, _, _, h⟩ => by rw [h1] at h; cases h
          · cases old with
            | none => exact hi.memo _ _ _ _ h1
            | some m0 =>
              obtain ⟨dep, h2, h3⟩ := hn _ h1
              exact absurd ((ho _ _ _ _ h1).2 dep h2) h3
        refine ⟨by rw [put_runs, h0]; simp, fun dep hdep => ?_⟩
        rw [← hm] at hdep
        exact put_validS hn hd _ _ _ _ hw (hr dep hdep).2
      · rw [put_other hcc] at h
        obtain ⟨h1, h2⟩ := ho _ _ _ _ h
        exact ⟨by rw [put_runs, ite_eq_right (Ne.symm hcc)]; exact h1,
          fun dep hdep => put_validS hn hd _ _ _ _ (hi.wf _ _ _ _ h) (h2 dep hdep)⟩
  have hr' : Reads C (s.put c d env m) env ds := hr.keep hrel hw
  refine ⟨hrel, ⟨fun c' d' env' m' h => ?_, fun c' d' env' m' h => ?_, fun c' h => ?_⟩, hr'⟩
  · by_cases hcc : c' = c
    · subst hcc
      rw [put_self hc] at h
      cases h
      exact hrel.wfS hw
    · rw [put_other hcc] at h
      exact hrel.wfS (hi.wf _ _ _ _ h)
  · by_cases hcc : c' = c
    · subst hcc
      rw [put_self hc] at h
      cases h
      subst hm
      refine ⟨ht, fun dep hdep => ⟨_, _, (hr' dep hdep).1, Nat.le_refl _, fun _ => rfl⟩, ?_,
        verS C (s.put c' d env _) env, fun _ => Nat.le_refl _,
        fun dep hdep => validS_ver (hr' dep hdep).2, ?_⟩
      · rw [put_runs]; simp
      · rw [put_runs, ite_eq_left rfl]
        rcases hcell with ⟨h1, h2⟩ | h1
        · rw [hi.zero c' (fun ⟨_, _, _, h⟩ => by rw [h1] at h; cases h)]; omega
        · have h2 := hi.memo _ _ _ _ h1
          cases old with
          | none => simp only [MemoOk] at h2; rw [h2]; omega
          | some m0 =>
            obtain ⟨h3, _, _, sn, h4, h5, h6⟩ := h2
            obtain ⟨dep, h7, n, w, h8, h9⟩ := hold _ rfl
            have h10 : changes d sn < changes d (verS C (s.put c' d env ⟨V, C.next d (some m0) V, ds⟩) env) := by
              refine sum_lt (y := dep.1) (fun x => Nat.le_trans (h4 x) (hrel.verS_le _ _)) ?_
                (List.mem_eraseDups.mpr (prog_reads h3 dep h7))
              rw [h5 dep h7]
              refine Nat.lt_of_lt_of_le ?_ (hrel.verS_le _ _)
              simpa [verS, h8] using h9
            omega
    · rw [put_other hcc] at h
      have h1 := hi.memo _ _ _ _ h
      have h2 : (s.put c d env m).runs c' = s.runs c' := by rw [put_runs, ite_eq_right (Ne.symm hcc)]; rfl
      cases m' with
      | none => simpa only [MemoOk, h2] using h1
      | some m0 =>
        obtain ⟨h3, h4, h5, sn, h6, h7, h8⟩ := h1
        exact ⟨h3, fun dep hdep => hrel.depOk (h4 dep hdep), by rw [h2]; exact h5, sn,
          fun x => Nat.le_trans (h6 x) (hrel.verS_le _ _), h7, by rw [h2]; exact h8⟩
  · have hcc : c ≠ c' := fun hcc => h (hcc ▸ ⟨_, _, _, put_self hc⟩)
    rw [put_runs, ite_eq_right hcc]
    exact hi.zero c' fun ⟨d', env', m', h1⟩ => by
      obtain ⟨m'', h2⟩ := hrel.live _ _ _ _ h1
      exact h ⟨_, _, _, h2⟩

/-- What a derived has after a run: its values or its exception. -/
def kept : Except Val Memo → Except Val Vals
  | .ok m => m.value
  | .error e => .error e

/-- What a run of an initializer does (step 3.b of sec-evaluateconsttags); `r` has no derived only if the run read a const
    tag that is not initialized. -/
structure RunOk (C : Cfg) (s : Store) (c : Nat) (d : Tag) (env : Scope) (r : Res Memo) : Prop where
  inv : Inv C r.2
  rel : Rel C s r.2
  value : kept r.1 = out (answers (look (C.lateV s) s.vals env)) d.prog
  above : ∀ c', c < c' → r.2.cells[c']? = s.cells[c']?
  length : r.2.cells.length = s.cells.length
  same : ∀ c', Live r.2 c' → Live s c' ∨ c' = c
  below : ∃ l, r.2.log = s.log ++ l ∧ ∀ e ∈ l, e.1 < c + 1
  ok : ∀ m, r.1 = .ok m → r.2.cells[c]? = some (.live d env (some m)) ∧ Reads C r.2 env m.deps ∧
    ∃ l, r.2.log = s.log ++ l ++ [(c, d.label)] ∧ ∀ e ∈ l, e.1 < c

theorem evalTag_spec {rd : String → Store → Res (Nat × Except Val Val)} {s : Store} {c : Nat} {d : Tag} {env : Scope}
    {old : Option Memo} (hrd : ReadS C c env rd) (hi : Inv C s) (hc : c < s.cells.length) (hw : WfS s c env)
    (hcell : s.cells[c]? = some .uninit ∧ old = none ∨ s.cells[c]? = some (.live d env old))
    (hold : ∀ m, old = some m → ∃ dep ∈ m.deps, ∃ n w, curS C s env dep.1 = some (n, w) ∧ dep.2.1 < n) :
    RunOk C s c d env (evalTag C rd c d env old s) := by
  obtain ⟨h1, h2, h3, h4⟩ := runP_spec hrd d.prog s hi hw
  unfold evalTag
  revert h1 h2 h3 h4
  generalize runP rd d.prog s = r
  obtain ⟨r, s1⟩ := r
  intro h1 h2 h3 h4
  simp only at h1 h2 h3 h4
  cases r with
  | error e =>
    refine ⟨h1, h2.toRel, h3, fun c' h => h2.above c' (Nat.le_of_lt h), h2.length, fun c' h => .inl (h2.same c' h),
      ?_, fun _ h => by cases h⟩
    obtain ⟨l, h5, h6⟩ := h2.below
    exact ⟨l, h5, fun e he => Nat.lt_succ_of_lt (h6 e he)⟩
  | ok a =>
    obtain ⟨V, ds⟩ := a
    obtain ⟨h5, h6⟩ := h4 V ds rfl
    have hc1 : c < s1.cells.length := h2.length ▸ hc
    have h7 := commit (s := s1) h1 hc1 (h2.toRel.wfS hw)
      (by rw [h2.above c (Nat.le_refl _)]; exact hcell)
      (fun m hm => by
        obtain ⟨dep, h8, n, w, h9, h10⟩ := hold m hm
        obtain ⟨n', w', h11, h12, _⟩ := h2.toRel.monoS _ _ _ _ h9
        exact ⟨dep, h8, n', w', h11, Nat.lt_of_lt_of_le h10 h12⟩) h5 h6
    obtain ⟨l, h8, h9⟩ := h2.below
    have h10 : (s1.put c d env ⟨V, C.next d old V, ds⟩).log = s.log ++ l ++ [(c, d.label)] := by
      simp only [Store.put, h8]
    refine ⟨h7.2.1, h2.toRel.trans h7.1, h3, fun c' h => (put_other (Nat.ne_of_gt h)).trans
      (h2.above c' (Nat.le_of_lt h)), ?_, fun c' h => ?_, ⟨l ++ [(c, d.label)], ?_, fun e he => ?_⟩,
      fun m hm => ?_⟩
    · exact (List.length_set ..).trans h2.length
    · by_cases hcc : c' = c
      · exact .inr hcc
      · obtain ⟨d', env', m', h⟩ := h
        exact .inl (h2.same c' ⟨_, _, _, (put_other (d := d) (env := env) hcc).symm.trans h⟩)
    · rw [← List.append_assoc]; exact h10
    · rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (h9 e he)
      · cases List.mem_singleton.mp he; exact Nat.lt_succ_self _
    · cases hm
      exact ⟨put_self hc1, h7.2.2, l, h10, h9⟩

theorem RunOk.quiet {s : Store} {c : Nat} {d : Tag} {env : Scope} {r : Res Memo} (h : RunOk C s c d env r)
    (hl : Live s c) : Quiet C (c + 1) s r.2 :=
  { h.rel with
    above := fun c' hc => h.above c' hc
    same := fun c' hc => (h.same c' hc).elim id (fun he => he ▸ hl)
    length := h.length
    below := h.below }

/-- Get(d) for the derived of a const tag: the value of a run now, with the cell valid. -/
theorem refresh_spec {rd : String → Store → Res (Nat × Except Val Val)} {s : Store} {c : Nat} {d : Tag} {env : Scope}
    (hrd : ReadS C c env rd) (hi : Inv C s) {mo : Option Memo} (hcell : s.cells[c]? = some (.live d env mo))
    (hw : WfS s c env) :
    Inv C (refresh C rd c d env s).2 ∧ Quiet C (c + 1) s (refresh C rd c d env s).2 ∧
    kept (refresh C rd c d env s).1 = out (answers (look (C.lateV s) s.vals env)) d.prog ∧
    ∀ m, (refresh C rd c d env s).1 = .ok m →
      (refresh C rd c d env s).2.cells[c]? = some (.live d env (some m)) ∧
      Reads C (refresh C rd c d env s).2 env m.deps := by
  have hlen : ∀ {s' : Store} {y : Cell}, s'.cells[c]? = some y → c < s'.cells.length := fun h =>
    (List.getElem?_eq_some_iff.mp h).1
  unfold refresh
  rw [hcell]
  cases mo with
  | none =>
    have h := evalTag_spec hrd hi (hlen hcell) hw (.inr hcell) (fun _ h => by cases h)
    exact ⟨h.inv, h.quiet ⟨_, _, _, hcell⟩, h.value, fun m hm => ⟨(h.ok m hm).1, (h.ok m hm).2.1⟩⟩
  | some m =>
    have h0 := hi.memo _ _ _ _ hcell
    obtain ⟨h1, h2, h3⟩ := check_spec hrd h0.1 s hi hw h0.2.1
    simp only
    revert h1 h2 h3
    generalize check rd m.deps s = r
    obtain ⟨r, s1⟩ := r
    intro h1 h2 h3
    cases r with
    | error e => exact ⟨h1, h2.le (Nat.le_succ _), h3.symm, fun _ h => by cases h⟩
    | ok b =>
      have hc1 : s1.cells[c]? = some (.live d env (some m)) := (h2.above c (Nat.le_refl _)).trans hcell
      cases b with
      | true =>
        exact ⟨h1, h2.le (Nat.le_succ _), h3.1.symm, fun _ h => by cases h; exact ⟨hc1, h3.2⟩⟩
      | false =>
        have h := evalTag_spec hrd h1 (hlen hc1) (h2.toRel.wfS hw) (.inr hc1) (fun _ he => by cases he; exact h3)
        refine ⟨h.inv, (h2.le (Nat.le_succ _)).trans (h.quiet ⟨_, _, _, hc1⟩), ?_,
          fun m hm => ⟨(h.ok m hm).1, (h.ok m hm).2.1⟩⟩
        have := h.value
        rw [h2.lateV, h2.toRel.vals] at this
        exact this

mutual
/-- **[const.value], [const.reactive]** Reading a binding, whatever was read and assigned before, yields its value
    for the present state variables, and leaves it valid. -/
theorem get_spec : ∀ (b : Bnd) (k : Nat) (s : Store), Inv C s → WfB s k b →
    ReadOk C k s (val (C.lateV s) s.vals b) (fun s' n w => cur C s' b = some (n, w)) (fun s' n => Valid s' b n)
      (get C b s)
  | .sig i, k, s, hi, _ => ⟨by simpa only [get] using hi, by simpa only [get] using Quiet.refl _ _,
      by simp only [get, val]; rfl, fun n w h => by
        simp only [get] at h ⊢
        cases h
        exact ⟨rfl, by simp only [Valid]⟩⟩
  | .value v, k, s, hi, _ => ⟨by simpa only [get] using hi, by simpa only [get] using Quiet.refl _ _,
      by simp only [get, val]; rfl, fun n w h => by
        simp only [get] at h ⊢
        cases h
        exact ⟨rfl, by simp only [Valid]⟩⟩
  | .late c x, k, s, hi, _ => by
    by_cases hl : Live s c
    · obtain ⟨d, env, m, h1⟩ := hl
      simp only [get, val, Cfg.lateV, h1]
      refine ⟨hi, Quiet.refl _ _, rfl, fun n w h => ?_⟩
      cases h
      exact ⟨rfl, by simp only [Valid]; exact ⟨trivial, _, _, _, h1⟩⟩
    · have h1 : get C (.late c x) s = (.error referenceError, s) ∧ C.lateV s c x = .error referenceError := by
        simp only [get, Cfg.lateV]
        constructor <;> split <;> first | rfl | exact absurd ⟨_, _, _, ‹_›⟩ hl
      rw [h1.1]
      simp only [val, h1.2]
      exact ⟨hi, Quiet.refl _ _, rfl, fun _ _ h => by cases h⟩
  | .tag c d x env, k, s, hi, hw => by
    simp only [WfB] at hw
    obtain ⟨hk, ⟨mo, hcell⟩, hw⟩ := hw
    obtain ⟨h1, h2, h3, h4⟩ := refresh_spec (getS_spec env c) hi hcell hw
    simp only [get, val, tagVal]
    revert h1 h2 h3 h4
    generalize refresh C (getS C env) c d env s = r
    obtain ⟨r, s1⟩ := r
    intro h1 h2 h3 h4
    cases r with
    | error e =>
      simp only [kept] at h3
      exact ⟨h1, h2.le hk, by simp only [Res.andThen, ← h3, got, pickR], fun _ _ h => by cases h⟩
    | ok m =>
      simp only [kept] at h3
      refine ⟨h1, h2.le hk, by simp only [Res.andThen, ← h3, got], fun n w h => ?_⟩
      obtain ⟨h5, h6⟩ := h4 m rfl
      cases h
      simp only [Res.andThen, cur, Valid]
      exact ⟨by rw [h5], m, h5, rfl, fun dep hd => (h6 dep hd).2⟩
theorem getS_spec : ∀ (env : List (String × Bnd)) (k : Nat), ReadS C k env (getS C env)
  | [], k => fun s hi _ x => ⟨by simpa only [getS] using hi, by simpa only [getS] using Quiet.refl _ _,
      by simp only [getS, look]; rfl, fun _ _ h => by
        simp only [getS] at h ⊢; cases h; exact ⟨rfl, by simp only [ValidS]⟩⟩
  | (y, b) :: env, k => fun s hi hw x => by
    simp only [WfS] at hw
    by_cases hy : y = x
    · have h := get_spec b k s hi hw.1
      simp only [getS, look, curS, ValidS, ite_eq_left hy]
      exact h
    · have h := getS_spec env k s hi hw.2 x
      simp only [getS, look, curS, ValidS, ite_eq_right hy]
      exact h
end

/-! ## Reads without a run -/

theorem check_valid {rd : String → Store → Res (Nat × Except Val Val)} {s : Store} : ∀ {ds : List Dep},
    (∀ dep ∈ ds, rd dep.1 s = (.ok (dep.2.1, dep.2.2), s)) → check rd ds s = (.ok true, s)
  | [], _ => rfl
  | dep :: ds, h => by
    obtain ⟨x, n, w⟩ := dep
    have h1 := h _ (.head _)
    simp only at h1
    simp only [check, h1, Res.andThen, ite_true]
    exact check_valid fun dep hd => h dep (.tail _ hd)

mutual
/-- **[const.lazy]** Reading a valid binding runs no initializer and changes nothing: a derived that has run is not
    run again while nothing that it depends on changes, also if the run threw. -/
theorem valid_get {s : Store} (hi : Inv C s) : ∀ (b : Bnd) (k n : Nat) (w : Except Val Val), WfB s k b → Valid s b n →
    cur C s b = some (n, w) → get C b s = (.ok (n, w), s)
  | .sig i, _, n, w, _, _, h => by simp only [cur] at h; cases h; simp only [get]
  | .value v, _, n, w, _, _, h => by simp only [cur] at h; cases h; simp only [get]
  | .late c x, _, n, w, _, hv, h => by
    simp only [Valid] at hv
    obtain ⟨_, _, _, _, h1⟩ := hv
    simp only [cur] at h
    cases h
    simp only [get, h1]
  | .tag c d x env, k, n, w, hw, hv, h => by
    simp only [WfB] at hw
    simp only [Valid] at hv
    obtain ⟨m, h1, h2, h3⟩ := hv
    simp only [cur, h1, Option.some.injEq, Prod.mk.injEq] at h
    have h4 := hi.memo _ _ _ _ h1
    have h5 : check (getS C env) m.deps s = (.ok true, s) := check_valid fun dep hd => by
      obtain ⟨n', w', h6, _, h7⟩ := h4.2.1 dep hd
      obtain ⟨w'', h8⟩ := validS_cur (C := C) (h3 dep hd)
      rw [h6] at h8
      cases h8
      rw [h7 rfl] at h6
      exact valid_getS hi env c dep.1 dep.2.1 dep.2.2 hw.2.2 (h3 dep hd) h6
    simp only [get, refresh, h1, h5, Res.andThen, ite_true, h.2, h2]
theorem valid_getS {s : Store} (hi : Inv C s) : ∀ (env : List (String × Bnd)) (k : Nat) (x : String) (n : Nat)
    (w : Except Val Val), WfS s k env → ValidS s env x n → curS C s env x = some (n, w) →
    getS C env x s = (.ok (n, w), s)
  | [], _, _, _, _, _, _, h => by simp only [curS] at h; cases h; simp only [getS]
  | (y, b) :: env, k, x, n, w, hw, hv, h => by
    simp only [WfS] at hw
    simp only [ValidS] at hv
    simp only [curS] at h
    simp only [getS]
    split at hv
    · rw [ite_eq_left ‹_›] at h ⊢; exact valid_get hi b k n w hw.1 hv h
    · rw [ite_eq_right ‹_›] at h ⊢; exact valid_getS hi env k x n w hw.2 hv h
end

end

end SvelteRender.Pkg10TemplateTags11
