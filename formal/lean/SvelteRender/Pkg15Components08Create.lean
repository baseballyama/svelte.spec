/-
  Annex D.6 (SvelteRender), package 15-components-08: the creation of instances (sec-instantiatecomponent,
  sec-instantiatefragment): every component element and every element of the template gets its node, every
  statement that registers a callback gets its user effect, each instance gets sources of its own, and no
  callback runs.
-/
import SvelteRender.Pkg15Components08State

namespace SvelteRender.Pkg15Components08

open SvelteRender.Comp (Path)

/-! ## The shape of the tree -/

mutual
/-- The tree fits what has been created: see `wfS`. The scope of a block is that of an instance.
    See sec-instantiatecomponent. -/
def wfE (M : List Made) : Eff → Prop
  | .user _ => True
  | .block b _ subs => InstEnv M b.env ∧ wfSL M subs

/-- `wfE` of a list of effects. See sec-instantiatecomponent. -/
def wfEL (M : List Made) : List Eff → Prop
  | [] => True
  | e :: es => wfE M e ∧ wfEL M es

/-- The user effects directly in a branch are exactly those that the statements and the directives of its nodes
    register (sec-onmount step 4, sec-ondestroy, sec-createusereffect). -/
def wfS (M : List Made) : Sub → Prop
  | .mk _ _ _ _ ns kids => (∀ n ∈ ns, n < M.length) ∧ (∀ u, Eff.user u ∈ kids ↔ u.key.n ∈ ns ∧ IsUser M u) ∧ wfEL M kids

/-- `wfS` of a list of branches. See sec-instantiatecomponent. -/
def wfSL (M : List Made) : List Sub → Prop
  | [] => True
  | x :: xs => wfS M x ∧ wfSL M xs
end

mutual
/-- Every block shows the branch that it has selected; its other branches play their outros.
    See sec-updatebranchslot. -/
def settledE : Eff → Prop
  | .user _ => True
  | .block _ key subs => settledSL (some key) subs

/-- `settledE` of a list of effects. See sec-updatebranchslot. -/
def settledEL : List Eff → Prop
  | [] => True
  | e :: es => settledE e ∧ settledEL es

/-- `settledE` of a branch. See sec-updatebranchslot. -/
def settledS (key : Option Nat) : Sub → Prop
  | .mk k sh inert _ _ kids => inert = true ∨ ((∀ k', key = some k' → k = k') ∧ sh = true ∧ settledEL kids)

/-- `settledS` of a list of branches. See sec-updatebranchslot. -/
def settledSL (key : Option Nat) : List Sub → Prop
  | [] => True
  | x :: xs => settledS key x ∧ settledSL key xs
end

mutual
/-- `ShowsE p t l`: an instantiation of the node `t` at the place `p` creates the instances and elements `l`, in
    document order: every component element and every element of the template, and of one branch of each block
    (component.instance.in-place, sec-createbranchslot). -/
inductive ShowsE : Path → Tmpl → List (Path × What) → Prop
  | comp (p : Path) (ps : List Nat) (ss : List Stmt) (b : List Tmpl) (l : List (Path × What)) :
      ShowsL p 0 b l → ShowsE p (.comp ps ss b) ((p, .inst ps ss) :: l)
  | el (p : Path) (f : Bool) (ds : List Dir) : ShowsE p (.el f ds) [(p, .el ds)]
  | thens (p : Path) (i : Nat) (a b : List Tmpl) (l : List (Path × What)) :
      ShowsL (p ++ [0]) 0 a l → ShowsE p (.iff i a b) l
  | elses (p : Path) (i : Nat) (a b : List Tmpl) (l : List (Path × What)) :
      ShowsL (p ++ [1]) 0 b l → ShowsE p (.iff i a b) l

/-- `ShowsE` of the nodes of a fragment from position `j`. See sec-instantiatefragment. -/
inductive ShowsL : Path → Nat → List Tmpl → List (Path × What) → Prop
  | nil (p : Path) (j : Nat) : ShowsL p j [] []
  | cons (p : Path) (j : Nat) (t : Tmpl) (ts : List Tmpl) (l l' : List (Path × What)) :
      ShowsE (p ++ [j]) t l → ShowsL p (j + 1) ts l' → ShowsL p j (t :: ts) (l ++ l')
end

theorem isUser_append {M N : List Made} {u : User} (h : u.key.n < M.length) : IsUser (M ++ N) u ↔ IsUser M u := by
  unfold IsUser; rw [want_append h, List.getElem?_append_left h]

theorem isUser_lt {M : List Made} {u : User} (h : IsUser M u) : u.key.n < M.length := want_lt h.1

mutual
theorem wfE_append {M N : List Made} : ∀ (e : Eff), wfE M e → wfE (M ++ N) e
  | .user _, _ => trivial
  | .block _ _ subs, h => ⟨instEnv_append h.1, wfSL_append subs h.2⟩

theorem wfEL_append {M N : List Made} : ∀ (es : List Eff), wfEL M es → wfEL (M ++ N) es
  | [], _ => trivial
  | e :: es, h => ⟨wfE_append e h.1, wfEL_append es h.2⟩

theorem wfS_append {M N : List Made} : ∀ (x : Sub), wfS M x → wfS (M ++ N) x
  | .mk _ _ _ _ ns kids, ⟨h1, h2, h3⟩ => by
    refine ⟨fun n hn => by have := h1 n hn; simp; omega, fun u => ?_, wfEL_append kids h3⟩
    rw [h2 u]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, (isUser_append (isUser_lt b)).mpr b⟩
    · rintro ⟨a, b⟩; exact ⟨a, (isUser_append (h1 _ a)).mp b⟩

theorem wfSL_append {M N : List Made} : ∀ (xs : List Sub), wfSL M xs → wfSL (M ++ N) xs
  | [], _ => trivial
  | x :: xs, h => ⟨wfS_append x h.1, wfSL_append xs h.2⟩
end

theorem wfEL_app {M : List Made} : ∀ (a b : List Eff), wfEL M (a ++ b) ↔ wfEL M a ∧ wfEL M b
  | [], b => by simp [wfEL]
  | e :: es, b => by simp [wfEL, wfEL_app es b, and_assoc]

theorem wfSL_app {M : List Made} : ∀ (a b : List Sub), wfSL M (a ++ b) ↔ wfSL M a ∧ wfSL M b
  | [], b => by simp [wfSL]
  | e :: es, b => by simp [wfSL, wfSL_app es b, and_assoc]

theorem settledEL_app : ∀ (a b : List Eff), settledEL (a ++ b) ↔ settledEL a ∧ settledEL b
  | [], b => by simp [settledEL]
  | e :: es, b => by simp [settledEL, settledEL_app es b, and_assoc]

theorem settledSL_app (k : Option Nat) : ∀ (a b : List Sub), settledSL k (a ++ b) ↔ settledSL k a ∧ settledSL k b
  | [], b => by simp [settledSL]
  | e :: es, b => by simp [settledSL, settledSL_app k es b, and_assoc]

theorem nodesEL_app (v : Bool) : ∀ (a b : List Eff), nodesEL v (a ++ b) = nodesEL v a ++ nodesEL v b
  | [], b => rfl
  | e :: es, b => by simp [nodesEL, nodesEL_app v es b]

theorem nodesSL_app (v : Bool) : ∀ (a b : List Sub), nodesSL v (a ++ b) = nodesSL v a ++ nodesSL v b
  | [], b => rfl
  | e :: es, b => by simp [nodesSL, nodesSL_app v es b]

/-- A list of user effects only. -/
theorem users_only {M : List Made} (v : Bool) : ∀ (es : List Eff), (∀ e ∈ es, ∃ u, e = .user u) →
    nodesEL v es = [] ∧ wfEL M es ∧ settledEL es
  | [], _ => ⟨rfl, trivial, trivial⟩
  | e :: es, h => by
    obtain ⟨u, rfl⟩ := h _ (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3⟩ := users_only (M := M) v es fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨h1, ⟨trivial, h2⟩, ⟨trivial, h3⟩⟩

/-! ## Instance scripts -/

/-- What the script of the instance `n` changes: sources and the log, in which no callback is called.
    See sec-component-structure-runtime. -/
structure Calm (n : Nat) (s s' : St) : Prop where
  made : s'.made = s.made
  doc : s'.doc = s.doc
  dyn : s'.dyn = s.dyn
  log : ∃ es, s'.log = s.log ++ es ∧ (∀ x ∈ es, x.isRun = false ∧ x.isClean = false) ∧
    ∀ m i, m ≠ n → hist es m i = []

theorem Calm.refl (n : Nat) (s : St) : Calm n s s := ⟨rfl, rfl, rfl, [], by simp, by simp, fun _ _ _ => rfl⟩

theorem Calm.trans {n : Nat} {a b c : St} (h : Calm n a b) (g : Calm n b c) : Calm n a c := by
  obtain ⟨es, h1, h2, h3⟩ := h.log
  obtain ⟨es', g1, g2, g3⟩ := g.log
  refine ⟨g.made.trans h.made, g.doc.trans h.doc, g.dyn.trans h.dyn, es ++ es', by rw [g1, h1, List.append_assoc], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · exact g2 x hx
  · intro m i hm; rw [hist_append, h3 m i hm, g3 m i hm]; rfl

theorem ops_calm {e : Env} {s s' : St} (h : Ops e s s') : Calm e.inst s s' := by
  obtain ⟨es, h1, h2, _, _, h5⟩ := ops_counts h
  exact ⟨h.made, h.doc, h.dyn, es, h1, h2, fun m i hm => h5 m i (.inl hm)⟩

/-- The state while the script of the instance `n`, whose scope is `e` so far, runs.
    See sec-component-structure-runtime. -/
structure Scr (M : List Made) (s : St) (e : Env) : Prop where
  inst : e.inst = M.length
  vars : Vars s fun x => InstEnv M x ∨ x = e
  log : LogOk s.log
  rest : ∀ i, e.vars.length ≤ i → hist s.log e.inst i = []

theorem instEnv_ne {M : List Made} {x : Env} (h : InstEnv M x) : x.inst < M.length := by
  obtain ⟨m, hm, _⟩ := h; exact getElem?_lt hm

theorem hist_decl (n i v n' i' : Nat) : hist [.decl n i v] n' i' = if n = n' ∧ i = i' then [v] else [] := by
  simp only [hist, List.filterMap_cons, List.filterMap_nil]
  split <;> rename_i h <;> split at h <;> simp_all

/-- A declaration gives the variable a new source: no other scope has it (component.instance.independent). -/
theorem declare_spec {M : List Made} {s : St} {e : Env} (h : Scr M s e) (v : Nat) :
    Scr M (declare e v s).2 (declare e v s).1 ∧ Calm e.inst s (declare e v s).2 ∧
      (declare e v s).1.vars.length = e.vars.length + 1 ∧ (declare e v s).1.inst = e.inst ∧
      hist (declare e v s).2.log e.inst e.vars.length = [v] := by
  have hval : ∀ a, a < s.srcs.length → (declare e v s).2.val a = s.val a := by
    intro a ha; simp [declare, St.val, St.put, List.getElem?_append_left ha]
  have hnew : (declare e v s).2.val s.srcs.length = v := by simp [declare, St.val, St.put]
  have hlog : (declare e v s).2.log = s.log ++ [.decl e.inst e.vars.length v] := rfl
  have hlen : (declare e v s).2.srcs.length = s.srcs.length + 1 := by simp [declare, St.put]
  have hsplit : ∀ i a, (e.vars ++ [s.srcs.length])[i]? = some a →
      e.vars[i]? = some a ∨ (i = e.vars.length ∧ a = s.srcs.length) := by
    intro i a hi
    by_cases hl : i < e.vars.length
    · rw [List.getElem?_append_left hl] at hi; exact .inl hi
    · have := getElem?_lt hi
      simp at this
      have : i = e.vars.length := by omega
      subst this
      simp at hi; exact .inr ⟨rfl, hi.symm⟩
  refine ⟨⟨h.inst, ⟨?_, ?_, ?_⟩, logOk_snoc h.log trivial, ?_⟩, ⟨rfl, rfl, rfl, _, rfl, ?_, ?_⟩, by simp [declare], rfl, ?_⟩
  · intro x hx i a hi
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := h.vars.val x (.inl hx) i a hi
      refine ⟨by omega, ?_⟩
      have : x.inst ≠ e.inst := by have := instEnv_ne hx; rw [h.inst]; omega
      rw [hlog, hist_append, hist_decl, ite_eq_right (fun hc => this hc.1.symm), List.append_nil, hval a h1, h2]
    · rcases hsplit i a hi with hi | ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := h.vars.val e (.inr rfl) i a hi
        refine ⟨by omega, ?_⟩
        have := getElem?_lt hi
        rw [show (declare e v s).1.inst = e.inst from rfl, hlog, hist_append, hist_decl,
          ite_eq_right (fun hc => by omega), List.append_nil, hval a h1, h2]
      · refine ⟨by omega, ?_⟩
        rw [show (declare e v s).1.inst = e.inst from rfl, hlog, hist_append, hist_decl, hnew]; simp
  · intro x y hx hy i j a hi hj
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact h.vars.inj x y (.inl hx) (.inl hy) i j a hi hj
    · rcases hsplit j a hj with hj | ⟨rfl, rfl⟩
      · obtain ⟨rfl, _⟩ := h.vars.inj x e (.inl hx) (.inr rfl) i j a hi hj
        have := instEnv_ne hx; rw [h.inst] at this; omega
      · have := (h.vars.val x (.inl hx) i _ hi).1; omega
    · rcases hsplit i a hi with hi | ⟨rfl, rfl⟩
      · obtain ⟨rfl, _⟩ := h.vars.inj e y (.inr rfl) (.inl hy) i j a hi hj
        have := instEnv_ne hy; rw [h.inst] at this; omega
      · have := (h.vars.val y (.inl hy) j _ hj).1; omega
    · refine ⟨rfl, ?_⟩
      rcases hsplit i a hi with hi | ⟨rfl, hi'⟩ <;> rcases hsplit j a hj with hj | ⟨rfl, hj'⟩
      · exact (h.vars.inj e e (.inr rfl) (.inr rfl) i j a hi hj).2
      · have := (h.vars.val e (.inr rfl) i _ hi).1; omega
      · have := (h.vars.val e (.inr rfl) j _ hj).1; omega
      · rfl
  · intro x y hx hy hxy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact h.vars.fn x y (.inl hx) (.inl hy) hxy
    · have := instEnv_ne hx; rw [hxy, show (declare e v s).1.inst = e.inst from rfl, h.inst] at this; omega
    · have := instEnv_ne hy; rw [← hxy, show (declare e v s).1.inst = e.inst from rfl, h.inst] at this; omega
    · rfl
  · intro i hi
    have hi' : e.vars.length + 1 ≤ i := by simpa [declare] using hi
    rw [show (declare e v s).1.inst = e.inst from rfl, hlog, hist_append, hist_decl,
      ite_eq_right (fun hc => by omega), h.rest i (by omega)]; rfl
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, rfl⟩
  · intro m i hm; rw [hist_decl, ite_eq_right (fun hc => hm hc.1.symm)]
  · rw [hlog, hist_append, hist_decl, h.rest _ (Nat.le_refl _)]; simp

/-- What the script of an instance gives, from statement `r` on: every declaration in it a new variable with
    its initial value, and every statement that registers a callback one deferred effect.
    See sec-component-structure-runtime. -/
structure ScriptOk (ps : List Nat) (r : Nat) (ss : List Stmt) (e : Env) (ds : List (Nat × Decl)) (s : St)
    (x : Env × List (Nat × Decl) × St) : Prop where
  inst : x.1.inst = e.inst
  scr : Scr s.made x.2.2 x.1
  calm : Calm e.inst s x.2.2
  len : x.1.vars.length = e.vars.length + (inits ps ss).length
  init : ∀ i v, (inits ps ss)[i]? = some v → (hist x.2.2.log e.inst (e.vars.length + i)).head? = some v
  effs : ∀ r' d, (r', d) ∈ x.2.1 ↔ (r', d) ∈ ds ∨ ∃ j, r' = r + j ∧ (ss[j]?).bind Stmt.decl = some d

theorem script_decl {ps : List Nat} {r : Nat} {st : Stmt} {ss : List Stmt} {e : Env} {ds : List (Nat × Decl)} {s : St}
    {x : Env × List (Nat × Decl) × St} {v : Nat} (h : Scr s.made s e) (hst : st.decl = none)
    (hi : inits ps (st :: ss) = v :: inits ps ss)
    (g : ScriptOk ps (r + 1) ss (declare e v s).1 ds (declare e v s).2 x) : ScriptOk ps r (st :: ss) e ds s x := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := declare_spec h v
  refine ⟨g.inst.trans d4, g.scr, d2.trans (by rw [← d4]; exact g.calm), ?_, ?_, ?_⟩
  · rw [g.len, d3, hi]; simp; omega
  · intro i w hw
    rw [hi] at hw
    cases i with
    | zero =>
      obtain ⟨es, e1, _⟩ := g.calm.log
      rw [Nat.add_zero, e1, hist_append, d5]
      simpa using hw
    | succ i =>
      have := g.init i w (by simpa using hw)
      rw [d3, d4] at this
      rw [show e.vars.length + (i + 1) = e.vars.length + 1 + i by omega]; exact this
  · intro r' d
    rw [g.effs r' d]
    constructor
    · rintro (hx | ⟨j, rfl, hj⟩)
      · exact .inl hx
      · exact .inr ⟨j + 1, by omega, by simpa using hj⟩
    · rintro (hx | ⟨j, rfl, hj⟩)
      · exact .inl hx
      · cases j with
        | zero => simp [hst] at hj
        | succ j => exact .inr ⟨j, by omega, by simpa using hj⟩

theorem script_eff {ps : List Nat} {r : Nat} {st : Stmt} {ss : List Stmt} {e : Env} {ds : List (Nat × Decl)} {s : St}
    {x : Env × List (Nat × Decl) × St} {c : Decl} (hst : st.decl = some c) (hi : inits ps (st :: ss) = inits ps ss)
    (g : ScriptOk ps (r + 1) ss e (ds ++ [(r, c)]) s x) : ScriptOk ps r (st :: ss) e ds s x := by
  refine ⟨g.inst, g.scr, g.calm, by rw [hi]; exact g.len, by rw [hi]; exact g.init, fun r' d => ?_⟩
  rw [g.effs r' d]
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ((hx | ⟨rfl, rfl⟩) | ⟨j, rfl, hj⟩)
    · exact .inl hx
    · exact .inr ⟨0, rfl, by simp [hst]⟩
    · exact .inr ⟨j + 1, by omega, by simpa using hj⟩
  · rintro (hx | ⟨j, rfl, hj⟩)
    · exact .inl (.inl hx)
    · cases j with
      | zero => simp [hst] at hj; exact .inl (.inr ⟨rfl, hj.symm⟩)
      | succ j => exact .inr ⟨j, by omega, by simpa using hj⟩

theorem runScript_spec (ps : List Nat) : ∀ (ss : List Stmt) (r : Nat) (e : Env) (ds : List (Nat × Decl)) (s : St),
    Scr s.made s e → ScriptOk ps r ss e ds s (runScript ps r ss e ds s)
  | [], r, e, ds, s, h => ⟨rfl, h, Calm.refl _ s, by simp [runScript, inits], by simp [inits], by simp [runScript]⟩
  | st :: ss, r, e, ds, s, h => by
    cases st with
    | state v => exact script_decl h rfl rfl (runScript_spec ps ss (r + 1) _ ds _ (declare_spec h v).1)
    | prop k => exact script_decl h rfl rfl (runScript_spec ps ss (r + 1) _ ds _ (declare_spec h _).1)
    | onMount b t => exact script_eff rfl rfl (runScript_spec ps ss (r + 1) e _ s h)
    | onDestroy => exact script_eff rfl rfl (runScript_spec ps ss (r + 1) e _ s h)
    | effect b t => exact script_eff rfl rfl (runScript_spec ps ss (r + 1) e _ s h)
    | now ops =>
      obtain ⟨o1, o2, o3⟩ := runOps_spec (e := e) (E := fun x => InstEnv s.made x ∨ x = e) (.inr rfl) ops h.vars h.log
      obtain ⟨es, l1, _, _, _, l5⟩ := ops_counts o3
      have h' : Scr (runOps e ops s).made (runOps e ops s) e := by
        rw [o3.made]
        exact ⟨h.inst, o1, o2, fun i hi => by rw [l1, hist_append, h.rest i hi, l5 _ i (.inr hi)]; rfl⟩
      have g := runScript_spec ps ss (r + 1) e ds (runOps e ops s) h'
      refine ⟨g.inst, by rw [← o3.made]; exact g.scr, (ops_calm o3).trans g.calm, g.len, g.init, fun r' d => ?_⟩
      show (r', d) ∈ (runScript ps (r + 1) ss e ds (runOps e ops s)).2.1 ↔ _
      rw [g.effs r' d]
      constructor
      · rintro (hx | ⟨j, rfl, hj⟩)
        · exact .inl hx
        · exact .inr ⟨j + 1, by omega, by simpa using hj⟩
      · rintro (hx | ⟨j, rfl, hj⟩)
        · exact .inl hx
        · cases j with
          | zero => simp [Stmt.decl] at hj
          | succ j => exact .inr ⟨j, by omega, by simpa using hj⟩

/-! ## The creation of a fragment -/

/-- What an instantiation changes: created nodes are added, and no callback and no teardown is called.
    See sec-instantiatecomponent. -/
structure Grown (s s' : St) : Prop where
  made : ∃ ms, s'.made = s.made ++ ms
  doc : s'.doc = s.doc
  dyn : s'.dyn = s.dyn
  log : ∃ es, s'.log = s.log ++ es ∧ ∀ x ∈ es, x.isRun = false ∧ x.isClean = false

theorem Grown.refl (s : St) : Grown s s := ⟨⟨[], by simp⟩, rfl, rfl, [], by simp, by simp⟩

theorem Grown.trans {a b c : St} (h : Grown a b) (g : Grown b c) : Grown a c := by
  obtain ⟨ms, h1⟩ := h.made
  obtain ⟨es, h2, h3⟩ := h.log
  obtain ⟨ms', g1⟩ := g.made
  obtain ⟨es', g2, g3⟩ := g.log
  refine ⟨⟨ms ++ ms', by rw [g1, h1, List.append_assoc]⟩, g.doc.trans h.doc, g.dyn.trans h.dyn, es ++ es',
    by rw [g2, h2, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h3 x hx
  · exact g3 x hx

theorem Grown.le {s s' : St} (h : Grown s s') : s.made.length ≤ s'.made.length := by
  obtain ⟨ms, h1⟩ := h.made; rw [h1]; simp

/-- The created fragment `f`, for the created nodes from number `a` on: `l` says what they are. All of its
    nodes are created, their user effects are in it, and `ready` has been logged for each.
    See sec-instantiatecomponent. -/
structure Born (a : Nat) (s' : St) (f : Frag) (l : List (Path × What)) : Prop where
  vis : ∀ v, nodesEL v f.effs = (nodesEL true f.effs).map fun x => (x.1, v)
  nd : (f.ns ++ (nodesEL true f.effs).map (·.1)).Nodup
  ids : ∀ n, n ∈ f.ns ++ (nodesEL true f.effs).map (·.1) ↔ a ≤ n ∧ n < s'.made.length
  user : ∀ u, Eff.user u ∈ f.effs ↔ u.key.n ∈ f.ns ∧ IsUser s'.made u
  wf : wfEL s'.made f.effs
  settled : settledEL f.effs
  ready : ∀ n, a ≤ n → n < s'.made.length → Ev.ready n ∈ s'.log
  what : (s'.made.drop a).map (fun m => (m.path, m.what)) = l

theorem keyOk_made {M N : List Made} {l : List Ev} {k : Key} {d : Dyn} (h : KeyOk M l k d) : KeyOk (M ++ N) l k d := by
  refine ⟨h.1, fun hr => ?_⟩
  obtain ⟨c, h1, h2⟩ := h.2 hr
  exact ⟨c, by rw [want_append (want_lt h1)]; exact h1, h2⟩

theorem sinv_ready {s : St} (h : SInv s) (n : Nat) : SInv (s.put (.ready n)) := by
  refine ⟨vars_put h.vars rfl rfl fun _ _ _ _ => rfl, logOk_snoc h.log trivial, fun k => keyOk_ext (h.dyn k) rfl rfl,
    fun k c hk => ?_, h.owner, fun m x ps ss h1 h2 => ?_, fun m i hm => ?_, h.deps⟩
  · simp only [St.put, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | hk
    · exact h.removed k c hk
    · cases hk
  · obtain ⟨f1, f2, f3⟩ := h.first m x ps ss h1 h2
    exact ⟨f1, f2, fun i v hv => by simp only [St.put, hist_append]; rw [List.head?_append, f3 i v hv]; rfl⟩
  · simp only [St.put, hist_append, h.fresh m i hm]; rfl

theorem getElem?_snoc {α : Type} {l : List α} {x y : α} {i : Nat} (h : (l ++ [x])[i]? = some y) :
    l[i]? = some y ∨ (i = l.length ∧ y = x) := by
  by_cases hl : i < l.length
  · rw [List.getElem?_append_left hl] at h; exact .inl h
  · have := getElem?_lt h
    simp at this
    have : i = l.length := by omega
    subst this
    simp at h; exact .inr ⟨rfl, h.symm⟩

theorem instEnv_snoc {M : List Made} {m : Made} {x : Env} (h : InstEnv (M ++ [m]) x) :
    InstEnv M x ∨ (m.isInst = true ∧ x.inst = M.length ∧ x = m.env) := by
  obtain ⟨y, h1, h2, h3⟩ := h
  rcases getElem?_snoc h1 with h4 | ⟨h4, rfl⟩
  · exact .inl ⟨y, h4, h2, h3⟩
  · exact .inr ⟨h2, h4, h3.symm⟩

theorem deps_append {M : List Made} {f : Key → Dyn} (h : ∀ k, ∀ d ∈ (f k).deps, ∃ m, M[k.n]? = some m ∧ d.1 ∈ m.env.vars)
    (N : List Made) : ∀ k, ∀ d ∈ (f k).deps, ∃ m, (M ++ N)[k.n]? = some m ∧ d.1 ∈ m.env.vars := by
  intro k d hd
  obtain ⟨m, h1, h2⟩ := h k d hd
  exact ⟨m, by rw [List.getElem?_append_left (getElem?_lt h1)]; exact h1, h2⟩

/-- An element is created. -/
theorem sinv_el {s : St} (h : SInv s) {e : Env} (he : InstEnv s.made e) (p : Path) (ds : List Dir) :
    SInv { s with made := s.made ++ [⟨p, e, .el ds⟩] } := by
  refine ⟨⟨fun x hx => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_⟩, h.log, fun k => keyOk_made (h.dyn k),
    fun k c hk d hd => ?_, fun n m hm => ?_, fun n m ps ss h1 h2 => ?_, fun n i hn => h.fresh n i (by simp at hn; omega), deps_append h.deps _⟩
  · rcases instEnv_snoc hx with hx | ⟨hx, _⟩
    · exact h.vars.val x hx
    · cases hx
  · rcases instEnv_snoc hx with hx | ⟨hx, _⟩
    · rcases instEnv_snoc hy with hy | ⟨hy, _⟩
      · exact h.vars.inj x y hx hy
      · cases hy
    · cases hx
  · rcases instEnv_snoc hx with hx | ⟨hx, _⟩
    · rcases instEnv_snoc hy with hy | ⟨hy, _⟩
      · exact h.vars.fn x y hx hy
      · cases hy
    · cases hx
  · rw [want_append (h.clean_lt hk)] at hd; exact h.removed k c hk d hd
  · rcases getElem?_snoc hm with hm | ⟨_, rfl⟩
    · exact instEnv_append (h.owner n m hm)
    · exact instEnv_append he
  · rcases getElem?_snoc h1 with h1 | ⟨_, rfl⟩
    · exact h.first n m ps ss h1 h2
    · cases h2

/-- The script of a new instance has run, and the instance is recorded. -/
theorem sinv_inst {s : St} (h : SInv s) (p : Path) (ps : List Nat) (ss : List Stmt) {x : Env × List (Nat × Decl) × St}
    (g : ScriptOk ps 0 ss ⟨s.made.length, []⟩ [] s x) :
    SInv { x.2.2 with made := x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩] } := by
  obtain ⟨es, l1, l2, l3⟩ := g.calm.log
  have hm := g.calm.made
  have env : ∀ y, InstEnv (x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩]) y → InstEnv s.made y ∨ y = x.1 := by
    intro y hy
    rcases instEnv_snoc hy with hy | ⟨_, _, hy⟩
    · rw [hm] at hy; exact .inl hy
    · exact .inr hy
  have own : InstEnv (x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩]) x.1 :=
    ⟨⟨p, x.1, .inst ps ss⟩, by rw [g.inst, hm]; simp, rfl, rfl⟩
  refine ⟨⟨fun y hy => g.scr.vars.val y (env y hy), fun y z hy hz => g.scr.vars.inj y z (env y hy) (env z hz),
    fun y z hy hz => g.scr.vars.fn y z (env y hy) (env z hz)⟩, g.scr.log, fun k => ?_, fun k c hk d hd => ?_,
    fun n m h1 => ?_, fun n m ps' ss' h1 h2 => ?_, fun n i hn => ?_, by
      rw [hm]; show ∀ k, ∀ d ∈ (x.2.2.dyn k).deps, _
      rw [g.calm.dyn]; exact deps_append h.deps _⟩
  · rw [hm, show ({ x.2.2 with made := s.made ++ [⟨p, x.1, .inst ps ss⟩] } : St).dyn = s.dyn from g.calm.dyn]
    refine keyOk_made ?_
    show KeyOk _ x.2.2.log _ _
    rw [l1]
    refine keyOk_ext (h.dyn k) (runs_zero fun c hc => ?_) (cleans_zero fun c hc => ?_)
    · have := (l2 _ hc).1; simp [Ev.isRun] at this
    · have := (l2 _ hc).2; simp [Ev.isClean] at this
  · replace hk : Ev.clean k c ∈ x.2.2.log := hk
    rw [l1, List.mem_append] at hk
    rcases hk with hk | hk
    · rw [hm, want_append (h.clean_lt hk)] at hd; exact h.removed k c hk d hd
    · have := (l2 _ hk).2; simp [Ev.isClean] at this
  · rcases getElem?_snoc h1 with h1 | ⟨_, rfl⟩
    · rw [hm] at h1 ⊢; exact instEnv_append (h.owner n m h1)
    · exact own
  · rcases getElem?_snoc h1 with h1 | ⟨h4, rfl⟩
    · rw [hm] at h1
      obtain ⟨f1, f2, f3⟩ := h.first n m ps' ss' h1 h2
      refine ⟨f1, f2, fun i v hv => ?_⟩
      show (hist x.2.2.log n i).head? = _
      rw [l1, hist_append, List.head?_append, f3 i v hv]; rfl
    · injection h2 with h2 h3
      subst h2 h3
      rw [hm] at h4
      refine ⟨by rw [h4]; exact g.inst, by simpa using g.len, fun i v hv => ?_⟩
      have := g.init i v hv
      simp only [List.length_nil, Nat.zero_add] at this
      rw [h4]; exact this
  · simp only [List.length_append, List.length_cons, List.length_nil, hm] at hn
    show hist x.2.2.log n i = []
    rw [l1, hist_append, h.fresh n i (by omega), l3 n i (by simp; omega)]; rfl

theorem dirEffs_mem (n : Nat) (e : Env) : ∀ (ds : List Dir) (r : Nat) (u : User), Eff.user u ∈ dirEffs n e r ds ↔
    u.key.n = n ∧ u.env = e ∧ ∃ j, u.key.r = r + j ∧ (ds[j]?).map Dir.decl = some u.decl
  | [], r, u => by simp [dirEffs]
  | d :: ds, r, u => by
    simp only [dirEffs, List.mem_cons, dirEffs_mem n e ds (r + 1) u, Eff.user.injEq]
    constructor
    · rintro (rfl | ⟨h1, h2, j, h3, h4⟩)
      · exact ⟨rfl, rfl, 0, rfl, rfl⟩
      · exact ⟨h1, h2, j + 1, by omega, by simpa using h4⟩
    · rintro ⟨h1, h2, j, h3, h4⟩
      cases j with
      | zero =>
        left
        obtain ⟨⟨n', r'⟩, d', e'⟩ := u
        simp_all
      | succ j => exact .inr ⟨h1, h2, j, by omega, by simpa using h4⟩

theorem dirEffs_users (n : Nat) (e : Env) : ∀ (ds : List Dir) (r : Nat), ∀ x ∈ dirEffs n e r ds, ∃ u, x = .user u
  | [], _, x, hx => by simp [dirEffs] at hx
  | d :: ds, r, x, hx => by
    simp only [dirEffs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨_, rfl⟩
    · exact dirEffs_users n e ds (r + 1) x hx

theorem deferred_mem (n : Nat) (e : Env) (ds : List (Nat × Decl)) (u : User) :
    Eff.user u ∈ deferred n e ds ↔ u.key.n = n ∧ u.env = e ∧ (u.key.r, u.decl) ∈ ds := by
  simp only [deferred, List.mem_map, Eff.user.injEq]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨rfl, rfl, hd⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨⟨n', r'⟩, d', e'⟩ := u
    exact ⟨_, h3, by simp_all⟩

theorem isUser_iff {M : List Made} {m : Made} {u : User} (h : M[u.key.n]? = some m) :
    IsUser M u ↔ u.env = m.env ∧ m.wants u.key.r = some u.decl := by
  unfold IsUser want
  rw [h]
  constructor
  · rintro ⟨h1, m', h2, h3⟩; cases h2; exact ⟨h3.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, m, rfl, h1.symm⟩

/-- Two fragments one after the other. -/
theorem born_append {a : Nat} {s1 s2 : St} {f g : Frag} {l l' : List (Path × What)} (h : Born a s1 f l)
    (hg : Born s1.made.length s2 g l') (hs : Grown s1 s2) (ha : a ≤ s1.made.length) :
    Born a s2 ⟨f.ns ++ g.ns, f.effs ++ g.effs⟩ (l ++ l') := by
  have hle := hs.le
  obtain ⟨ms, hm⟩ := hs.made
  obtain ⟨es, he, _⟩ := hs.log
  have mem : ∀ n, n ∈ (f.ns ++ g.ns) ++ (nodesEL true (f.effs ++ g.effs)).map (·.1) ↔
      n ∈ f.ns ++ (nodesEL true f.effs).map (·.1) ∨ n ∈ g.ns ++ (nodesEL true g.effs).map (·.1) := by
    intro n; simp only [nodesEL_app, List.map_append, List.mem_append]
    constructor <;> rintro ((h | h) | (h | h)) <;> simp [h]
  refine ⟨fun v => by simp only [nodesEL_app, List.map_append, h.vis v, hg.vis v], ?_, fun n => ?_, fun u => ?_, ?_, ?_, fun n h1 h2 => ?_, ?_⟩
  · have hp : ((f.ns ++ g.ns) ++ (nodesEL true (f.effs ++ g.effs)).map (·.1)).Perm
        ((f.ns ++ (nodesEL true f.effs).map (·.1)) ++ (g.ns ++ (nodesEL true g.effs).map (·.1))) := by
      rw [nodesEL_app, List.map_append, List.append_assoc, List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    rw [hp.nodup_iff, List.nodup_append]
    refine ⟨h.nd, hg.nd, fun x hx y hy => ?_⟩
    have := ((h.ids x).mp hx).2
    have := ((hg.ids y).mp hy).1
    omega
  · rw [mem, h.ids, hg.ids]; omega
  · simp only [List.mem_append, h.user, hg.user]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨.inl h1, by rw [hm]; exact (isUser_append (isUser_lt h2)).mpr h2⟩
      · exact ⟨.inr h1, h2⟩
    · rintro ⟨h1 | h1, h2⟩
      · refine .inl ⟨h1, ?_⟩
        rw [hm] at h2
        exact (isUser_append ((h.ids _).mp (List.mem_append_left _ h1)).2).mp h2
      · exact .inr ⟨h1, h2⟩
  · rw [wfEL_app]; exact ⟨by rw [hm]; exact wfEL_append _ h.wf, hg.wf⟩
  · rw [settledEL_app]; exact ⟨h.settled, hg.settled⟩
  · by_cases hn : n < s1.made.length
    · rw [he]; exact List.mem_append_left _ (h.ready n h1 hn)
    · exact hg.ready n (by omega) h2
  · rw [← h.what, ← hg.what, hm, ← List.map_append]
    congr 1
    rw [List.drop_append_of_le_length ha]; simp

mutual
/-- **InstantiateComponent and InstantiateFragment** (sec-instantiatecomponent, sec-instantiatefragment): the
    invariant holds afterwards, no callback has been called, and the fragment has every node and every user
    effect of the instances and elements of the template (`Born`). -/
theorem instE_spec (e : Env) (p : Path) : ∀ (t : Tmpl) (s : St), SInv s →
    ((∃ ps ss b, t = .comp ps ss b) ∨ InstEnv s.made e) →
    SInv (instE e p t s).2 ∧ Grown s (instE e p t s).2 ∧
      ∃ l, ShowsE p t l ∧ Born s.made.length (instE e p t s).2 (instE e p t s).1 l
  | .comp ps ss b, s, h, _ => by
    have g := runScript_spec ps ss 0 ⟨s.made.length, []⟩ [] s
      ⟨rfl, ⟨fun x hx i a hi => ?_, fun x y hx hy i j a hi hj => ?_, fun x y hx hy hxy => ?_⟩, h.log, fun i _ => h.fresh _ i (Nat.le_refl _)⟩
    · simp only [instE]
      have h1 := sinv_inst h p ps ss g
      generalize hx : runScript ps 0 ss ⟨s.made.length, []⟩ [] s = x at g h1
      obtain ⟨es, l1, l2, l3⟩ := g.calm.log
      have hm := g.calm.made
      generalize hs2 : ({ x.2.2 with made := x.2.2.made ++ [⟨p, x.1, .inst ps ss⟩] } : St) = s2 at h1
      have hm2 : s2.made = s.made ++ [⟨p, x.1, .inst ps ss⟩] := by rw [← hs2, ← hm]
      have own : InstEnv s2.made x.1 := ⟨⟨p, x.1, .inst ps ss⟩, by rw [g.inst, hm2]; simp, rfl, rfl⟩
      have g1 : Grown s s2 := by
        refine ⟨⟨_, hm2⟩, ?_, ?_, es, ?_, l2⟩
        · rw [← hs2]; exact g.calm.doc
        · rw [← hs2]; exact g.calm.dyn
        · rw [← hs2]; exact l1
      obtain ⟨i1, i2, l, i3, i4⟩ := instL_spec x.1 p b 0 s2 h1 own
      have len2 : s2.made.length = s.made.length + 1 := by rw [hm2]; simp
      generalize instL x.1 p 0 b s2 = y at i1 i2 i4
      have hle := i2.le
      have hu := users_only (M := y.2.made) true (deferred s.made.length x.1 x.2.1) (by
        intro z hz; simp only [deferred, List.mem_map] at hz; obtain ⟨d, _, rfl⟩ := hz; exact ⟨_, rfl⟩)
      have hu' := fun v => (users_only (M := y.2.made) v (deferred s.made.length x.1 x.2.1) (by
        intro z hz; simp only [deferred, List.mem_map] at hz; obtain ⟨d, _, rfl⟩ := hz; exact ⟨_, rfl⟩)).1
      obtain ⟨ms, hms⟩ := i2.made
      have hself : y.2.made[s.made.length]? = some ⟨p, x.1, .inst ps ss⟩ := by
        rw [hms, hm2, List.getElem?_append_left (by simp)]; simp
      refine ⟨sinv_ready i1 _, (g1.trans i2).trans ⟨⟨[], by simp [St.put]⟩, rfl, rfl, [.ready s.made.length], rfl, ?_⟩,
        _, .comp p ps ss b l i3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨rfl, rfl⟩
      · intro v; simp only [nodesEL_app, hu', List.append_nil]; exact i4.vis v
      · simp only [nodesEL_app, hu.1, List.append_nil, List.cons_append, List.nodup_cons]
        refine ⟨fun hc => ?_, i4.nd⟩
        have := ((i4.ids _).mp hc).1; omega
      · intro n
        simp only [nodesEL_app, hu.1, List.append_nil, List.cons_append, List.mem_cons]
        rw [i4.ids n]; simp only [St.put]; omega
      · intro u
        simp only [List.mem_append, i4.user, deferred_mem, g.effs, List.mem_cons, St.put]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨.inr h1, h2⟩
          · refine ⟨.inl h1, (isUser_iff (by rw [h1]; exact hself)).mpr ⟨h2, ?_⟩⟩
            simp only [List.not_mem_nil, false_or, Nat.zero_add] at h3
            obtain ⟨j, rfl, h3⟩ := h3
            exact h3
        · rintro ⟨h1 | h1, h2⟩
          · obtain ⟨h3, h4⟩ := (isUser_iff (by rw [h1]; exact hself)).mp h2
            exact .inr ⟨h1, h3, .inr ⟨_, (Nat.zero_add _).symm, h4⟩⟩
          · exact .inl ⟨h1, h2⟩
      · rw [wfEL_app]; exact ⟨i4.wf, hu.2.1⟩
      · rw [settledEL_app]; exact ⟨i4.settled, hu.2.2⟩
      · intro n h1 h2
        simp only [St.put, List.mem_append, List.mem_singleton]
        by_cases hn : n = s.made.length
        · subst hn; exact .inr rfl
        · exact .inl (i4.ready n (by omega) h2)
      · rw [← i4.what]
        show List.map _ (List.drop _ y.2.made) = _
        rw [hms, hm2]; simp
    · rcases hx with hx | rfl
      · exact h.vars.val x hx i a hi
      · simp at hi
    · rcases hx with hx | rfl
      · rcases hy with hy | rfl
        · exact h.vars.inj x y hx hy i j a hi hj
        · simp at hj
      · simp at hi
    · rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact h.vars.fn x y hx hy hxy
      · have := instEnv_ne hx; simp at hxy; omega
      · have := instEnv_ne hy; simp at hxy; omega
      · rfl
  | .el f ds, s, h, he => by
    have he : InstEnv s.made e := by
      rcases he with ⟨_, _, _, h⟩ | h
      · cases h
      · exact h
    have hu := fun v => users_only (M := s.made ++ [⟨p, e, .el ds⟩]) v (dirEffs s.made.length e 0 ds) (dirEffs_users _ e ds 0)
    refine ⟨sinv_ready (sinv_el h he p ds) _, ⟨⟨_, rfl⟩, rfl, rfl, _, rfl, ?_⟩, _, .el p f ds, ?_, ?_, ?_, ?_, (hu true).2.1, (hu true).2.2, ?_, ?_⟩
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨rfl, rfl⟩
    · intro v; simp only [instE, (hu _).1]; rfl
    · simp only [instE, (hu _).1]; simp
    · intro n; simp only [instE, (hu _).1, St.put]; simp; omega
    · intro u
      simp only [instE, dirEffs_mem, St.put, List.mem_singleton, Nat.zero_add]
      constructor
      · rintro ⟨h1, h2, j, h3, h4⟩
        exact ⟨h1, (isUser_iff (m := ⟨p, e, .el ds⟩) (by rw [h1]; simp)).mpr ⟨h2, by rw [h3]; exact h4⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4⟩ := (isUser_iff (m := ⟨p, e, .el ds⟩) (by rw [h1]; simp)).mp h2
        exact ⟨h1, h3, _, rfl, h4⟩
    · intro n h1 h2
      simp only [instE, St.put, List.length_append, List.length_singleton] at h2
      have : n = s.made.length := by omega
      subst this; simp [instE, St.put]
    · simp [instE, St.put]
  | .iff i a b, s, h, he => by
    have he : InstEnv s.made e := by
      rcases he with ⟨_, _, _, h⟩ | h
      · cases h
      · exact h
    have wrap : ∀ (k : Nat) (fd : Bool) (y : Frag × St) (l : List (Path × What)), Grown s y.2 →
        Born s.made.length y.2 y.1 l →
        Born s.made.length y.2 ⟨[], [.block ⟨i, e, p, a, b⟩ k [.mk k true false fd y.1.ns y.1.effs]]⟩ l := by
      intro k fd y l i2 i4
      have hn : ∀ v, nodesEL v [Eff.block ⟨i, e, p, a, b⟩ k [.mk k true false fd y.1.ns y.1.effs]] =
          y.1.ns.map (·, v) ++ nodesEL v y.1.effs := by
        intro v; simp [nodesEL, nodesE, nodesSL, nodesS]
      have hn1 : (nodesEL true [Eff.block ⟨i, e, p, a, b⟩ k [.mk k true false fd y.1.ns y.1.effs]]).map (·.1) =
          y.1.ns ++ (nodesEL true y.1.effs).map (·.1) := by
        rw [hn, List.map_append, List.map_map]; simp [Function.comp_def]
      obtain ⟨ms, hms⟩ := i2.made
      refine ⟨fun v => ?_, ?_, fun n => ?_, fun u => ?_, ?_, ?_, i4.ready, i4.what⟩
      · rw [hn, hn, i4.vis v]; simp [Function.comp_def]
      · simp only [List.nil_append, hn1]; exact i4.nd
      · simp only [List.nil_append, hn1]; exact i4.ids n
      · simp
      · simp only [wfEL, wfE, wfSL, wfS, and_true]
        exact ⟨by rw [hms]; exact instEnv_append he, fun n hn => ((i4.ids n).mp (List.mem_append_left _ hn)).2, i4.user, i4.wf⟩
      · simp only [settledEL, settledE, settledSL, settledS, and_true]
        exact .inr ⟨fun k' hk => Option.some.inj hk, trivial, i4.settled⟩
    simp only [instE]
    split
    · obtain ⟨i1, i2, l, i3, i4⟩ := instL_spec e (p ++ [0]) a 0 s h he
      exact ⟨i1, i2, l, .thens p i a b l i3, wrap _ _ _ l i2 i4⟩
    · obtain ⟨i1, i2, l, i3, i4⟩ := instL_spec e (p ++ [1]) b 0 s h he
      exact ⟨i1, i2, l, .elses p i a b l i3, wrap _ _ _ l i2 i4⟩

/-- `instE_spec` for the nodes of a fragment. -/
theorem instL_spec (e : Env) (p : Path) : ∀ (ts : List Tmpl) (j : Nat) (s : St), SInv s → InstEnv s.made e →
    SInv (instL e p j ts s).2 ∧ Grown s (instL e p j ts s).2 ∧
      ∃ l, ShowsL p j ts l ∧ Born s.made.length (instL e p j ts s).2 (instL e p j ts s).1 l
  | [], j, s, h, _ => by
    refine ⟨h, Grown.refl s, [], .nil p j, ?_⟩
    refine ⟨fun v => rfl, by simp [instL, nodesEL], fun n => ?_, fun u => by simp [instL], trivial, trivial, fun n h1 h2 => ?_, ?_⟩
    · simp [instL, nodesEL]
    · simp only [instL] at h2; omega
    · simp [instL]
  | t :: ts, j, s, h, he => by
    obtain ⟨a1, a2, l, a3, a4⟩ := instE_spec e (p ++ [j]) t s h (.inr he)
    have he' : InstEnv (instE e (p ++ [j]) t s).2.made e := by
      obtain ⟨ms, hm⟩ := a2.made; rw [hm]; exact instEnv_append he
    obtain ⟨b1, b2, l', b3, b4⟩ := instL_spec e p ts (j + 1) _ a1 he'
    exact ⟨b1, a2.trans b2, _, .cons p j t ts l l' a3 b3, born_append a4 b4 b2 a2.le⟩
end

end SvelteRender.Pkg15Components08
