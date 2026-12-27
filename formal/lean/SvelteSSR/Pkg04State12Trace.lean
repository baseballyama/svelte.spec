/-
  Annex D.7 (SvelteSSR), package 04-state-12: in every run, a variable holds the value written to it last, and a property the value
  assigned to it last, and only the template evaluates template expressions.
-/
import SvelteSSR.Pkg04State12

namespace SvelteSSR.Pkg04State12

/-- The memory is what the trace says. -/
structure Good (s : S) : Prop where
  cells : ∀ c, s.cells[c]? = lastCell s.tr c
  props : ∀ a k, (s.objs[a]?).bind (fun o => o.props.lookup k) = lastProp s.tr a k

/-- What the evaluation of code does to the memory and the trace: events are added, none of them an evaluation of the template, and
  the memory stays what the trace says. -/
def Rel (s s' : S) : Prop := (Good s → Good s') ∧ ∃ n, s'.tr = n ++ s.tr ∧ ∀ i, Ev.site i ∉ n

theorem Rel.refl (s : S) : Rel s s := ⟨id, [], rfl, by simp⟩
theorem Rel.trans {a b c : S} (h : Rel a b) (h' : Rel b c) : Rel a c := by
  obtain ⟨g, n, e, k⟩ := h
  obtain ⟨g', n', e', k'⟩ := h'
  exact ⟨g' ∘ g, n' ++ n, by rw [e', e, List.append_assoc], fun i hi => (List.mem_append.mp hi).elim (k' i) (k i)⟩

/-- One event. -/
theorem Rel.one {s s' : S} (e : Ev) (h : s'.tr = e :: s.tr) (hs : ∀ i, e ≠ .site i) (g : Good s → Good s') : Rel s s' :=
  ⟨g, [e], h, fun i hi => hs i (List.mem_singleton.mp hi).symm⟩

theorem declare_fst (s : S) (v : Val) : (s.declare v).1 = s.cells.length := rfl

theorem rel_declare (s : S) (v : Val) : Rel s (s.declare v).2 := by
  refine .one (.cell s.cells.length v) rfl (by simp) (fun g => ⟨fun c => ?_, fun a k => ?_⟩)
  · show (s.cells ++ [v])[c]? = if s.cells.length = c then some v else lastCell s.tr c
    rw [← g.cells c, List.getElem?_append]
    split
    · rename_i h; rw [ite_eq_right (Nat.ne_of_gt h)]
    · rename_i h
      by_cases hc : s.cells.length = c
      · subst hc; simp
      · rw [ite_eq_right hc, List.getElem?_eq_none (l := s.cells) (Nat.le_of_not_lt h)]
        exact List.getElem?_eq_none (by simp; omega)
  · exact g.props a k

theorem rel_assign {s s' : S} {c : Nat} {v : Val} (h : s.assign c v = some s') : Rel s s' ∧ s'.tr = .cell c v :: s.tr := by
  unfold S.assign at h
  split at h
  · rename_i hc
    cases h
    refine ⟨.one (.cell c v) rfl (by simp) (fun g => ⟨fun d => ?_, fun a k => g.props a k⟩), rfl⟩
    show (s.cells.set c v)[d]? = if c = d then some v else lastCell s.tr d
    rw [List.getElem?_set, ← g.cells d]
    by_cases hd : c = d
    · subst hd; simp [hc]
    · simp [hd]
  · cases h

theorem props_append {s : S} (g : Good s) (o : Obj) (a : Nat) (k : String) :
    ((s.objs ++ [o])[a]?).bind (fun o => o.props.lookup k) = if s.objs.length = a then o.props.lookup k else lastProp s.tr a k := by
  rw [← g.props a k, List.getElem?_append]
  split
  · rename_i h; rw [ite_eq_right (Nat.ne_of_gt h)]
  · rename_i h
    by_cases hc : s.objs.length = a
    · subst hc; simp
    · rw [ite_eq_right hc, List.getElem?_eq_none (l := s.objs) (Nat.le_of_not_lt h), List.getElem?_eq_none (by simp; omega)]

theorem rel_make (s : S) (k : Kind) : Rel s (s.make k).2 :=
  .one (.made s.objs.length []) rfl (by simp) (fun g => ⟨fun c => g.cells c, fun a k' => props_append g ⟨k, []⟩ a k'⟩)

theorem lookup_upsert (k k' : String) (v : Val) : ∀ ps : Props, (upsert ps k v).lookup k' = if k = k' then some v else ps.lookup k'
  | [] => by
    by_cases h : k = k'
    · subst h; simp [upsert]
    · have h2 : (k' == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [upsert, List.lookup_cons, h2, h]
  | (q, w) :: ps => by
    unfold upsert
    by_cases h1 : k = q
    · subst h1
      by_cases h : k = k'
      · subst h; simp
      · have h2 : (k' == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
        simp [List.lookup_cons, h2, h]
    · have h2 : (k == q) = false := beq_eq_false_iff_ne.mpr h1
      simp only [h2, Bool.false_eq_true, ite_false, List.lookup_cons]
      by_cases h3 : k' = q
      · subst h3; simp [h1]
      · have h4 : (k' == q) = false := beq_eq_false_iff_ne.mpr h3
        simp only [h4]; exact lookup_upsert k k' v ps

theorem rel_put {s s' : S} {o : Val} {k : String} {v : Val} (h : s.put o k v = some s') :
    Rel s s' ∧ ∃ a, o = .ref a ∧ s'.tr = .prop a k v :: s.tr := by
  unfold S.put at h
  cases o with
  | ref a =>
    simp only at h
    cases ho : s.objs[a]? with
    | none => rw [ho] at h; cases h
    | some ob =>
      rw [ho] at h; simp only at h
      split at h
      · cases h
      · cases h
        refine ⟨.one (.prop a k v) rfl (by simp) (fun g => ⟨fun c => g.cells c, fun b k' => ?_⟩), a, rfl, rfl⟩
        show ((s.objs.set a { ob with props := upsert ob.props k v })[b]?).bind _ = if a = b ∧ k = k' then some v else lastProp s.tr b k'
        have hl : a < s.objs.length := (List.getElem?_eq_some_iff.mp ho).1
        rw [← g.props b k', List.getElem?_set]
        by_cases hb : a = b
        · subst hb
          simp only [ite_true, hl, Option.bind_some, lookup_upsert, true_and, ho]
        · simp [hb]
  | _ => cases h

/-! ## Snapshots only add objects -/

/-- Clone does not change the objects that exist. -/
def Ext (h h' : Heap) : Prop := h.length ≤ h'.length ∧ ∀ i, i < h.length → h'[i]? = h[i]?

theorem Ext.refl (h : Heap) : Ext h h := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Ext.trans {a b c : Heap} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨Nat.le_trans h.1 h'.1, fun i hi => (h'.2 i (Nat.lt_of_lt_of_le hi h.1)).trans (h.2 i hi)⟩
theorem Ext.snoc (h : Heap) (o : Obj) : Ext h (h ++ [o]) := ⟨by simp, fun i hi => by rw [List.getElem?_append_left hi]⟩
theorem Ext.set {h h' : Heap} (e : Ext h h') (o : Obj) : Ext h (h'.set h.length o) :=
  ⟨by simpa using e.1, fun i hi => by rw [List.getElem?_set_ne (Nat.ne_of_gt hi)]; exact e.2 i hi⟩

theorem cloneProps_ext {f : Val → Heap → List (Nat × Nat) → Bool → CR Val}
    (hf : ∀ v h cl bad v' h' cl' bad', f v h cl bad = .ok v' h' cl' bad' → Ext h h') : ∀ (ps : Props) {h cl bad ps' h' cl' bad'},
    cloneProps f ps h cl bad = .ok ps' h' cl' bad' → Ext h h'
  | [], _, _, _, _, _, _, _, e => by cases e; exact .refl _
  | (k, v) :: ps, h, cl, bad, _, _, _, _, e => by
    unfold cloneProps at e
    split at e
    · rename_i h1
      split at e
      · rename_i h2; cases e
        exact (hf _ _ _ _ _ _ _ _ h1).trans (cloneProps_ext hf ps h2)
      · cases e
      · cases e
    · cases e
    · cases e

theorem clone_ext (h0 : Heap) : ∀ (n : Nat) (st : Bool) (v : Val) (h : Heap) (cl : List (Nat × Nat)) (bad : Bool) (v' : Val) (h' : Heap)
    (cl' : List (Nat × Nat)) (bad' : Bool), clone h0 n st v h cl bad = .ok v' h' cl' bad' → Ext h h'
  | 0, _, _, _, _, _, _, _, _, _, e => by cases e
  | n + 1, st, v, h, cl, bad, v', h', cl', bad', e => by
    unfold clone at e
    cases v with
    | ref a =>
      simp only at e
      split at e
      · cases e; exact .refl _
      · split at e
        · cases e
        · split at e
          · split at e
            · rename_i h1; cases e; exact clone_ext h0 n _ _ _ _ _ _ _ _ _ h1
            · cases e; exact .refl _
            · cases e
          · split at e
            · rename_i h1; cases e
              exact Ext.set ((Ext.snoc h _).trans (cloneProps_ext (clone_ext h0 n st) _ h1)) _
            · cases e
            · cases e
    | fn i env => simp only at e; split at e <;> cases e; exact .refl _
    | _ => cases e; exact .refl _

theorem madeAll_good : ∀ (os : Heap) (s : S), Good s → Good { s with objs := s.objs ++ os, tr := madeAll s.objs.length os s.tr }
  | [], s, g => by simpa [madeAll] using g
  | o :: os, s, g => by
    have g1 : Good { s with objs := s.objs ++ [o], tr := .made s.objs.length o.props :: s.tr } :=
      ⟨fun c => g.cells c, fun a k => props_append g o a k⟩
    have := madeAll_good os _ g1
    simpa [madeAll] using this

theorem madeAll_tr : ∀ (os : Heap) (a : Nat) (tr : List Ev), ∃ n, madeAll a os tr = n ++ tr ∧ ∀ i, Ev.site i ∉ n
  | [], _, _ => ⟨[], rfl, by simp⟩
  | o :: os, a, tr => by
    obtain ⟨n, h1, h2⟩ := madeAll_tr os (a + 1) (.made a o.props :: tr)
    exact ⟨n ++ [.made a o.props], by simp [madeAll, h1], fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact h2 i hi
      · simp at hi⟩

theorem ext_drop {h h' : Heap} (e : Ext h h') : h ++ h'.drop h.length = h' := by
  refine List.ext_getElem? (fun i => ?_)
  rw [List.getElem?_append]
  split
  · rename_i hi; exact (e.2 i hi).symm
  · rename_i hi; rw [List.getElem?_drop]; congr 1; omega

theorem rel_snapshot {dev ign : Bool} {v v' : Val} {s s' : S} (e : snapshot dev ign v s = some (v', s')) : Rel s s' := by
  unfold snapshot at e
  split at e
  · rename_i w h' cl bad h1
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    have hx := ext_drop (clone_ext _ _ _ _ _ _ _ _ _ _ _ h1)
    obtain ⟨n, hn, hs⟩ := madeAll_tr (h'.drop s.objs.length) s.objs.length s.tr
    have hg : Good s → Good { s with objs := h', tr := madeAll s.objs.length (h'.drop s.objs.length) s.tr } := by
      intro g
      have := madeAll_good (h'.drop s.objs.length) s g
      rw [hx] at this; exact this
    split
    · refine ⟨fun g => ⟨(hg g).cells, (hg g).props⟩, .warn :: n, by simp [hn], fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with hi | hi
      · cases hi
      · exact hs i hi
    · exact ⟨hg, n, hn, hs⟩
  · cases e

/-! ## Evaluation -/

/-- The evaluator of the code of functions keeps the relation. -/
def Keeps (ev : Eval) : Prop := ∀ env e s v s', ev env e s = some (v, s') → Rel s s'

theorem callFn_rel {ev : Eval} (h : Keeps ev) {f : Fn} {env : Env} {a v : Val} {s s' : S} (e : callFn ev f env a s = some (v, s')) : Rel s s' :=
  (rel_declare s a).trans (h _ _ _ _ _ e)

theorem initFields_rel {ev : Eval} (h : Keeps ev) (env : Env) (o : Val) : ∀ (fs : List (String × Exp)) {s s' : S},
    initFields ev env o fs s = some s' → Rel s s'
  | [], _, _, e => by cases e; exact .refl _
  | (k, x) :: fs, s, s', e => by
    simp only [initFields, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨v, s1, h1, s2, h2, h3⟩ := e
    exact (h _ _ _ _ _ h1).trans ((rel_put h2).1.trans (initFields_rel h env o fs h3))

theorem evalE_rel (P : Prog) {ev : Eval} (h : Keeps ev) : ∀ (e : Exp) (env : Env) (s : S) (v : Val) (s' : S),
    evalE P ev env e s = some (v, s') → Rel s s'
  | .lit _, _, _, _, _, e => by cases e; exact .refl _
  | .func _, _, _, _, _, e => by cases e; exact .refl _
  | .obj arr, _, s, _, _, e => by cases e; exact rel_make s _
  | .var x, _, _, _, _, e => by
    simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, _, _, _, _, rfl⟩ := e; exact .refl _
  | .state _ x, env, s, v, s', e | .eager x, env, s, v, s', e => evalE_rel P h x env s v s' e
  | .snap g x, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, h2⟩ := e
    exact (evalE_rel P h x _ _ _ _ h1).trans (rel_snapshot h2)
  | .log x, env, s, v, s', e => by
    simp only [evalE, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨w, s1, h1, _, rfl⟩ := e
    exact (evalE_rel P h x _ _ _ _ h1).trans (.one (.log w) rfl (by simp) (fun g => ⟨g.cells, g.props⟩))
  | .get x k, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, _, rfl⟩ := e
    exact evalE_rel P h x _ _ _ _ h1
  | .asg x y, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, _, h2, _, rfl⟩ := e
    exact (evalE_rel P h y _ _ _ _ h1).trans (rel_assign h2).1
  | .bin _ a b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, _, _, rfl⟩ := e
    exact (evalE_rel P h a _ _ _ _ h1).trans (evalE_rel P h b _ _ _ _ h2)
  | .seq a b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, h2⟩ := e
    exact (evalE_rel P h a _ _ _ _ h1).trans (evalE_rel P h b _ _ _ _ h2)
  | .cond c a b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, h2⟩ := e
    split at h2
    · exact (evalE_rel P h c _ _ _ _ h1).trans (evalE_rel P h a _ _ _ _ h2)
    · exact (evalE_rel P h c _ _ _ _ h1).trans (evalE_rel P h b _ _ _ _ h2)
  | .letIn x a b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, h2⟩ := e
    exact (evalE_rel P h a _ _ _ _ h1).trans ((rel_declare _ _).trans (evalE_rel P h b _ _ _ _ h2))
  | .fld a k b, env, s, v, s', e | .set a k b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, h3, _, rfl⟩ := e
    exact (evalE_rel P h a _ _ _ _ h1).trans ((evalE_rel P h b _ _ _ _ h2).trans (rel_put h3).1)
  | .push a b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, _, _, h2, h3⟩ := e
    split at h3
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h3
      obtain ⟨_, h3, _, rfl⟩ := h3
      exact (evalE_rel P h a _ _ _ _ h1).trans ((evalE_rel P h b _ _ _ _ h2).trans (rel_put h3).1)
    · cases h3
  | .call a b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, _, _, h2, h3⟩ := e
    split at h3
    · simp only [Option.bind_eq_some_iff] at h3
      obtain ⟨_, _, h3⟩ := h3
      exact (evalE_rel P h a _ _ _ _ h1).trans ((evalE_rel P h b _ _ _ _ h2).trans (callFn_rel h h3))
    · cases h3
  | .method a m b, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, _, _, h2, h3⟩ := e
    split at h3
    · split at h3
      · simp only [Option.bind_eq_some_iff] at h3
        obtain ⟨_, _, h3⟩ := h3
        exact (evalE_rel P h a _ _ _ _ h1).trans ((evalE_rel P h b _ _ _ _ h2).trans ((rel_declare _ _).trans (callFn_rel h h3)))
      · cases h3
    · cases h3
  | .new c a, env, s, v, s', e => by
    simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, _, h2, _, _, h3, _, rfl⟩ := e
    exact (evalE_rel P h a _ _ _ _ h1).trans ((rel_make _ _).trans ((rel_declare _ _).trans ((initFields_rel h _ _ _ h2).trans (callFn_rel h h3))))

theorem eval_rel (P : Prog) : ∀ n, Keeps (eval P n)
  | 0 => fun env e s v s' h => evalE_rel P (ev := fun _ _ _ => none) (fun _ _ _ _ _ h => by cases h) e env s v s' h
  | n + 1 => fun env e s v s' h => evalE_rel P (eval_rel P n) e env s v s' h

theorem script_rel (P : Prog) (n : Nat) : ∀ (ss : List Stm) (env : Env) (s : S) (env' : Env) (s' : S), script P n ss env s = some (env', s') → Rel s s'
  | [], _, _, _, _, e => by cases e; exact .refl _
  | .decl x a :: ss, env, s, env', s', e => by
    simp only [script, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, h2⟩ := e
    exact (eval_rel P n _ _ _ _ _ h1).trans ((rel_declare _ _).trans (script_rel P n ss _ _ _ _ h2))
  | .exp a :: ss, env, s, env', s', e => by
    simp only [script, Option.bind_eq_some_iff, Prod.exists] at e
    obtain ⟨_, _, h1, h2⟩ := e
    exact (eval_rel P n _ _ _ _ _ h1).trans (script_rel P n ss _ _ _ _ h2)

theorem good_init : Good S.init := ⟨fun c => by simp [S.init, lastCell], fun a k => by simp [S.init, lastProp]⟩

end SvelteSSR.Pkg04State12
