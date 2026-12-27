/-
  Annex D.6 (SvelteRender), package 10-template-tags-12: the creation and the update of instances.

  * `declareL_spec`: the evaluation of the declarators of a fragment: the runs of their initializers, their cells and
    their values;
  * `OkN`: an instance of a node, whose texts, tests and numbers of items are results of evaluations of their
    expressions; `OkN true`: up to date;
  * `upN_spec`: the creation of an instance, and the update of an old one, give an instance that is up to date;
  * `upN_idle`: the update of an instance that is up to date changes nothing.
-/
import SvelteRender.Pkg10TemplateTags12Store

namespace SvelteRender.Pkg10TemplateTags12

open SvelteRender.Tiny (TE)
open SvelteRender.Pkg09ControlFlow06 (Val Q Answers Pat askQ evalE bindP out asks nullish truthy toText typeError
  referenceError strictEq)

set_option autoImplicit false

/-! ## Results of runs in later stores -/

theorem out_congr {α : Type} {A B : Answers} : ∀ {p : P α}, (∀ q ∈ asks A p, B q = A q) → out B p = out A p ∧ asks B p = asks A p
  | .ret _, _ => ⟨rfl, rfl⟩
  | .throw _, _ => ⟨rfl, rfl⟩
  | .note _ k, h => by
    have := out_congr (p := k) h
    exact ⟨this.1, this.2⟩
  | .ask q k, h => by
    have e := h q (by simp [asks])
    simp only [out, asks, e]
    cases ha : A q with
    | error _ => exact ⟨rfl, rfl⟩
    | ok v =>
      have := out_congr (p := k v) (fun q' h' => h q' (by simp only [asks, ha]; exact List.mem_cons_of_mem _ h'))
      exact ⟨this.1, congrArg (q :: ·) this.2⟩

theorem Ran.ex {α : Type} {n : Nat} {env : Scope} {p : P α} {r : α × List Dep} {s t : Store} (h : Ex s t)
    (k : Ran n env p r s) : Ran n env p r t := by
  have := out_congr (A := ans s env) (B := ans t env) (p := p) (fun q hq => by
    rw [k.asks] at hq
    obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hq
    rw [(k.live d h1).ans, ((k.live d h1).ex h).ans])
  exact ⟨fun d hd => (k.live d hd).ex h, this.1.trans k.out, this.2.trans k.asks⟩

/-! ## Operations that create -/

/-- An operation that reads and creates, with the property `T` of its value. -/
def Grows {α : Type} (s : Store) (r : Res α) (T : α → Store → Prop) : Prop :=
  Ex s r.2 ∧ ∀ a, r.1 = .ok a → T a r.2

theorem Grows.ok {α : Type} {s : Store} {a : α} {T : α → Store → Prop} (h : T a s) : Grows s (.ok a, s) T :=
  ⟨.refl s, fun _ e => by cases e; exact h⟩

theorem Grows.andThen {α β : Type} {s : Store} {r : Res α} {f : α → Store → Res β} {T : α → Store → Prop}
    {T' : β → Store → Prop} (h : Grows s r T) (k : ∀ a s1, Ex s s1 → T a s1 → Grows s1 (f a s1) T') :
    Grows s (r.andThen f) T' := by
  obtain ⟨r, s1⟩ := r
  cases r with
  | error e => exact ⟨h.1, fun _ e => by cases e⟩
  | ok a =>
    have := k a s1 h.1 (h.2 a rfl)
    exact ⟨h.1.trans this.1, this.2⟩

theorem Spec.grows {α : Type} {b : List Nat} {s : Store} {r : Res α} {T : α → Store → Prop} (h : Spec b s r T) :
    Grows s r T := ⟨h.1.ex, h.2⟩

theorem run_spec {α : Type} (C : Cfg) (env : Scope) (p : P α) (s : Store) :
    Spec [] s (C.run env p s) (Ran C.depth env p) := runP_spec (get_spec C.depth []) env p s

/-! ## Declarators -/

/-- The cell of a declarator after its evaluation (sec-evaluatedeclarationtag): a plain variable, a state variable, or
    the derived of its initializer, which is evaluated in `env`. -/
def Holds (d : Dcl) (env : Scope) (a : Cell) : Prop := match d.kind with
  | .plain => ∃ sl, a = .var false sl
  | .state => ∃ sl, a = .var true sl
  | _ => a.IsComp d env

theorem Holds.init {d : Dcl} {env : Scope} {a : Cell} (h : Holds d env a) : a ≠ .uninit := by
  unfold Holds at h
  split at h
  · obtain ⟨_, rfl⟩ := h; simp
  · obtain ⟨_, rfl⟩ := h; simp
  · obtain ⟨_, _, rfl⟩ := h; simp

theorem Holds.le {d : Dcl} {env : Scope} {a a' : Cell} (h : Holds d env a) (l : a.Le a') : Holds d env a' := by
  unfold Holds at h ⊢
  split at h
  · obtain ⟨sl, rfl⟩ := h
    obtain ⟨g, sl', rfl⟩ := l.var ⟨_, _, rfl⟩
    exact ⟨sl', by rw [show g = false from l.sig]⟩
  · obtain ⟨sl, rfl⟩ := h
    obtain ⟨g, sl', rfl⟩ := l.var ⟨_, _, rfl⟩
    exact ⟨sl', by rw [show g = true from l.sig]⟩
  · exact l.comp _ _ h

/-- The declarators `ds` have the cells from `c` on. -/
def Made (s : Store) (ds : List Dcl) (c : Nat) (env : Scope) : Prop :=
  ∀ i d, ds[i]? = some d → ∃ a, s.cells[c + i]? = some a ∧ Holds d env a

theorem Made.evo {s t : Store} {ds : List Dcl} {c : Nat} {env : Scope} (h : Evo s t) (m : Made s ds c env) :
    Made t ds c env := fun i d hd => by
  obtain ⟨a, h1, h2⟩ := m i d hd
  obtain ⟨b, k1, k2⟩ := h _ _ h1
  exact ⟨b, k1, h2.le (k2 h2.init)⟩

theorem Made.cons {s : Store} {d : Dcl} {ds : List Dcl} {c : Nat} {env : Scope} {a : Cell}
    (h : s.cells[c]? = some a) (k : Holds d env a) (m : Made s ds (c + 1) env) : Made s (d :: ds) c env := by
  intro i d' hd
  cases i with
  | zero => cases hd; exact ⟨a, h, k⟩
  | succ i =>
    obtain ⟨a, h1, h2⟩ := m i d' hd
    exact ⟨a, by rw [← h1]; congr 1; omega, h2⟩

/-- The initializers that run when the declarators `ds` are evaluated, whose first cell is `c`, in order. -/
def ran (C : Cfg) : Nat → List Dcl → List Entry
  | _, [] => []
  | c, d :: ds => (if C.eager d then [(c, d.label)] else []) ++ ran C (c + 1) ds

theorem ran_ge (C : Cfg) : ∀ (ds : List Dcl) (c : Nat) (e : Entry), e ∈ ran C c ds → c ≤ e.1 ∧ e.1 < c + ds.length
  | [], _, _, h => by cases h
  | d :: ds, c, e, h => by
    rcases List.mem_append.1 h with h | h
    · split at h
      · cases List.mem_singleton.1 h; exact ⟨Nat.le_refl _, by simp only [List.length_cons]; omega⟩
      · cases h
    · have := ran_ge C ds (c + 1) e h
      simp only [List.length_cons]; omega

/-- The values of a declarator whose initializer has run: the store gives the values of the names of the scope for which
    the evaluation gives the values of the cell. -/
def Evaluated (C : Cfg) (s : Store) (env : Scope) (d : Dcl) (c : Nat) : Prop :=
  ∃ a ds, s.cells[c]? = some a ∧ Ran C.depth env d.prog (a.slots.vals, ds) s ∧ Clean s (C.depth + 1) c

theorem Evaluated.ex {C : Cfg} {s t : Store} {env : Scope} {d : Dcl} {c : Nat} (h : Ex s t)
    (k : Evaluated C s env d c) : Evaluated C t env d c := by
  obtain ⟨a, ds, h1, h2, h3⟩ := k
  exact ⟨a, ds, (h.clean _ _ h3).trans h1, h2.ex h, h.keep h3⟩

/-- What the evaluation of the declarators `ds` gives. -/
structure Declared (C : Cfg) (env : Scope) (c : Nat) (ds : List Dcl) (s t : Store) : Prop where
  made : Made t ds c env
  log : ∃ l, t.log = s.log ++ l ∧ (ran C c ds).Sublist l ∧ ∀ e ∈ ran C c ds, runs e.1 l = 1
  vals : ∀ i d, ds[i]? = some d → C.eager d = true → Evaluated C t env d (c + i)

theorem fill_holds {d : Dcl} {env : Scope} {V : Vals} {ds : List Dep} : Holds d env (fill d env V ds) := by
  unfold Holds fill
  cases d.kind
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem fill_vals {d : Dcl} {env : Scope} {V : Vals} {ds : List Dep} : (fill d env V ds).slots.vals = V := by
  unfold fill; cases d.kind <;> rfl

theorem not_clean_uninit {s : Store} {c : Nat} (h : s.cells[c]? = some .uninit) (n : Nat) : ¬ Clean s n c := by
  intro k
  obtain ⟨a, h1, h2⟩ := k.init
  rw [h] at h1; cases h1; exact h2 rfl

theorem lt_of_get {s : Store} {c : Nat} {a : Cell} (h : s.cells[c]? = some a) : c < s.cells.length := by
  rcases Nat.lt_or_ge c s.cells.length with k | k
  · exact k
  · rw [List.getElem?_eq_none k] at h; cases h

/-- The evaluation of one declarator: it changes its own cell, and its initializer runs once if it runs. -/
theorem declare1_spec (C : Cfg) (env : Scope) (c : Nat) (d : Dcl) (s : Store) (h : s.cells[c]? = some .uninit) :
    Ex s (declare1 C c d env s).2 ∧ (declare1 C c d env s).2.cells.length = s.cells.length ∧
    (∀ c', c' ≠ c → s.cells[c']? = some .uninit → (declare1 C c d env s).2.cells[c']? = some .uninit) ∧
    ((declare1 C c d env s).1 = .ok () →
      (∃ a, (declare1 C c d env s).2.cells[c]? = some a ∧ Holds d env a) ∧
      (∃ l, (declare1 C c d env s).2.log = s.log ++ l ++ (if C.eager d then [(c, d.label)] else []) ∧
        (∀ e ∈ l, s.cells[e.1]? ≠ some .uninit)) ∧
      (C.eager d = true → Evaluated C (declare1 C c d env s).2 env d c)) := by
  unfold declare1
  split
  · next he =>
    have k := run_spec C env d.prog s
    generalize C.run env d.prog s = r at k
    obtain ⟨r, s1⟩ := r
    cases r with
    | error e => exact ⟨k.1.ex, k.1.len, fun c' _ h => k.1.uninit c' h, fun h => by cases h⟩
    | ok r =>
      have q : Ran C.depth env d.prog r s1 := k.2 r rfl
      have u := k.1.uninit c h
      have hl := lt_of_get u
      have nc := not_clean_uninit u
      have e2 : Ex s1 (s1.put c (fill d env r.1 r.2) [(c, d.label)]) := by
        refine put_ex u nc fill_holds.init (fun h => absurd rfl h) (by simp) (fun _ _ _ => ⟨rfl, rfl⟩) ?_
        intro d' env' sl' ds' h
        unfold fill at h
        split at h
        · cases h
        · cases h
        · cases h; exact q.recorded
      have e3 : (s1.put c (fill d env r.1 r.2) [(c, d.label)]).cells[c]? = some (fill d env r.1 r.2) := by
        rw [put_get hl, ite_eq_left rfl]
      refine ⟨k.1.ex.trans e2, by simp only [Res.andThen, Store.put, List.length_set]; exact k.1.len, ?_, ?_⟩
      · intro c' hc hu
        simp only [Res.andThen]
        rw [put_get hl, ite_eq_right (fun e => hc e.symm)]
        exact k.1.uninit c' hu
      · intro _
        simp only [Res.andThen]
        refine ⟨⟨_, e3, fill_holds⟩, ?_, fun _ => ⟨_, r.2, e3, ?_, ?_⟩⟩
        · obtain ⟨l, e4, _⟩ := k.1.ex.log
          exact ⟨l, by simp only [Store.put]; rw [show s1.log = s.log ++ l from e4], k.1.log l e4⟩
        · rw [fill_vals]; exact q.ex e2
        · unfold Clean
          rw [e3]
          have f := q.fresh.ex e2
          generalize s1.put c (fill d env r.1 r.2) [(c, d.label)] = s2 at f
          unfold fill
          cases d.kind
          · trivial
          · trivial
          · exact f
          · exact f
  · next he =>
    have hl := lt_of_get h
    have e3 : (s.put c (.comp d env .empty none) []).cells[c]? = some (.comp d env .empty none) := by
      rw [put_get hl, ite_eq_left rfl]
    refine ⟨put_ex h (not_clean_uninit h) (by simp) (fun h => absurd rfl h) (by simp) (by simp)
      (fun _ _ _ _ h => by cases h), by simp [Store.put], ?_, fun _ => ⟨⟨_, e3, ?_⟩, ⟨[], by simp [Store.put], by simp⟩,
        fun k => absurd k he⟩⟩
    · intro c' hc hu
      rw [put_get hl, ite_eq_right (fun e => hc e.symm)]
      exact hu
    · unfold Holds
      unfold Cfg.eager at he
      split
      · next e => rw [e] at he; exact absurd rfl he
      · next e => rw [e] at he; exact absurd rfl he
      · exact ⟨_, _, rfl⟩

/-- The evaluation of the declarators of a fragment (sec-evaluateconsttags step 3). -/
theorem declareL_spec (C : Cfg) (env : Scope) : ∀ (ds : List Dcl) (c : Nat) (s : Store),
    (∀ i, i < ds.length → s.cells[c + i]? = some .uninit) →
    Grows s (declareL C env c ds s) (fun _ t => Declared C env c ds s t) ∧
      (declareL C env c ds s).2.cells.length = s.cells.length
  | [], c, s, _ => ⟨.ok ⟨by intro i d h; simp at h, ⟨[], by simp, .slnil, by simp [ran]⟩, by intro i d h; simp at h⟩, rfl⟩
  | d :: ds, c, s, h => by
    have h0 := h 0 (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := declare1_spec C env c d s h0
    unfold declareL
    generalize declare1 C c d env s = r at h1 h2 h3 h4
    obtain ⟨r, s1⟩ := r
    cases r with
    | error e => exact ⟨⟨h1, fun _ h => by cases h⟩, h2⟩
    | ok u =>
      obtain ⟨⟨a, a1, a2⟩, ⟨l, l1, l2⟩, h6⟩ := h4 rfl
      have hu : ∀ i, i < ds.length → s1.cells[c + 1 + i]? = some .uninit := fun i hi => by
        have := h (i + 1) (by simp only [List.length_cons]; omega)
        exact h3 _ (by omega) (by rw [← this]; congr 1; omega)
      obtain ⟨⟨k1, k2⟩, k3⟩ := declareL_spec C env ds (c + 1) s1 hu
      refine ⟨⟨h1.trans k1, fun u hk => ?_⟩, k3.trans h2⟩
      obtain ⟨m1, ⟨l', m2, m3, m4⟩, m5⟩ := k2 u hk
      obtain ⟨b, b1, b2⟩ := k1.evo _ _ a1
      refine ⟨m1.cons b1 (a2.le (b2 a2.init)), ⟨l ++ (if C.eager d then [(c, d.label)] else []) ++ l', ?_, ?_, ?_⟩, ?_⟩
      · simp only [Res.andThen] at m2 ⊢
        rw [m2, l1]; simp only [List.append_assoc]
      · simp only [ran, List.append_assoc]
        exact (List.Sublist.append (List.Sublist.refl _) m3).trans (List.sublist_append_right _ _)
      · intro e he
        rcases List.mem_append.1 he with he | he
        · split at he
          · next hd =>
            cases List.mem_singleton.1 he
            rw [runs_append, runs_append, runs_zero (l := l) (fun e' he' q => l2 e' he' (by rw [q]; exact h0)),
              runs_zero (l := l') (fun e' he' q => ?_)]
            · simp [hd, runs]
            · obtain ⟨l'', n1, n2⟩ := k1.log
              rw [m2] at n1
              cases List.append_cancel_left n1
              obtain ⟨_, _, _, _, z⟩ := h6 hd
              exact n2 e' he' _ (by rw [q]; exact z)
          · cases he
        · have g := ran_ge C ds (c + 1) e he
          have hx : s.cells[e.1]? = some .uninit := by
            have := h (e.1 - c) (by simp only [List.length_cons]; omega)
            rw [← this]; congr 1; omega
          rw [runs_append, runs_append, m4 e he, runs_zero (l := l) (fun e' he' q => l2 e' he' (by rw [q]; exact hx)),
            runs_zero (fun e' he' q => ?_)]
          split at he'
          · cases List.mem_singleton.1 he'; simp only at q; omega
          · cases he'
      · intro i d' hd hi
        cases i with
        | zero => cases hd; exact (h6 hi).ex k1
        | succ i =>
          have := m5 i d' hd hi
          rw [show c + (i + 1) = c + 1 + i by omega]
          exact this

theorem append_evo {s : Store} (l : List Cell) : Evo s ⟨s.cells ++ l, s.log⟩ := fun c a h => by
  have := lt_of_get h
  exact ⟨a, by rw [List.getElem?_append_left this]; exact h, fun h => .refl h⟩

/-- New cells that are no variables and have not run change nothing. -/
theorem append_ex {s : Store} {l : List Cell}
    (hl : ∀ a ∈ l, a = .uninit ∨ ∃ d env, a = .comp d env .empty none) : Ex s ⟨s.cells ++ l, s.log⟩ where
  evo := append_evo l
  clean n c h := by
    obtain ⟨a, h1, _⟩ := h.init
    exact List.getElem?_append_left (lt_of_get h1)
  log := ⟨[], by simp, by simp⟩
  good g := by
    have key : ∀ c a, (s.cells ++ l)[c]? = some a → s.cells[c]? = some a ∨ a ∈ l := fun c a h => by
      rw [List.getElem?_append] at h
      split at h
      · exact .inl h
      · exact .inr (List.mem_of_getElem? h)
    refine ⟨fun c d env sl ds h => ?_, fun e he => ?_, fun c g' sl h => ?_⟩
    · rcases key _ _ h with h | h
      · exact (g.memo c d env sl ds h).evo (append_evo l)
      · rcases hl _ h with h | ⟨_, _, h⟩ <;> cases h
    · obtain ⟨a, h1, h2⟩ := g.log e he
      obtain ⟨b, k1, k2⟩ := append_evo l _ _ h1
      exact ⟨b, k1, (k2 h2).init⟩
    · rcases key _ _ h with h | h
      · exact g.once c g' sl h
      · rcases hl _ h with h | ⟨_, _, h⟩ <;> cases h

theorem reserve_get (s : Store) (n i : Nat) (h : i < n) :
    (s.reserve n).cells[s.cells.length + i]? = some .uninit := by
  simp [Store.reserve, h]

theorem reserve_ex (s : Store) (n : Nat) : Ex s (s.reserve n) :=
  append_ex fun _ h => .inl (List.eq_of_mem_replicate h)

/-- EvaluateConstTags for a new instance (sec-evaluateconsttags). -/
theorem declare_spec (C : Cfg) (tags : List Tg) (env : Scope) (s : Store) :
    Grows s (declare C tags env s) (fun env' t => env' = scopeOf s.cells.length (C.dcls tags) ++ env ∧
      Declared C env' s.cells.length (C.dcls tags) s t) := by
  have k := (declareL_spec C (scopeOf s.cells.length (C.dcls tags) ++ env) (C.dcls tags) s.cells.length
    (s.reserve (C.dcls tags).length) (fun i hi => reserve_get s _ i hi)).1
  have := Grows.andThen (f := fun _ s1 => (.ok (scopeOf s.cells.length (C.dcls tags) ++ env), s1))
    (T' := fun env' t => env' = scopeOf s.cells.length (C.dcls tags) ++ env ∧
      Declared C env' s.cells.length (C.dcls tags) s t) k
    (fun _ s1 _ h => .ok ⟨rfl, h.made, h.log, h.vals⟩)
  exact ⟨(reserve_ex s _).trans this.1, this.2⟩

/-! ## Instances -/

/-- The result `a` of an effect of a node, with its reads: it is the value of `p` for what the reads gave, and with
    `fr`, no signal has changed since. -/
def Eff (C : Cfg) (fr : Bool) (s : Store) (env : Scope) {α : Type} (p : P α) (ds : List Dep) (a : α) : Prop :=
  Rec s env p ds a ∧ (fr = true → Fresh s C.depth ds)

/-- `f` is an instance of a fragment with the tags `tags` in the scope `env`; `K` holds for its nodes. -/
def IsFrag (C : Cfg) (s : Store) (tags : List Tg) (env : Scope) (K : Scope → List In → Prop) (f : In) : Prop :=
  ∃ c env' ks, f = .frag env' ks ∧ env' = scopeOf c (C.dcls tags) ++ env ∧ Made s (C.dcls tags) c env' ∧ K env' ks

mutual
/-- `x` is an instance of the node in the scope `env`. Every text, every test of an if block and every number of items is
    a result of the evaluation of its expression (`Eff`); with `fr`, all of them are up to date. -/
def OkN (C : Cfg) (fr : Bool) (s : Store) : Nd → Scope → In → Prop
  | .text e, env, x => ∃ ds t, x = .text ds t ∧ Eff C fr s env (textP e) ds t
  | .el _ kids, env, x => ∃ f, x = .el f ∧ IsFrag C s (tagsOf kids) env (OkL C fr s kids) f
  | .btn _ _, env, x => x = .btn env
  | .tag _, _, x => x = .none
  | .ifb t a b, env, x => ∃ ds v f, x = .ifb ds v f ∧ Eff C fr s env (testP t) ds v ∧
      (v = true → IsFrag C s (tagsOf a) env (OkL C fr s a) f) ∧
      (v = false → IsFrag C s (tagsOf b) env (OkL C fr s b) f)
  | .each coll pat idx body, env, x => ∃ ds fs, x = .each ds fs ∧ Eff C fr s env (countP coll) ds fs.length ∧
      ∀ i f, fs[i]? = some f → ∃ c env' g, f = .item env' g ∧ env' = scopeOf c (itemDcls coll pat idx i) ++ env ∧
        Made s (itemDcls coll pat idx i) c env ∧ IsFrag C s (tagsOf body) env' (OkL C fr s body) g
/-- `OkN` for the nodes of a fragment. -/
def OkL (C : Cfg) (fr : Bool) (s : Store) : List Nd → Scope → List In → Prop
  | [], _, xs => xs = []
  | nd :: ns, env, xs => ∃ x xs', xs = x :: xs' ∧ OkN C fr s nd env x ∧ OkL C fr s ns env xs'
end

/-- `x` is an instance of the fragment `ns` in the scope `env`. -/
def OkF (C : Cfg) (fr : Bool) (s : Store) (ns : List Nd) (env : Scope) (x : In) : Prop :=
  IsFrag C s (tagsOf ns) env (OkL C fr s ns) x

/-- What the evaluations of an instance need of a change of the store. -/
def Carry (C : Cfg) (fr : Bool) (s : Store) (fr' : Bool) (t : Store) : Prop :=
  Evo s t ∧ ∀ α env (p : P α) ds a, Eff C fr s env p ds a → Eff C fr' t env p ds a

theorem Ex.carry {C : Cfg} {fr : Bool} {s t : Store} (h : Ex s t) : Carry C fr s fr t :=
  ⟨h.evo, fun _ _ _ _ _ e => ⟨e.1.evo h.evo, fun hf => (e.2 hf).ex h⟩⟩

theorem Evo.carry {C : Cfg} {fr : Bool} {s t : Store} (h : Evo s t) : Carry C fr s false t :=
  ⟨h, fun _ _ _ _ _ e => ⟨e.1.evo h, fun hf => by cases hf⟩⟩

theorem IsFrag.imp {C : Cfg} {s t : Store} {tags : List Tg} {env : Scope} {K K' : Scope → List In → Prop} {f : In}
    (h : Evo s t) (hk : ∀ env ks, K env ks → K' env ks) (k : IsFrag C s tags env K f) : IsFrag C t tags env K' f := by
  obtain ⟨c, env', ks, h1, h2, h3, h4⟩ := k
  exact ⟨c, env', ks, h1, h2, h3.evo h, hk _ _ h4⟩

mutual
theorem okN_carry {C : Cfg} {fr fr' : Bool} {s t : Store} (h : Carry C fr s fr' t) :
    ∀ (nd : Nd) (env : Scope) (x : In), OkN C fr s nd env x → OkN C fr' t nd env x
  | .text e, env, x, k => by
    unfold OkN at k ⊢
    obtain ⟨ds, t, k1, k2⟩ := k
    exact ⟨ds, t, k1, h.2 _ _ _ _ _ k2⟩
  | .el _ kids, env, x, k => by
    unfold OkN at k ⊢
    obtain ⟨f, k1, k2⟩ := k
    exact ⟨f, k1, k2.imp h.1 fun env ks => okL_carry h kids env ks⟩
  | .btn _ _, env, x, k => by unfold OkN at k ⊢; exact k
  | .tag _, env, x, k => by unfold OkN at k ⊢; exact k
  | .ifb e a b, env, x, k => by
    unfold OkN at k ⊢
    obtain ⟨ds, v, f, k1, k2, k3, k4⟩ := k
    exact ⟨ds, v, f, k1, h.2 _ _ _ _ _ k2, fun hv => (k3 hv).imp h.1 fun env ks => okL_carry h a env ks,
      fun hv => (k4 hv).imp h.1 fun env ks => okL_carry h b env ks⟩
  | .each coll pat idx body, env, x, k => by
    unfold OkN at k ⊢
    obtain ⟨ds, fs, k1, k2, k3⟩ := k
    refine ⟨ds, fs, k1, h.2 _ _ _ _ _ k2, fun i f hf => ?_⟩
    obtain ⟨c, env', g, q1, q2, q3, q4⟩ := k3 i f hf
    exact ⟨c, env', g, q1, q2, q3.evo h.1, q4.imp h.1 fun env ks => okL_carry h body env ks⟩
theorem okL_carry {C : Cfg} {fr fr' : Bool} {s t : Store} (h : Carry C fr s fr' t) :
    ∀ (ns : List Nd) (env : Scope) (xs : List In), OkL C fr s ns env xs → OkL C fr' t ns env xs
  | [], _, _, k => by unfold OkL at k ⊢; exact k
  | nd :: ns, env, xs, k => by
    unfold OkL at k ⊢
    obtain ⟨x, xs', k1, k2, k3⟩ := k
    exact ⟨x, xs', k1, okN_carry h nd env x k2, okL_carry h ns env xs' k3⟩
end

/-! ## The creation and the update of instances -/

theorem effect_spec {α : Type} (C : Cfg) (env : Scope) (p : P α) (old : Option (List Dep × α)) (s : Store)
    (h : ∀ o, old = some o → Eff C false s env p o.1 o.2) :
    Grows s (effect C env p old s) (fun r t => Eff C true t env p r.1 r.2) := by
  have go : ∀ s, Grows s ((C.run env p s).andThen fun r s => (.ok (r.2, r.1), s))
      (fun r t => Eff C true t env p r.1 r.2) := fun s =>
    (run_spec C env p s).grows.andThen fun r s1 _ h => .ok ⟨h.recorded, fun _ => h.fresh⟩
  unfold effect
  split
  · exact go s
  · next o =>
    refine (check_spec (get_spec C.depth []) o.1 s).grows.andThen fun ok s1 e k => ?_
    split
    · next hk => exact .ok ⟨(h o rfl).1.evo e.evo, fun _ => k.1 hk⟩
    · exact go s1

theorem frag_spec (C : Cfg) (tags : List Tg) (env : Scope) (k : Scope → List In → Store → Res (List In))
    (K : Bool → Store → Scope → List In → Prop) (old : Option In) (s : Store)
    (hk : ∀ env olds s, (olds = [] ∨ K false s env olds) → Grows s (k env olds s) (fun xs t => K true t env xs))
    (h : ∀ o, old = some o → IsFrag C s tags env (K false s) o) :
    Grows s (frag C tags env k old s) (fun x t => IsFrag C t tags env (K true t) x) := by
  have new : Grows s ((declare C tags env s).andThen fun env' s => (k env' [] s).andThen fun ks s =>
      (.ok (.frag env' ks), s)) (fun x t => IsFrag C t tags env (K true t) x) := by
    refine (declare_spec C tags env s).andThen fun env' s1 e1 h1 => ?_
    refine (hk env' [] s1 (.inl rfl)).andThen fun ks s2 e2 h2 => ?_
    exact .ok ⟨_, env', ks, rfl, h1.1, h1.2.made.evo e2.evo, h2⟩
  unfold frag
  split
  · next env' ks =>
    obtain ⟨c, env'', ks', h1, h2, h3, h4⟩ := h _ rfl
    cases h1
    exact (hk env' ks s (.inr h4)).andThen fun xs s1 e1 h5 => .ok ⟨c, env', xs, rfl, h2, h3.evo e1.evo, h5⟩
  · exact new

theorem derive_made (s : Store) (env : Scope) (ds : List Dcl) (hd : ∀ d ∈ ds, d.kind = .derived ∨ d.kind = .const) :
    Ex s (s.derive env ds) ∧ Made (s.derive env ds) ds s.cells.length env := by
  refine ⟨append_ex fun a h => ?_, fun i d h => ?_⟩
  · obtain ⟨d, _, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨d, env, rfl⟩
  · refine ⟨.comp d env .empty none, by simp only [Store.derive]; rw [List.getElem?_append_right (by omega)]; simp [h], ?_⟩
    unfold Holds
    rcases hd d (List.mem_of_getElem? h) with e | e <;> rw [e] <;> exact ⟨_, _, rfl⟩

/-- An item of an each block. -/
def IsItem (s : Store) (ds : List Dcl) (env : Scope) (K : Scope → In → Prop) (f : In) : Prop :=
  ∃ c env' g, f = .item env' g ∧ env' = scopeOf c ds ++ env ∧ Made s ds c env ∧ K env' g

theorem item_spec (ds : List Dcl) (hd : ∀ d ∈ ds, d.kind = .derived ∨ d.kind = .const) (env : Scope)
    (k : Scope → Option In → Store → Res In) (K : Bool → Store → Scope → In → Prop) (old : Option In) (s : Store)
    (hk : ∀ env old s, (∀ o, old = some o → K false s env o) → Grows s (k env old s) (fun x t => K true t env x))
    (h : ∀ o, old = some o → IsItem s ds env (K false s) o) :
    Grows s (item ds env k old s) (fun x t => IsItem t ds env (K true t) x) := by
  unfold item
  split
  · next env' f =>
    obtain ⟨c, env'', g, h1, h2, h3, h4⟩ := h _ rfl
    cases h1
    exact (hk env' (some f) s (fun _ e => by cases e; exact h4)).andThen fun x s1 e1 h5 =>
      .ok ⟨c, env', x, rfl, h2, h3.evo e1.evo, h5⟩
  · have m := derive_made s env ds hd
    have := (hk (scopeOf s.cells.length ds ++ env) none (s.derive env ds)
      (fun _ e => by cases e)).andThen (f := fun f s1 => (.ok (.item (scopeOf s.cells.length ds ++ env) f), s1))
      (T' := fun x t => IsItem t ds env (K true t) x) fun x s1 e1 h5 =>
        .ok ⟨s.cells.length, _, x, rfl, rfl, m.2.evo e1.evo, h5⟩
    exact ⟨m.1.trans this.1, this.2⟩

theorem loop_spec {f : Nat → Option In → Store → Res In} {K : Bool → Store → Nat → In → Prop}
    (mono : ∀ s t b i x, Ex s t → K b s i x → K b t i x)
    (hf : ∀ i old s, (∀ o, old = some o → K false s i o) → Grows s (f i old s) (fun x t => K true t i x)) :
    ∀ (n i : Nat) (olds : List In) (s : Store), (∀ j o, olds[j]? = some o → K false s (i + j) o) →
      Grows s (loop f i n olds s) (fun xs t => xs.length = n ∧ ∀ j x, xs[j]? = some x → K true t (i + j) x)
  | 0, _, _, _, _ => .ok ⟨rfl, fun j x h => by simp at h⟩
  | n + 1, i, olds, s, h => by
    unfold loop
    refine (hf i olds.head? s fun o e => ?_).andThen fun x s1 e1 h1 => ?_
    · cases olds with
      | nil => cases e
      | cons a as => cases e; exact h 0 o rfl
    refine (loop_spec mono hf n (i + 1) olds.tail s1 fun j o e => ?_).andThen fun xs s2 e2 h2 => .ok ⟨?_, ?_⟩
    · cases olds with
      | nil => simp at e
      | cons a as =>
        have := mono _ _ _ _ _ e1 (h (j + 1) o e)
        rw [show i + 1 + j = i + (j + 1) by omega]; exact this
    · simp [h2.1]
    · intro j y hj
      cases j with
      | zero => cases hj; exact mono _ _ _ _ _ e2 h1
      | succ j =>
        have := h2.2 j y hj
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this

theorem itemDcls_kind {coll : TE} {pat : Pat} {idx : Option String} {i : Nat} :
    ∀ d ∈ itemDcls coll pat idx i, d.kind = .derived ∨ d.kind = .const := by
  intro d hd
  unfold itemDcls at hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact .inr rfl
  · split at hd
    · cases List.mem_singleton.1 hd; exact .inl rfl
    · cases hd

mutual
/-- **An update makes an instance up to date** (sec-flushing), and so does the creation (sec-instantiatefragment). -/
theorem upN_spec (C : Cfg) : ∀ (nd : Nd) (env : Scope) (old : Option In) (s : Store),
    (∀ o, old = some o → OkN C false s nd env o) →
    Grows s (upN C nd env old s) (fun x t => OkN C true t nd env x)
  | .text e, env, old, s, h => by
    unfold upN
    refine (effect_spec C env (textP e) (oldText old) s fun o ho => ?_).andThen fun r s1 _ k => .ok ?_
    · cases old with
      | none => cases ho
      | some x =>
        have := h x rfl
        unfold OkN at this
        obtain ⟨ds, t, rfl, k2⟩ := this
        cases ho; exact k2
    · unfold OkN; exact ⟨r.1, r.2, rfl, k⟩
  | .el tag kids, env, old, s, h => by
    unfold upN
    refine (frag_spec C (tagsOf kids) env (upL C kids) (fun fr s => OkL C fr s kids) (oldEl old) s
      (upL_spec C kids) fun o ho => ?_).andThen fun f s1 _ k => .ok ?_
    · cases old with
      | none => cases ho
      | some x =>
        have := h x rfl
        unfold OkN at this
        obtain ⟨f, rfl, k2⟩ := this
        cases ho; exact k2
    · unfold OkN; exact ⟨f, rfl, k⟩
  | .btn _ _, env, old, s, h => by unfold upN; exact .ok (by unfold OkN; rfl)
  | .tag _, env, old, s, h => by unfold upN; exact .ok (by unfold OkN; rfl)
  | .ifb e a b, env, old, s, h => by
    unfold upN
    refine (effect_spec C env (testP e) (oldTest old) s fun o ho => ?_).andThen fun r s1 e1 k => ?_
    · cases old with
      | none => cases ho
      | some x =>
        have := h x rfl
        unfold OkN at this
        obtain ⟨ds, t, f, rfl, k2, _⟩ := this
        cases ho; exact k2
    have hold : ∀ v o, oldIf v old = some o →
        (v = true → IsFrag C s1 (tagsOf a) env (OkL C false s1 a) o) ∧
        (v = false → IsFrag C s1 (tagsOf b) env (OkL C false s1 b) o) := by
      intro v o ho
      cases old with
      | none => cases ho
      | some x =>
        have := okN_carry (e1.carry (C := C)) _ _ _ (h x rfl)
        unfold OkN at this
        obtain ⟨ds, t, f, rfl, _, k3, k4⟩ := this
        simp only [oldIf] at ho
        split at ho
        · next e => cases ho; subst e; exact ⟨k3, k4⟩
        · cases ho
    obtain ⟨ds, v⟩ := r
    cases v with
    | true =>
      refine (frag_spec C (tagsOf a) env (upL C a) (fun fr s => OkL C fr s a) (oldIf true old) s1
        (upL_spec C a) fun o ho => (hold true o ho).1 rfl).andThen fun f s2 e2 q => .ok ?_
      unfold OkN
      exact ⟨ds, true, f, rfl, (e2.carry (C := C)).2 _ _ _ _ _ k, fun _ => q, fun h => (Bool.false_ne_true h.symm).elim⟩
    | false =>
      refine (frag_spec C (tagsOf b) env (upL C b) (fun fr s => OkL C fr s b) (oldIf false old) s1
        (upL_spec C b) fun o ho => (hold false o ho).2 rfl).andThen fun f s2 e2 q => .ok ?_
      unfold OkN
      exact ⟨ds, false, f, rfl, (e2.carry (C := C)).2 _ _ _ _ _ k, fun h => (Bool.false_ne_true h).elim, fun _ => q⟩
  | .each coll pat idx body, env, old, s, h => by
    unfold upN
    refine (effect_spec C env (countP coll) (oldCount old) s fun o ho => ?_).andThen fun r s1 e1 k => ?_
    · cases old with
      | none => cases ho
      | some x =>
        have := h x rfl
        unfold OkN at this
        obtain ⟨ds, fs, rfl, k2, _⟩ := this
        cases ho; exact k2
    refine (loop_spec (K := fun fr s i f => IsItem s (itemDcls coll pat idx i) env
        (fun env' g => IsFrag C s (tagsOf body) env' (OkL C fr s body) g) f) ?_ ?_ r.2 0 (oldItems old) s1 ?_).andThen
      fun fs s2 e2 q => .ok ?_
    · rintro s t fr i x e ⟨c, env', g, q1, q2, q3, q4⟩
      exact ⟨c, env', g, q1, q2, q3.evo e.evo, q4.imp e.evo fun env ks => okL_carry (e.carry (C := C)) body env ks⟩
    · intro i old s ho
      exact item_spec _ itemDcls_kind env _
        (fun fr s env' g => IsFrag C s (tagsOf body) env' (OkL C fr s body) g) old s
        (fun env' old s ho => frag_spec C (tagsOf body) env' (upL C body) (fun fr s => OkL C fr s body) old s
          (upL_spec C body) ho) ho
    · intro j o ho
      cases old with
      | none => simp [oldItems] at ho
      | some x =>
        have := okN_carry (e1.carry (C := C)) _ _ _ (h x rfl)
        unfold OkN at this
        obtain ⟨ds, fs, rfl, _, k3⟩ := this
        rw [Nat.zero_add]
        exact k3 j o ho
    · unfold OkN
      refine ⟨r.1, fs, rfl, ?_, fun i f hf => ?_⟩
      · rw [q.1]; exact (e2.carry (C := C)).2 _ _ _ _ _ k
      · have := q.2 i f hf
        rw [Nat.zero_add] at this
        exact this
theorem upL_spec (C : Cfg) : ∀ (ns : List Nd) (env : Scope) (olds : List In) (s : Store),
    (olds = [] ∨ OkL C false s ns env olds) →
    Grows s (upL C ns env olds s) (fun xs t => OkL C true t ns env xs)
  | [], env, olds, s, h => by unfold upL; exact .ok (by unfold OkL; rfl)
  | nd :: ns, env, olds, s, h => by
    unfold upL
    refine (upN_spec C nd env olds.head? s fun o ho => ?_).andThen fun x s1 e1 k1 => ?_
    · rcases h with rfl | h
      · cases ho
      · unfold OkL at h
        obtain ⟨x, xs, rfl, k2, _⟩ := h
        cases ho; exact k2
    refine (upL_spec C ns env olds.tail s1 ?_).andThen fun xs s2 e2 k2 => .ok ?_
    · rcases h with rfl | h
      · exact .inl rfl
      · unfold OkL at h
        obtain ⟨x, xs, rfl, _, k3⟩ := h
        exact .inr (okL_carry e1.carry ns env xs k3)
    · unfold OkL; exact ⟨x, xs, rfl, okN_carry e2.carry nd env x k1, k2⟩
end

theorem upF_spec (C : Cfg) (ns : List Nd) (env : Scope) (old : Option In) (s : Store)
    (h : ∀ o, old = some o → OkF C false s ns env o) :
    Grows s (upF C ns env old s) (fun x t => OkF C true t ns env x) :=
  frag_spec C (tagsOf ns) env (upL C ns) (fun fr s => OkL C fr s ns) old s (upL_spec C ns) h

/-! ## Nothing to update -/

theorem check_fresh {C : Cfg} {s : Store} (g : Good s) : ∀ (ds : List Dep), Fresh s C.depth ds →
    (∀ d ∈ ds, Past s d) → check (get C.depth []) ds s = (.ok true, s)
  | [], _, _ => rfl
  | d :: ds, h, k => by
    have ih := check_fresh g ds (fun d hd => h d (List.mem_cons_of_mem _ hd)) (fun d hd => k d (List.mem_cons_of_mem _ hd))
    unfold check
    split
    · next hs =>
      obtain ⟨h1, h2⟩ := h d (by simp) hs
      obtain ⟨a, q1, q2, q3, q4, q5⟩ := k d (by simp)
      have hv : a.slots.ver d.name = d.rd.ver := by unfold Store.ver at h2; rw [q1] at h2; exact h2
      have : s.rd d.cell d.name = .ok d.rd := by
        unfold Store.rd
        simp only [q1, q5 hv.symm, q3, hv]
      rw [clean_rd g _ _ h1 _ (Nat.le_refl _) [] (by simp), this]
      simp only [Res.andThen, ite_true]
      exact ih
    · exact ih

theorem effect_idle {α : Type} {C : Cfg} {s : Store} (g : Good s) {env : Scope} {p : P α} {ds : List Dep} {a : α}
    (h : Eff C true s env p ds a) : effect C env p (some (ds, a)) s = (.ok (ds, a), s) := by
  obtain ⟨A, _, _, k⟩ := h.1
  unfold effect
  simp only [check_fresh g ds (h.2 rfl) (fun d hd => (k d hd).2.2), Res.andThen, ite_true]

theorem loop_idle {f : Nat → Option In → Store → Res In} {s : Store} : ∀ (fs : List In) (i : Nat),
    (∀ j x, fs[j]? = some x → f (i + j) (some x) s = (.ok x, s)) → loop f i fs.length fs s = (.ok fs, s)
  | [], _, _ => rfl
  | x :: fs, i, h => by
    have h0 := h 0 x rfl
    simp only [List.length_cons, loop, List.head?_cons, List.tail_cons, Nat.add_zero] at h0 ⊢
    rw [h0]
    simp only [Res.andThen]
    rw [loop_idle fs (i + 1) fun j y hj => by rw [show i + 1 + j = i + (j + 1) by omega]; exact h (j + 1) y hj]

mutual
/-- **The update of an instance that is up to date does nothing** (sec-flushing): it gives the same instance, and runs
    nothing. -/
theorem upN_idle {C : Cfg} {s : Store} (g : Good s) : ∀ (nd : Nd) (env : Scope) (x : In), OkN C true s nd env x →
    upN C nd env (some x) s = (.ok x, s)
  | .text e, env, x, h => by
    unfold OkN at h
    obtain ⟨ds, t, rfl, k⟩ := h
    unfold upN
    simp only [oldText, effect_idle g k, Res.andThen]
  | .el _ kids, env, x, h => by
    unfold OkN at h
    obtain ⟨f, rfl, c, env', ks, rfl, _, _, k⟩ := h
    unfold upN
    simp only [oldEl, frag, upL_idle g kids env' ks k, Res.andThen]
  | .btn _ _, env, x, h => by unfold OkN at h; subst h; unfold upN; rfl
  | .tag _, env, x, h => by unfold OkN at h; subst h; unfold upN; rfl
  | .ifb t a b, env, x, h => by
    unfold OkN at h
    obtain ⟨ds, v, f, rfl, k, k1, k2⟩ := h
    unfold upN
    simp only [oldTest, effect_idle g k, Res.andThen]
    cases v with
    | true =>
      obtain ⟨c, env', ks, rfl, _, _, k⟩ := k1 rfl
      simp only [oldIf, ite_true, frag, upL_idle g a env' ks k, Res.andThen]
    | false =>
      obtain ⟨c, env', ks, rfl, _, _, k⟩ := k2 rfl
      simp only [oldIf, ite_true, frag, upL_idle g b env' ks k, Res.andThen]
  | .each coll pat idx body, env, x, h => by
    unfold OkN at h
    obtain ⟨ds, fs, rfl, k, k1⟩ := h
    unfold upN
    simp only [oldCount, effect_idle g k, Res.andThen, oldItems]
    rw [loop_idle fs 0 fun j y hj => ?_]
    obtain ⟨c, env', f, rfl, _, _, c', env'', ks, rfl, _, _, k⟩ := k1 j y hj
    simp only [item, frag, upL_idle g body env'' ks k, Res.andThen]
theorem upL_idle {C : Cfg} {s : Store} (g : Good s) : ∀ (ns : List Nd) (env : Scope) (xs : List In),
    OkL C true s ns env xs → upL C ns env xs s = (.ok xs, s)
  | [], _, _, h => by unfold OkL at h; subst h; unfold upL; rfl
  | nd :: ns, env, xs, h => by
    unfold OkL at h
    obtain ⟨x, xs', rfl, k1, k2⟩ := h
    unfold upL
    simp only [List.head?_cons, List.tail_cons, upN_idle g nd env x k1, Res.andThen, upL_idle g ns env xs' k2]
end

theorem upF_idle {C : Cfg} {s : Store} (g : Good s) {ns : List Nd} {env : Scope} {x : In} (h : OkF C true s ns env x) :
    upF C ns env (some x) s = (.ok x, s) := by
  obtain ⟨c, env', ks, rfl, _, _, k⟩ := h
  simp only [upF, frag, upL_idle g ns env' ks k, Res.andThen]

end SvelteRender.Pkg10TemplateTags12
