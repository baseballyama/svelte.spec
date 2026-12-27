/-
  Annex D.7 (SvelteSSR), package 04-state-12: the requirements about state on the server (sec-state-runtime-server,
  sec-state-fields-runtime-server, sec-state-snapshot-runtime, sec-state-eager-runtime-server).
-/
import SvelteSSR.Pkg04State12Erase
import SvelteSSR.Pkg04State12Clone

namespace SvelteSSR.Pkg04State12

/-! ## Template expressions are evaluated once -/

theorem sites_append {n tr : List Ev} (h : ∀ i, Ev.site i ∉ n) : sites (n ++ tr) = sites tr := by
  have : n.filterMap Ev.siteOf = [] := by
    refine List.filterMap_eq_nil_iff.mpr (fun e he => ?_)
    cases e with
    | site i => exact absurd he (h i)
    | _ => rfl
  unfold sites
  rw [List.filterMap_append, this, List.nil_append]

theorem sites_rel {s s' : S} (h : Rel s s') : sites s'.tr = sites s.tr := by
  obtain ⟨_, n, e, k⟩ := h; rw [e, sites_append k]

/-- What a part of the rendering does: the memory stays what the trace says, and `L` are the template expressions that it evaluates. -/
def Part (s s' : S) (L : List Nat) : Prop := (Good s → Good s') ∧ (∃ n, s'.tr = n ++ s.tr) ∧ sites s'.tr = sites s.tr ++ L

theorem Part.refl (s : S) : Part s s [] := ⟨id, ⟨[], rfl⟩, by simp⟩
theorem Part.trans {a b c : S} {L M : List Nat} (h : Part a b L) (h' : Part b c M) : Part a c (L ++ M) := by
  obtain ⟨g, ⟨n, e⟩, k⟩ := h
  obtain ⟨g', ⟨n', e'⟩, k'⟩ := h'
  exact ⟨g' ∘ g, ⟨n' ++ n, by rw [e', e, List.append_assoc]⟩, by rw [k', k, List.append_assoc]⟩

theorem good_emit {s : S} {i : Nat} (g : Good s) : Good (s.emit (.site i)) := ⟨g.cells, g.props⟩

theorem site_part {P : Prog} {n : Nat} {env : Env} {i : Nat} {e : Exp} {s s' : S} {v : Val} (h : site P n env i e s = some (v, s')) :
    Part s s' [i] := by
  have r := eval_rel P n _ _ _ _ _ h
  refine ⟨fun g => r.1 (good_emit g), ?_, ?_⟩
  · obtain ⟨m, hm, _⟩ := r.2; exact ⟨m ++ [.site i], by simp [hm, S.emit]⟩
  · rw [sites_rel r]; simp [sites, S.emit, Ev.siteOf]

theorem renderAttrs_part (P : Prog) (n : Nat) (env : Env) : ∀ (as : List Attr) {s s' : S} {t : String},
    renderAttrs P n env as s = some (t, s') → Part s s' (as.map (·.i))
  | [], _, _, _, e => by cases e; exact .refl _
  | a :: as, _, _, _, e => by
    simp only [renderAttrs, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, rfl⟩ := e
    exact (site_part h1).trans (renderAttrs_part P n env as h2)

theorem renderItems_part {f : Val → S → Option (String × S)} {Q : List Nat → Prop}
    (h : ∀ v s t s', f v s = some (t, s') → ∃ L, Part s s' L ∧ Q L) : ∀ (vs : List Val) {s s' : S} {t : String},
    renderItems f vs s = some (t, s') → ∃ Ls : List (List Nat), Part s s' Ls.flatten ∧ Ls.length = vs.length ∧ ∀ L ∈ Ls, Q L
  | [], _, _, _, e => by cases e; exact ⟨[], .refl _, rfl, by simp⟩
  | v :: vs, _, _, _, e => by
    simp only [renderItems, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, rfl⟩ := e
    obtain ⟨L, a, b⟩ := h _ _ _ _ h1
    obtain ⟨Ls, a', b', c'⟩ := renderItems_part h vs h2
    exact ⟨L :: Ls, a.trans a', by simp [b'], fun M hM => (List.mem_cons.mp hM).elim (fun h => h ▸ b) (c' M)⟩

/-- **Every template expression is evaluated once** (state.server.value): the expressions that a rendering evaluates are, in document order
  and with nothing left out or evaluated again, those of a path through the template (`Path`): every expression outside of blocks one time,
  the condition of an if block and the expressions of one branch, the collection of an each block and the expressions of its body one time
  for each item. `render_if` and `render_each` say which branch and how many items. -/
theorem render_once (P : Prog) (n : Nat) : ∀ (T : Tpl) (env : Env) {s s' : S} {t : String}, render P n env T s = some (t, s') →
    ∃ L, Part s s' L ∧ Path T L
  | .nil, _, _, _, _, e => by cases e; exact ⟨[], .refl _, .nil⟩
  | .text t k, env, _, _, _, e => by
    simp only [render, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, rfl⟩ := e
    obtain ⟨L, a, b⟩ := render_once P n k env h1
    exact ⟨L, a, .text b⟩
  | .expr i x k, env, _, _, _, e => by
    simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, rfl⟩ := e
    obtain ⟨L, a, b⟩ := render_once P n k env h2
    exact ⟨[i] ++ L, (site_part h1).trans a, .expr b⟩
  | .el tag as kids k, env, _, _, _, e => by
    simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, rfl⟩ := e
    obtain ⟨L, a, b⟩ := render_once P n kids env h2
    obtain ⟨M, a', b'⟩ := render_once P n k env h3
    exact ⟨as.map (·.i) ++ L ++ M, ((renderAttrs_part P n env as h1).trans a).trans a', .el b b'⟩
  | .ifb i x a b k, env, _, _, _, e => by
    simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, _, _, h2, _, _, h3, _, rfl⟩ := e
    obtain ⟨M, m1, m2⟩ := render_once P n k env h3
    split at h2
    · obtain ⟨L, l1, l2⟩ := render_once P n a env h2
      exact ⟨[i] ++ L ++ M, ((site_part h1).trans l1).trans m1, .ift l2 m2⟩
    · obtain ⟨L, l1, l2⟩ := render_once P n b env h2
      exact ⟨[i] ++ L ++ M, ((site_part h1).trans l1).trans m1, .iff l2 m2⟩
  | .each i x y body els k, env, _, _, _, e => by
    simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at e
    obtain ⟨_, _, h1, vs, _, _, _, h2, _, _, h3, _, rfl⟩ := e
    obtain ⟨M, m1, m2⟩ := render_once P n k env h3
    split at h2
    · obtain ⟨L, l1, l2⟩ := render_once P n els env h2
      exact ⟨[i] ++ L ++ M, ((site_part h1).trans l1).trans m1, .els l2 m2⟩
    · next hv =>
      obtain ⟨Ls, l1, l2, l3⟩ := renderItems_part (Q := Path body) (fun v s t s' h => body_part (render_once P n body) h) vs h2
      refine ⟨[i] ++ Ls.flatten ++ M, ((site_part h1).trans l1).trans m1, .each (fun h => hv ?_) l3 m2⟩
      rw [h] at l2; exact List.length_eq_zero_iff.mp l2.symm
where
  body_part {P : Prog} {n : Nat} {env : Env} {x : String} {body : Tpl} {v : Val} {s s' : S} {t : String}
      (h : ∀ (env : Env) {s s' : S} {t : String}, render P n env body s = some (t, s') → ∃ L, Part s s' L ∧ Path body L)
      (e : render P n ((x, (s.declare v).1) :: env) body (s.declare v).2 = some (t, s')) : ∃ L, Part s s' L ∧ Path body L := by
    obtain ⟨L, a, b⟩ := h _ e
    have r := rel_declare s v
    exact ⟨[] ++ L, Part.trans ⟨r.1, r.2.imp (fun _ h => h.1), by rw [sites_rel r, List.append_nil]⟩ a, b⟩

/-- In a template without blocks, the expressions of a path are all its expressions. -/
theorem path_flat {T : Tpl} {L : List Nat} (h : Path T L) : T.flat = true → L = T.occs := by
  induction h with
  | nil => exact fun _ => rfl
  | text _ ih => exact ih
  | expr _ ih => exact fun hf => by rw [ih hf]; rfl
  | el _ _ ih1 ih2 =>
    intro hf
    simp only [Tpl.flat, Bool.and_eq_true] at hf
    rw [ih1 hf.1, ih2 hf.2]; rfl
  | _ => exact fun hf => by cases hf

/-- An if block evaluates its condition one time, and then the expressions of the branch that the value selects, and of no other. -/
theorem render_if {P : Prog} {n : Nat} {env : Env} {i : Nat} {c : Exp} {a b k : Tpl} {s s' : S} {t : String}
    (h : render P n env (.ifb i c a b k) s = some (t, s')) :
    ∃ v s1 L M, site P n env i c s = some (v, s1) ∧ Path (if P.truthy v then a else b) L ∧ Path k M ∧ sites s'.tr = sites s.tr ++ (i :: L ++ M) := by
  simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨v, s1, h1, _, _, h2, _, _, h3, _, rfl⟩ := h
  obtain ⟨M, m1, m2⟩ := render_once P n k env h3
  rw [← apply_ite (fun T => render P n env T s1)] at h2
  obtain ⟨L, l1, l2⟩ := render_once P n _ env h2
  exact ⟨v, s1, L, M, h1, l2, m2, (((site_part h1).trans l1).trans m1).2.2⟩

/-- An each block evaluates its collection one time, and then the expressions of its body one time for each item, `L` for one item; without
  items, those of the else fragment. -/
theorem render_each {P : Prog} {n : Nat} {env : Env} {i : Nat} {e : Exp} {x : String} {body els k : Tpl} {s s' : S} {t : String}
    (h : render P n env (.each i e x body els k) s = some (t, s')) :
    ∃ v s1 vs Ls M, site P n env i e s = some (v, s1) ∧ items s1 v = some vs ∧ Path k M ∧ sites s'.tr = sites s.tr ++ (i :: List.flatten Ls ++ M) ∧
      ((vs = [] ∧ ∃ L, Ls = [L] ∧ Path els L) ∨ (vs ≠ [] ∧ Ls.length = vs.length ∧ ∀ L ∈ Ls, Path body L)) := by
  simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨v, s1, h1, vs, h0, _, _, h2, _, _, h3, _, rfl⟩ := h
  obtain ⟨M, m1, m2⟩ := render_once P n k env h3
  split at h2
  · obtain ⟨L, l1, l2⟩ := render_once P n els env h2
    exact ⟨v, s1, [], [L], M, h1, h0, m2, by simpa using (((site_part h1).trans l1).trans m1).2.2, Or.inl ⟨rfl, L, rfl, l2⟩⟩
  · next hv =>
    obtain ⟨Ls, l1, l2, l3⟩ := renderItems_part (Q := Path body) (fun v s t s' h => render_once.body_part (render_once P n body) h) vs h2
    exact ⟨v, s1, vs, Ls, M, h1, h0, m2, (((site_part h1).trans l1).trans m1).2.2, Or.inr ⟨fun h => hv h, l2, l3⟩⟩

/-! ## state.server.value -/

/-- **`$state(v)` and `$state.raw(v)` are `v`, and a state variable is an ordinary variable** (state.server.value), for every program and at every
  position: the rune call evaluates to the value of its argument, with nothing else done; and the component renders the same HTML, with
  the same log and memory, as the ordinary JavaScript component in which every rune call is replaced by its argument, in the script, in
  functions, in classes and in the template. -/
theorem server_value (P : Prog) (n : Nat) (C : Comp) :
    (∀ raw e env s, eval P n env (.state raw e) s = eval P n env e s) ∧
    component P n C = component P.erase n C.erase ∧ (∀ e : Exp, e.erase.stateful = false) :=
  ⟨fun _ _ _ _ => by cases n <;> rfl, (component_erase P n C).symm, erase_stateless⟩

/-- **A variable holds the value written last** (state.server.value): in a run of a component, for the memory that any script leaves and
  that any part of the template then finds, reading a variable gives the value written to it last, by its declaration or by an
  assignment, wherever that is; and each expression is evaluated once, in document order (`Path`). -/
theorem server_current (P : Prog) (n : Nat) (C : Comp) {html : String} {s' : S} (h : component P n C = some (html, s')) :
    Good s' ∧ Path C.tpl (sites s'.tr) ∧ (C.tpl.flat = true → sites s'.tr = C.tpl.occs) ∧
    ∃ env s, script P n C.script [] S.init = some (env, s) ∧ Good s ∧ sites s.tr = [] ∧ render P n env C.tpl s = some (html, s') := by
  simp only [component, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨env, s, h1, h2⟩ := h
  have r := script_rel P n _ _ _ _ _ h1
  have g := r.1 good_init
  have hs : sites s.tr = [] := by rw [sites_rel r]; rfl
  obtain ⟨L, ⟨p1, _, p3⟩, p4⟩ := render_once P n C.tpl env h2
  rw [hs, List.nil_append] at p3
  exact ⟨p1 g, p3 ▸ p4, fun hf => by rw [p3, path_flat p4 hf], env, s, h1, g, hs, h2⟩

/-- Reading a variable in a memory that a run has made. -/
theorem read_variable (P : Prog) (n : Nat) {env : Env} {x : String} {c : Nat} (hx : env.lookup x = some c) {s : S} (g : Good s) :
    eval P n env (.var x) s = (lastCell s.tr c).map (·, s) := by
  cases n <;> simp [eval, evalE, hx, g.cells c]

theorem lastCell_append {c : Nat} : ∀ {n : List Ev} {tr : List Ev}, (∀ v, Ev.cell c v ∉ n) → lastCell (n ++ tr) c = lastCell tr c
  | [], _, _ => rfl
  | e :: n, tr, h => by
    have ih := lastCell_append (n := n) (tr := tr) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases e with
    | cell c' v =>
      have hc : c' ≠ c := by rintro rfl; exact h v List.mem_cons_self
      simp only [List.cons_append, lastCell]; rw [ite_eq_right hc]; exact ih
    | _ => simpa [lastCell] using ih

theorem lastProp_append {a : Nat} {k : String} : ∀ {n : List Ev} {tr : List Ev}, (∀ v, Ev.prop a k v ∉ n) → (∀ ps, Ev.made a ps ∉ n) →
    lastProp (n ++ tr) a k = lastProp tr a k
  | [], _, _, _ => rfl
  | e :: n, tr, h, h' => by
    have ih := lastProp_append (n := n) (tr := tr) (fun v hv => h v (List.mem_cons_of_mem _ hv)) (fun v hv => h' v (List.mem_cons_of_mem _ hv))
    cases e with
    | prop a' k' v =>
      have hc : ¬ (a' = a ∧ k' = k) := by rintro ⟨rfl, rfl⟩; exact h v List.mem_cons_self
      simp only [List.cons_append, lastProp]; rw [ite_eq_right hc]; exact ih
    | made a' ps =>
      have hc : a' ≠ a := by rintro rfl; exact h' ps List.mem_cons_self
      simp only [List.cons_append, lastProp]; rw [ite_eq_right hc]; exact ih
    | _ => simpa [lastProp] using ih

/-! ## Properties: state.server.mutation-before-render, state.field.server -/

/-- Reading a property in a memory that a run has made: the value assigned last, by whatever code. -/
theorem read_property {s : S} (g : Good s) {a : Nat} {o : Obj} (ho : s.objs[a]? = some o) {k : String} (hk : o.kind ≠ .arr ∨ k ≠ "length") :
    s.read (.ref a) k = some ((lastProp s.tr a k).getD .undef) := by
  have := g.props a k
  rw [ho, Option.bind_some] at this
  have hc : ¬ (o.kind = .arr ∧ k = "length") := fun h => hk.elim (fun h' => h' h.1) (fun h' => h' h.2)
  simp [S.read, ho, hc, this]

theorem put_objs {s s' : S} {a : Nat} {k : String} {v : Val} (h : s.put (.ref a) k v = some s') :
    ∃ o, s.objs[a]? = some o ∧ s'.objs[a]? = some { o with props := upsert o.props k v } ∧ (∀ b, b ≠ a → s'.objs[b]? = s.objs[b]?) ∧
      (o.kind = .arr → k ≠ "length") := by
  unfold S.put at h
  simp only at h
  cases ho : s.objs[a]? with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h; simp only at h
    split at h
    · cases h
    · rename_i hc
      cases h
      have hl := (List.getElem?_eq_some_iff.mp ho).1
      exact ⟨o, rfl, by simp [hl], fun b hb => List.getElem?_set_ne (Ne.symm hb), fun hk hkl => hc ⟨hk, Or.inl hkl⟩⟩

/-- **A property holds what is assigned** (state.field.server): after `o.k = v`, with `o` an instance and `k` a state field, or any other object and
  key, reading `o.k` gives `v`, reading another property or another object gives what it gave (the length of an array aside); and after any further code
  (`Rel`) that does not write `o.k`, reading `o.k` still gives `v`. -/
theorem read_after_put {s s' : S} {a : Nat} {k : String} {v : Val} (h : s.put (.ref a) k v = some s') :
    s'.read (.ref a) k = some v ∧
    (∀ b k', (b ≠ a ∨ (k' ≠ k ∧ k' ≠ "length")) → s'.read (.ref b) k' = s.read (.ref b) k') ∧
    ∀ s'', Good s → Rel s' s'' → (∃ n, s''.tr = n ++ s'.tr ∧ (∀ w, Ev.prop a k w ∉ n) ∧ ∀ ps, Ev.made a ps ∉ n) →
      ∀ o, s''.objs[a]? = some o → (o.kind ≠ .arr ∨ k ≠ "length") → s''.read (.ref a) k = some v := by
  obtain ⟨o, h1, h2, h3, h4⟩ := put_objs h
  refine ⟨?_, fun b k' hb => ?_, fun s'' g r hn o' ho' hk => ?_⟩
  · have hc : ¬ (o.kind = .arr ∧ k = "length") := fun h => h4 h.1 h.2
    simp [S.read, h2, hc, lookup_upsert]
  · by_cases hba : b = a
    · subst hba
      obtain ⟨hk, hl⟩ := hb.resolve_left (fun h => h rfl)
      simp [S.read, h1, h2, hl, lookup_upsert, Ne.symm hk]
    · simp only [S.read, h3 b hba]
  · obtain ⟨n, hn, n1, n2⟩ := hn
    obtain ⟨r1, a', ha', ht⟩ := rel_put h
    cases ha'
    rw [read_property (r.1 (r1.1 g)) ho' hk, hn, lastProp_append n1 n2, ht]
    simp [lastProp]

theorem script_snoc (P : Prog) (n : Nat) (st : Stm) : ∀ (ss : List Stm) (env : Env) (s : S),
    script P n (ss ++ [st]) env s = (script P n ss env s).bind (fun (env, s) => script P n [st] env s)
  | [], _, _ => rfl
  | .decl x e :: ss, env, s => by
    simp only [List.cons_append, script, Option.bind_assoc]
    congr 1; funext y; exact script_snoc P n st ss _ _
  | .exp e :: ss, env, s => by
    simp only [List.cons_append, script, Option.bind_assoc]
    congr 1; funext y; exact script_snoc P n st ss _ _

/-- What the expression tags `{x}` and `{x.k}` show. -/
theorem shows_property {P : Prog} {n : Nat} {env : Env} {i : Nat} {x k : String} {c a : Nat} {T : Tpl} {s s' : S} {html : String} (g : Good s)
    (hx : env.lookup x = some c) (hc : lastCell s.tr c = some (.ref a)) (hk : k ≠ "length")
    (h : render P n env (.expr i (.get (.var x) k) T) s = some (html, s')) :
    ∃ rest, html = text P ((lastProp s.tr a k).getD .undef) ++ rest := by
  simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨v, s1, h1, rest, _, _, rfl, _⟩ := h
  refine ⟨rest, ?_⟩
  have hv : eval P n env (.get (.var x) k) (s.emit (.site i)) = some (v, s1) := h1
  have hs : s.cells[c]? = some (.ref a) := (g.cells c).trans hc
  have h2 : (s.read (.ref a) k).map (·, s.emit (.site i)) = some (v, s1) := by
    cases n <;> simpa [eval, evalE, hx, hs, S.read, S.emit] using hv
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h2
  obtain ⟨w, h3, rfl, _⟩ := h2
  cases ho : s.objs[a]? with
  | none => simp [S.read, ho] at h3
  | some o =>
    rw [read_property g ho (Or.inr hk)] at h3
    cases h3; rfl

theorem shows_variable {P : Prog} {n : Nat} {env : Env} {i : Nat} {x : String} {c : Nat} {T : Tpl} {s s' : S} {html : String} (g : Good s)
    (hx : env.lookup x = some c) (h : render P n env (.expr i (.var x) T) s = some (html, s')) :
    ∃ v rest, lastCell s.tr c = some v ∧ html = text P v ++ rest := by
  simp only [render, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨v, s1, h1, rest, _, _, rfl, _⟩ := h
  have hv : eval P n env (.var x) (s.emit (.site i)) = some (v, s1) := h1
  rw [read_variable P n hx (good_emit g)] at hv
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hv
  obtain ⟨w, h2, rfl, _⟩ := hv
  exact ⟨w, rest, h2, rfl⟩

/-- **What the script has changed is in the HTML** (state.server.mutation-before-render). The template is rendered on the memory that the whole
  script has left, and nothing of it is evaluated before. So an expression tag `{x}` shows the value written last to the variable by the
  script, and `{x.k}` the value assigned last to the property, whatever code of the script did it and however long after the declaration.
  In particular, when the script ends with `x.k = e`, and `e` does not assign `x`, the tag `{x.k}` shows the value that `e` had. -/
theorem mutation_before_render (P : Prog) (n : Nat) (C : Comp) {html : String} {s' : S} (h : component P n C = some (html, s')) :
    ∃ env s, script P n C.script [] S.init = some (env, s) ∧ sites s.tr = [] ∧ render P n env C.tpl s = some (html, s') ∧
      (∀ i x c T, C.tpl = .expr i (.var x) T → env.lookup x = some c → ∃ v rest, lastCell s.tr c = some v ∧ html = text P v ++ rest) ∧
      (∀ i x k c a T, C.tpl = .expr i (.get (.var x) k) T → k ≠ "length" → env.lookup x = some c → lastCell s.tr c = some (.ref a) →
        ∃ rest, html = text P ((lastProp s.tr a k).getD .undef) ++ rest) ∧
      (∀ i x k e ss T, C.tpl = .expr i (.get (.var x) k) T → k ≠ "length" → C.script = ss ++ [.exp (.set (.var x) k e)] →
        ∃ s0 v s1, script P n ss [] S.init = some (env, s0) ∧ eval P n env e s0 = some (v, s1) ∧
          ((∀ c, env.lookup x = some c → lastCell s1.tr c = lastCell s0.tr c) → ∃ rest, html = text P v ++ rest)) := by
  obtain ⟨_, _, _, env, s, h1, g, h2, h3⟩ := server_current P n C h
  refine ⟨env, s, h1, h2, h3, fun i x c T hT hx => ?_, fun i x k c a T hT hk hx hc => ?_, fun i x k e ss T hT hk hs => ?_⟩
  · rw [hT] at h3; exact shows_variable g hx h3
  · rw [hT] at h3; exact shows_property g hx hc hk h3
  · rw [hs, script_snoc] at h1
    simp only [script, Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨env0, s0, k1, w, s2, k2, rfl, rfl⟩ := h1
    have k3 : ∃ o v s1, eval P n env0 (.var x) s0 = some (o, s0) ∧ eval P n env0 e s0 = some (v, s1) ∧ s1.put o k v = some s2 := by
      have aux : ∀ ev, evalE P ev env0 (.set (.var x) k e) s0 = some (w, s2) →
          ∃ o v s1, evalE P ev env0 (.var x) s0 = some (o, s0) ∧ evalE P ev env0 e s0 = some (v, s1) ∧ s1.put o k v = some s2 := by
        intro ev hh
        simp only [evalE, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at hh ⊢
        obtain ⟨o, _, ⟨c, hc, o', ho, rfl, rfl⟩, v, s1, hv, s2', hp, rfl, rfl⟩ := hh
        exact ⟨_, _, _, ⟨c, hc, _, ho, rfl, trivial⟩, hv, hp⟩
      cases n <;> exact aux _ k2
    obtain ⟨o, v, s1, m1, m2, m3⟩ := k3
    refine ⟨s0, v, s1, k1, m2, fun hw => ?_⟩
    obtain ⟨_, a, rfl, m5⟩ := rel_put m3
    cases hx : env0.lookup x with
    | none => cases n <;> simp [eval, evalE, hx] at m1
    | some c =>
      have g0 := (script_rel P n _ _ _ _ _ k1).1 good_init
      rw [read_variable P n hx g0] at m1
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at m1
      obtain ⟨w', m6, rfl, _⟩ := m1
      have m7 : lastCell s2.tr c = some (.ref a) := by
        rw [m5]; simp only [lastCell]; rw [hw c hx, m6]
      rw [hT] at h3
      obtain ⟨rest, hr⟩ := shows_property g hx m7 hk h3
      refine ⟨rest, ?_⟩
      rw [hr, m5]; simp [lastProp]

/-- **State fields on the server are ordinary properties** (state.field.server), for every program: the component renders the same as the one whose
  classes have the plain fields `k = v` and assignments `this.k = v` in the place of `k = $state(v)` and `this.k = $state(v)`, public or private. An
  assignment to a field of an instance is what the next read of it gives, until something else assigns it (`read_after_put`). And the expression
  tag `{x.k}` shows the value assigned last at the time at which it is evaluated, wherever it is in the template: for the memory `s` of that
  moment, which the script and the part of the template before it have left. -/
theorem field_server (P : Prog) (n : Nat) (C : Comp) :
    component P n C = component P.erase n C.erase ∧
    (∀ (c : Nat) (cl : Cls), P.classes[c]? = some cl → P.erase.classes[c]? = some cl.erase ∧ cl.erase.fields = cl.fields.map (fun p => (p.1, p.2.erase)) ∧
      ∀ p ∈ cl.erase.fields, p.2.stateful = false) ∧
    (∀ {s s' : S} {a : Nat} {k : String} {v : Val}, s.put (.ref a) k v = some s' → s'.read (.ref a) k = some v) ∧
    (∀ {env : Env} {T0 : Tpl} {s0 s : S} {h0 : String}, Good s0 → render P n env T0 s0 = some (h0, s) → Good s ∧
      ∀ {i : Nat} {x k : String} {c a : Nat} {T : Tpl} {s' : S} {html : String}, env.lookup x = some c → lastCell s.tr c = some (.ref a) → k ≠ "length" →
        render P n env (.expr i (.get (.var x) k) T) s = some (html, s') → ∃ rest, html = text P ((lastProp s.tr a k).getD .undef) ++ rest) := by
  refine ⟨(component_erase P n C).symm, fun c cl hc => ⟨by simp [Prog.erase, hc], rfl, fun p hp => ?_⟩, fun h => (read_after_put h).1, fun g h => ?_⟩
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact erase_stateless q.2
  · obtain ⟨L, p, _⟩ := render_once P n _ _ h
    exact ⟨p.1 g, fun hx hc hk hr => shows_property (p.1 g) hx hc hk hr⟩

/-! ## state.eager.server -/

/-- **On the server, `$state.eager(e)` is `e`** (state.eager.server): it evaluates to the value of `e` and does nothing else, in every scope and memory, in a
  script, a function, a class or a template expression, and the component renders the same with `e` in its place. -/
theorem eager_server (P : Prog) (n : Nat) (C : Comp) (env : Env) (e : Exp) (s : S) (i : Nat) (T : Tpl) :
    eval P n env (.eager e) s = eval P n env e s ∧ render P n env (.expr i (.eager e) T) s = render P n env (.expr i e T) s ∧
    component P n C = component P.erase n C.erase ∧ (Exp.eager e).erase = e.erase := by
  have : ∀ s, eval P n env (.eager e) s = eval P n env e s := fun _ => by cases n <;> rfl
  exact ⟨this s, by simp only [render, site, this], (component_erase P n C).symm, rfl⟩

/-! ## state.snapshot.server-declaration -/

/-- **A snapshot that initializes a declaration is a snapshot** (state.snapshot.server-declaration): `let x = $state.snapshot(e)` in the script, and in a
  function, evaluates `e` to a value `v` and binds `x` to what Snapshot returns for `v`. So `x` is a new object if `v` is an array or a plain object; it
  has the values that `v` has at that time; and what is read from it does not change when the original does: whatever is written to an object that existed
  before (`h2`), as long as nothing writes to the copies. -/
theorem snapshot_declaration (P : Prog) (n : Nat) (x : String) (ign : Bool) (e : Exp) (ss : List Stm) (env : Env) (s : S) {r : Env × S}
    (h : script P n (.decl x (.snap ign e) :: ss) env s = some r) :
    ∃ v s1 v' s2, eval P n env e s = some (v, s1) ∧ snapshot P.dev ign v s1 = some (v', s2) ∧
      script P n ss ((x, s2.cells.length) :: env) (s2.declare v').2 = some r ∧
      eval P n ((x, s2.cells.length) :: env) (.var x) (s2.declare v').2 = some (v', (s2.declare v').2) ∧
      (∀ a o, v = .ref a → s1.objs[a]? = some o → (o.kind = .arr ∨ o.kind = .plain) → ∃ b, v' = .ref b ∧ s1.objs.length ≤ b) ∧
      (∀ p w, (∀ k ∈ p, k.startsWith "#" = false) → follow s1.objs v p = some w → (∀ a, w ≠ .ref a) → follow s2.objs v' p = some w) ∧
      (uncloned v s1 = false → ∀ h2 : Heap, (∀ b, s1.objs.length ≤ b → h2[b]? = s2.objs[b]?) → ∀ p, follow h2 v' p = follow s2.objs v' p) := by
  simp only [script, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨v', s2, h1, h2⟩ := h
  have h3 : ∃ v s1, eval P n env e s = some (v, s1) ∧ snapshot P.dev ign v s1 = some (v', s2) := by
    cases n <;> (simp only [eval, evalE, Option.bind_eq_some_iff, Prod.exists] at h1 ⊢; exact h1)
  obtain ⟨v, s1, h4, h5⟩ := h3
  obtain ⟨_, _, k1, k2, _, k3⟩ := snapshot_spec h5
  refine ⟨v, s1, v', s2, h4, h5, h2, ?_, fun a o hv ho hk => ?_, k2, k3⟩
  · cases n <;> simp [eval, evalE, S.declare]
  · obtain ⟨b, h6, h7, _⟩ := k1 a o hv ho hk; exact ⟨b, h6, h7⟩

/-- An assignment to an object that existed when the snapshot was taken does not show in the snapshot
  (state.snapshot.server-declaration): the case `const s = $state.snapshot(o); o.k = v`. -/
theorem snapshot_keeps {dev ign : Bool} {v v' : Val} {s s1 s2 : S} (h : snapshot dev ign v s = some (v', s1)) (hu : uncloned v s = false)
    {a : Nat} (ha : a < s.objs.length) {k : String} {w : Val} (hp : s1.put (.ref a) k w = some s2) (p : List String) :
    follow s2.objs v' p = follow s1.objs v' p := by
  exact (snapshot_spec h).2.2.2.2.2 hu _ (fun b hb => (put_objs hp).choose_spec.2.2.1 b (by omega)) p

end SvelteSSR.Pkg04State12
