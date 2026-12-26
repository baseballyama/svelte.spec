/-
  Annex D.6 (SvelteRender), package 10-template-tags-06: the requirements on rendered snippets, for the
  model with state and effects (`SvelteRender/Pkg10TemplateTags06.lean`).

  `Frag h ns x E N K`: the instance `x` of the template `ns` contains, at any depth, an instance `K` of the
  fragment `N` with the scope `E`. The theorems are about every such fragment of every reachable instance,
  so about every render tag of a running component.

  * `tag_renders` (render.renders, snippet.render.body), `param_value` (snippet.params.values),
    `flush_in_place` (render.args-reactive, snippet.params.reactive);
  * `within_read`, `renders_declared`, `renders_itself` (snippet.scope.closure, snippet.scope.hoisting,
    snippet.scope.recursion);
  * `instances_separate`, `state_separate` (snippet.render.instances);
  * `server_client`, `server_tag` (render.server, snippet.server).

  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg10TemplateTags06Ids

namespace SvelteRender.Pkg10TemplateTags06

set_option autoImplicit false

variable {V : Type} {O : Ops V}

/-! ## The fragments of an instance -/

/-- `x`, an instance of the template `ns`, contains the instance `K` of the fragment `N`, whose scope is
    `E`: `x` itself, or a fragment in the content of an element, in the branch of an if block, in an item
    of an each block, or in the body of the snippet that a render tag shows. -/
inductive Frag (h : Hp V) : List (Nd V) → In V → Env V → List (Nd V) → List (In V) → Prop
  | here {ns : List (Nd V)} {env : Env V} {own : List Nat} {ks : List (In V)} :
      Frag h ns (.fr env own ks) env ns ks
  | el {ns N : List (Nd V)} {env env0 E : Env V} {own : List Nat} {ks K : List (In V)} {j id : Nat}
      {tag tag' : String} {att : Option (Rd V V)} {acts acts' : List (String × Rd V V)} {kids : List (Nd V)}
      {a : Option (Nat × List (Sg V) × V)} {k : In V} : ns[j]? = some (.el tag att acts kids) →
      ks[j]? = some (.el id tag' a env0 acts' k) → Frag h kids k E N K → Frag h ns (.fr env own ks) E N K
  | ifb {ns N : List (Nd V)} {env E : Env V} {own : List Nat} {ks K : List (In V)} {j key : Nat}
      {t : Rd V V} {c a : List (Nd V)} {k : In V} : ns[j]? = some (.ifb t c a) →
      ks[j]? = some (.blk key [k]) → Frag h (if key = 1 then c else a) k E N K →
      Frag h ns (.fr env own ks) E N K
  | each {ns N : List (Nd V)} {env E : Env V} {own : List Nat} {ks K xs : List (In V)} {j key : Nat}
      {coll : Rd V V} {ctx : String} {idx : Option String} {body : List (Nd V)} {k : In V} :
      ns[j]? = some (.each coll ctx idx body) → ks[j]? = some (.blk key xs) → k ∈ xs →
      Frag h body k E N K → Frag h ns (.fr env own ks) E N K
  | render {ns N : List (Nd V)} {env E : Env V} {own : List Nat} {ks K : List (In V)} {j i : Nat}
      {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {s : Sn V} {k : In V} :
      ns[j]? = some (.render callee opt args) → ks[j]? = some (.blk (i + 1) [k]) →
      h.snips[i]? = some s → Frag h s.body k E N K → Frag h ns (.fr env own ks) E N K

theorem ShL.length {h : Hp V} {env : Env V} : ∀ {ns : List (Nd V)} {xs : List (In V)},
    ShL O h env ns xs → ns.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h2 => congrArg Nat.succ h2.length

theorem ShL.get {h : Hp V} {env : Env V} : ∀ {ns : List (Nd V)} {xs : List (In V)} {j : Nat} {nd : Nd V}
    {x : In V}, ShL O h env ns xs → ns[j]? = some nd → xs[j]? = some x → ShN O h env nd x
  | _, _, _, _, _, .nil, h1, _ => by simp at h1
  | _, _, 0, _, _, .cons h _, h1, h2 => by simp at h1 h2; subst h1; subst h2; exact h
  | _, _, j + 1, _, _, .cons _ h, h1, h2 => by simp at h1 h2; exact h.get h1 h2

theorem ShFs.mem {h : Hp V} : ∀ {envs : List (Env V)} {ns : List (Nd V)} {xs : List (In V)} {x : In V},
    ShFs O h envs ns xs → x ∈ xs → ∃ e ∈ envs, ShF O h e ns x
  | _, _, _, _, .nil, hm => by cases hm
  | _, _, _, _, .cons h1 h2, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, .head _, h1⟩
    · obtain ⟨e, h3, h4⟩ := h2.mem hm; exact ⟨e, .tail _ h3, h4⟩

/-- Every fragment of an instance that shows the values of a store shows them. -/
theorem frag_shows {h : Hp V} (hw : Wf h) {ns N : List (Nd V)} {x : In V} {E : Env V} {K : List (In V)}
    (hf : Frag h ns x E N K) : ∀ {env : Env V}, ShF O h env ns x → Below h env →
    ShL O h E N K ∧ Below h E := by
  induction hf with
  | here => intro env hs hb; cases hs with | mk h1 h2 => exact ⟨h2, h1.below hb⟩
  | el h1 h2 _ ih =>
    intro env hs hb
    cases hs with
    | mk h3 h4 => cases h4.get h1 h2 with | el _ h5 => exact ih h5 (h3.below hb)
  | @ifb _ _ _ _ _ _ _ _ _ _ _ _ k h1 h2 _ ih =>
    intro env hs hb
    cases hs with
    | mk h3 h4 =>
      have h5 := h4.get h1 h2
      generalize hx : In.blk _ [k] = y at h5
      cases h5 with
      | @ifb _ _ _ _ v k' h6 h7 =>
        injection hx with h8 h9
        cases h9
        refine ih ?_ (h3.below hb)
        rw [h8]; cases hv : O.truthy v <;> simpa [hv] using h7
  | each h1 h2 h3 _ ih =>
    intro env hs hb
    cases hs with
    | mk h4 h5 =>
      cases h5.get h1 h2 with
      | each _ h6 =>
        obtain ⟨e, h7, h8⟩ := h6.mem h3
        exact ih h8 (below_items (h4.below hb) e h7)
  | render h1 h2 h3 _ ih =>
    intro env hs hb
    cases hs with
    | mk h4 h5 =>
      cases h5.get h1 h2 with
      | render h6 h7 =>
        have h8 := (target_some h6).1
        rw [h3] at h8; cases h8
        exact ih h7 (below_param hw (h4.below hb) h3 _)

theorem viewL_append' : ∀ a b : List (In V), viewL (a ++ b) = viewL a ++ viewL b
  | [], _ => rfl
  | x :: a, b => by simp [viewL, viewL_append' a b]

theorem ShL.split {h : Hp V} {env : Env V} : ∀ {pre post : List (Nd V)} {nd : Nd V} {xs : List (In V)},
    ShL O h env (pre ++ nd :: post) xs → ∃ as x bs, xs = as ++ x :: bs ∧ ShL O h env pre as ∧
      ShN O h env nd x ∧ ShL O h env post bs
  | [], _, _, _, hs => by
    cases hs with | cons h1 h2 => exact ⟨[], _, _, rfl, .nil, h1, h2⟩
  | _ :: pre, _, _, _, hs => by
    cases hs with
    | cons h1 h2 =>
      obtain ⟨as, x, bs, rfl, h3, h4, h5⟩ := h2.split
      exact ⟨_ :: as, x, bs, rfl, .cons h1 h3, h4, h5⟩

/-- The render tags of an instance that shows the values of a store (`tag_renders` for every such
    instance). -/
theorem tag_shown {env : Env V} {ns : List (Nd V)} {h : Hp V} {x : In V} (h1 : ShF O h env ns x)
    (h2 : Wf h) (h3 : Below h env)
    {E : Env V} {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)}
    {K : List (In V)} (hf : Frag h ns x E (pre ++ .render callee opt args :: post) K)
    {v : V} (hv : (eval O h.cells E callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i) :
    ∃ s before k after, h.snips[i]? = some s ∧ K = before ++ .blk (i + 1) [k] :: after ∧
      ShL O h E pre before ∧ ShL O h E post after ∧
      viewL K = viewL before ++ (view k ++ viewL after) ∧
      ShF O h (paramScope O E s.params args s.env) s.body k := by
  obtain ⟨h4, _⟩ := frag_shows h2 hf h1 h3
  obtain ⟨as, y, bs, rfl, h5, h6, h7⟩ := h4.split
  cases h6 with
  | @render _ _ _ _ i' s k h8 h9 =>
    obtain ⟨h10, v', h11, h12⟩ := target_some h8
    rw [hv] at h11; cases h11
    rw [hi] at h12; cases h12
    exact ⟨s, as, k, bs, h10, rfl, h5, h7, by simp [viewL_append', viewL, view], h9⟩
  | empty h8 =>
    obtain ⟨v', h11, h12, _⟩ := target_none h8
    rw [hv] at h11; cases h11
    rw [hi] at h12; cases h12

section
variable [DecidableEq V]

/-! ## The render tag -/

/-- **[render.renders], [snippet.render.body]**: in every fragment of every reachable instance, a render tag
    whose callee, any expression, evaluates to a snippet (now, with the present values of the state cells)
    shows an instance `k` of the body of this snippet, in the snippet scope of the arguments of the tag
    (sec-rendersnippet; `param_value` says what the parameters are). The DOM of `k` is at the position of
    the tag: after the DOM of the nodes before the tag, and before that of the nodes after it, with
    nothing added. `k` shows the present values itself (`ShF`). -/
theorem tag_renders {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {x : In V} {st : St V} (hr : Reach O env ns st0 x st)
    {E : Env V} {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)}
    {K : List (In V)} (hf : Frag st.toHp ns x E (pre ++ .render callee opt args :: post) K)
    {v : V} (hv : (eval O st.cells E callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i) :
    ∃ s before k after, st.snips[i]? = some s ∧ K = before ++ .blk (i + 1) [k] :: after ∧
      ShL O st.toHp E pre before ∧ ShL O st.toHp E post after ∧
      viewL K = viewL before ++ (view k ++ viewL after) ∧
      ShF O st.toHp (paramScope O E s.params args s.env) s.body k := by
  obtain ⟨h1, h2, h3⟩ := reach_shows hw0 hb0 hr
  exact tag_shown h1 h2 h3 hf hv hi

omit [DecidableEq V] in
/-- **[snippet.params.values]**: in the scope of a rendered snippet, the parameter number `i`, an
    identifier `x`, reads as what its argument evaluates to in the scope `E` of the render tag with the
    values `σ` that the state cells have at the time of the read; without an argument it reads as
    `undefined`. A parameter with a default value or a destructuring pattern reads as the evaluation of its
    expressions with this argument (`param_read`). -/
theorem param_value (σ : List V) (E : Env V) {x : String} {ps : List (Param V)} {args : List (Rd V V)}
    {clo : Env V} {i : Nat} (hp : ps[i]? = some (ident x)) (hn : x ∉ paramNames (ps.drop (i + 1))) :
    (∀ a, args[i]? = some a → envLook O σ (paramScope O E ps args clo) x = eval O σ E a) ∧
      (args.length ≤ i → envLook O σ (paramScope O E ps args clo) x = ([], .ok O.undef)) := by
  rw [ident_read O σ E hp hn]
  exact ⟨fun a ha => by rw [ha], fun h => by rw [List.getElem?_eq_none h]⟩

theorem uL_get (n : Nat) (h0 : Hp V) : ∀ {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)}
    {st st' : St V}, ShL O h0 env ns xs → Later h0 st.toHp → Wf st.toHp → Below st.toHp env →
    uL O n env ns xs st = .ok (xs', st') → ∀ {j : Nat} {nd : Nd V} {x : In V}, ns[j]? = some nd →
    xs[j]? = some x → ∃ m st1 st2 x', uN O m env nd x st1 = .ok (x', st2) ∧ xs'[j]? = some x' ∧
      Later h0 st1.toHp ∧ Wf st1.toHp ∧ Below st1.toHp env ∧ Ext st.toHp st1.toHp ∧ Ext st2.toHp st'.toHp := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp only [uL] at h; cases h
  | succ n ih =>
    intro env ns xs xs' st st' hs hl hw hb h j nd x hj hx
    cases hs with
    | nil => simp at hj
    | cons h1 h2 =>
      simp only [uL] at h
      obtain ⟨⟨y, st1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
      obtain ⟨⟨ys, st2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
      cases SvelteRender.E.pure_ok h
      obtain ⟨a1, a2, a3⟩ := (update_shows n h0).2.1 _ _ _ _ _ _ h1 hl hw hb h3
      cases j with
      | zero =>
        simp at hj hx; subst hj; subst hx
        exact ⟨n, st, st1, y, h3, rfl, hl, hw, hb, .refl _,
          ((update_shows n h0).1 _ _ _ _ _ _ h2 (hl.ext a2) a3 (hb.ext a2) h4).2.1⟩
      | succ j =>
        simp at hj hx
        obtain ⟨m, s1, s2, x', b1, b2, b3, b4, b5, b6, b7⟩ := ih h2 (hl.ext a2) a3 (hb.ext a2) h4 hj hx
        exact ⟨m, s1, s2, x', b1, by simpa using b2, b3, b4, b5, a2.trans b6, b7⟩

/-- **[render.args-reactive], [snippet.params.reactive]**: a flush after any changes of the state cells. The
    fragment `ns` with the scope `E` had the instances `K`, which showed the values of `h0`; its node number
    `j` is a render tag that showed the snippet `i` with the fragment `fr env own ks`. When the callee
    still evaluates to this snippet after the flush, the tag shows the same instance: the same scope (so
    the parameters are the same reactive reads), the same state cells, and the same DOM nodes and effects
    of the body; and this instance shows the present values of the arguments and of everything else that
    the body reads (`ShF` with the store after the flush). -/
theorem flush_in_place {n : Nat} {h0 : Hp V} {E : Env V} {ns : List (Nd V)} {K K' : List (In V)}
    {st st' : St V} (hs : ShL O h0 E ns K) (hl : Later h0 st.toHp) (hw : Wf st.toHp) (hb : Below st.toHp E)
    (hu : uL O n E ns K st = .ok (K', st')) {j : Nat} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)}
    (hj : ns[j]? = some (.render callee opt args)) {i : Nat} {env : Env V} {own : List Nat} {ks : List (In V)}
    (hk : K[j]? = some (.blk (i + 1) [.fr env own ks])) {v : V}
    (hv : (eval O st'.cells E callee).2 = .ok v) (hi : O.snip? v = some i) :
    ∃ s ks', st'.snips[i]? = some s ∧ K'[j]? = some (.blk (i + 1) [.fr env own ks']) ∧
      fixedL ks' = fixedL ks ∧
      ShF O st'.toHp (paramScope O E s.params args s.env) s.body (.fr env own ks') := by
  obtain ⟨m, st1, st2, x', h1, h2, h3, h4, h5, h6, h7⟩ := uL_get n h0 hs hl hw hb hu hj hk
  obtain ⟨a1, a2, a3⟩ := (update_shows m h0).2.1 _ _ _ _ _ _ (hs.get hj hk) h3 h4 h5 h1
  have a4 := a1.ext h7 a3 (h5.ext a2)
  cases m with
  | zero => simp only [uN] at h1; cases h1
  | succ m =>
    simp only [uN] at h1
    obtain ⟨r, h8, h1⟩ := SvelteRender.E.bind_ok h1
    have h9 := (a2.trans h7).target h5 h8
    cases r with
    | none =>
      obtain ⟨v', b1, b2, _⟩ := target_none h9
      rw [hv] at b1; cases b1
      rw [hi] at b2; cases b2
    | some r =>
      obtain ⟨i', s⟩ := r
      obtain ⟨b0, v', b1, b2⟩ := target_some h9
      rw [hv] at b1; cases b1
      rw [hi] at b2; cases b2
      cases m with
      | zero => simp only [uSlot] at h1; cases h1
      | succ m =>
        simp only [uSlot, ite_true] at h1
        obtain ⟨⟨k, st3⟩, h10, h1⟩ := SvelteRender.E.bind_ok h1
        cases SvelteRender.E.pure_ok h1
        cases m with
        | zero => simp only [uF] at h10; cases h10
        | succ m =>
          have h11 := h10
          simp only [uF] at h10
          obtain ⟨⟨ks', st4⟩, h12, h10⟩ := SvelteRender.E.bind_ok h10
          cases SvelteRender.E.pure_ok h10
          refine ⟨s, ks', b0, h2, (update_fixed m).1 _ _ _ _ _ _ h12, ?_⟩
          generalize hy : In.blk (i + 1) [In.fr env own ks'] = y at a4
          cases a4 with
          | render c1 c2 =>
            injection hy with c3 c4
            cases c4
            cases Nat.succ.inj c3
            rw [h9] at c1; cases c1
            exact c2
          | empty c1 => rw [h9] at c1; cases c1

end

/-! ## Scopes: closure, hoisting and recursion -/

/-- `E'` is a scope lexically inside the scope `E`, and `l` are the names declared between them: `E` itself;
    the scope of a fragment in it (`Opened`, with const tags, declaration tags and snippet blocks); the
    scope of an item of an each block in it; the scope of a rendered snippet whose block is in it (the
    snippet closes over the scope `E1`, wherever the render tag is). These are the scopes that `ShN` and
    `ShF` give to nested fragments. -/
inductive Within (O : Ops V) (h : Hp V) (E : Env V) : Env V → List String → Prop
  | refl : Within O h E E []
  | frag {E1 E2 : Env V} {l : List String} {ns : List (Nd V)} {own : List Nat} : Within O h E E1 l →
      Opened E1 ns E2 own h → Within O h E E2 (snipNames ns ++ declNames ns ++ l)
  | item {E1 E2 : Env V} {l : List String} {coll : Rd V V} {ctx : String} {idx : Option String} {n : Nat} :
      Within O h E E1 l → E2 ∈ itemEnvs O E1 coll ctx idx n → Within O h E E2 (ctx :: (idx.toList ++ l))
  | body {E1 : Env V} {l : List String} (tag : Env V) (ps : List (Param V)) (args : List (Rd V V)) :
      Within O h E E1 l → Within O h E (paramScope O tag ps args E1) (paramNames ps ++ l)

/-- **[snippet.scope.closure]**: a name that is not declared again in between reads, anywhere inside a
    scope `E`, and so in the body of every snippet whose block is in `E` and at any render tag of this
    snippet, as in `E` itself, with the values `σ` that the state cells have at the time of the read.
    `E` can be the scope of an instance script, of an item of an each block, or of a fragment with const
    tags. -/
theorem within_read {h : Hp V} {E E' : Env V} {l : List String} (hw : Within O h E E' l) {x : String}
    (hx : x ∉ l) (σ : List V) : envLook O σ E' x = envLook O σ E x := by
  induction hw with
  | refl => rfl
  | frag _ ho ih =>
    simp only [List.mem_append, not_or] at hx
    rw [outer_read O ho hx.1.1 hx.1.2, ih hx.2]
  | @item E1 E2 l coll ctx idx n _ hm ih =>
    simp only [List.mem_cons, List.mem_append, not_or] at hx
    rw [← ih hx.2.2]
    simp only [itemEnvs, List.mem_map] at hm
    obtain ⟨i, _, rfl⟩ := hm
    cases idx with
    | none => simp [envLook, Ne.symm hx.1]
    | some y =>
      simp only [Option.toList, List.mem_singleton] at hx
      simp [envLook, Ne.symm hx.1, Ne.symm hx.2.1]
  | body tag ps args _ ih =>
    simp only [List.mem_append, not_or] at hx
    rw [closure_read O σ tag ps args _ hx.1, ih hx.2]

/-- What a const tag, the context name and the index of an each block, and a state cell read as: the value
    at the time of the read, not the one when a snippet was created (snippet.scope.closure). -/
theorem binding_read (σ : List V) (env : Env V) (x : String) (e coll : Rd V V) (c : Nat) :
    (envLook O σ ((x, .thunk true e env) :: env) x).2 = (eval O σ env e).2 ∧
      envLook O σ ((x, .cell c) :: env) x = ([.ok ((σ[c]?).getD O.undef)], .ok ((σ[c]?).getD O.undef)) ∧
      ∀ (idx : Option String) (n i : Nat) (E : Env V), (itemEnvs O env coll x idx n)[i]? = some E →
        (envLook O σ E x).2 = (eval O σ env (nth O coll i)).2 := by
  refine ⟨by simp [envLook, bndVal, eval], by simp [envLook, bndVal], fun idx n i E h => ?_⟩
  simp only [itemEnvs, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨j, h1, rfl⟩ := h
  have : j = i := by
    rw [List.getElem?_eq_some_iff] at h1
    obtain ⟨h2, h3⟩ := h1
    simpa using h3.symm
  subst this
  simp [envLook, bndVal, eval]

section
variable [DecidableEq V]

/-- **[snippet.scope.hoisting]**: a fragment with the scope `E0`, somewhere in a reachable instance, has a
    snippet block `{#snippet x(ps)}b{/snippet}` at any position: before or after the render tag, which is in
    this fragment or in any scope `E` inside it that does not declare the name again. The render tag
    `{@render x(args)}` shows the body `b` of the block with the arguments, and the body closes over `E0`. -/
theorem renders_declared (hO : O.Lawful) {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {r : In V} {st : St V} (hr : Reach O env ns st0 r st)
    {env0 E0 : Env V} {N0 : List (Nd V)} {own0 : List Nat} (h0 : Opened env0 N0 E0 own0 st.toHp)
    (hn : (snipNames N0).Nodup) {x : String} {ps : List (Param V)} {b : List (Nd V)}
    (hx : .snippet x ps b ∈ N0) (hd : x ∉ declNames N0) {E : Env V} {l : List String}
    (hin : Within O st.toHp E0 E l) (hl : x ∉ l) {pre post : List (Nd V)} {opt : Bool}
    {args : List (Rd V V)} {K : List (In V)}
    (hf : Frag st.toHp ns r E (pre ++ .render (.read x .ret) opt args :: post) K) :
    ∃ i before k after, K = before ++ .blk (i + 1) [k] :: after ∧
      viewL K = viewL before ++ (view k ++ viewL after) ∧
      ShF O st.toHp (paramScope O E ps args E0) b k := by
  obtain ⟨i, h1, h2⟩ := snippet_read O h0 hn hx hd
  have hv : (eval O st.cells E (.read x .ret)).2 = .ok (O.ofSnip i) := by
    simp only [eval, Rd.run, within_read hin hl, h1]
  obtain ⟨s, as, k, bs, h3, h4, _, _, h5, h6⟩ := tag_renders hw0 hb0 hr hf hv (hO i)
  rw [h2] at h3; cases h3
  exact ⟨i, as, k, bs, h4, h5, h6⟩

/-- **[snippet.scope.recursion]**: the snippet blocks `x` and `y` are in one fragment, whose scope is `E0`;
    `x` and `y` can be the same block. In an instance of the body `by_` of `y`, wherever it is rendered
    (from `tag` with `args0`), a render tag `{@render x(args)}` at the top level of the body shows the body of
    `x`; when `x` is `y`, the snippet renders itself. The parameters and the declarations of the body do
    not declare the name `x` again. -/
theorem renders_itself (hO : O.Lawful) {env : Env V} {ns : List (Nd V)} {st0 : St V} (hw0 : Wf st0.toHp)
    (hb0 : Below st0.toHp env) {r : In V} {st : St V} (hr : Reach O env ns st0 r st)
    {env0 E0 : Env V} {N0 : List (Nd V)} {own0 : List Nat} (h0 : Opened env0 N0 E0 own0 st.toHp)
    (hn : (snipNames N0).Nodup) {x y : String} {ps py : List (Param V)} {b by_ : List (Nd V)}
    (hx : .snippet x ps b ∈ N0) (_hy : .snippet y py by_ ∈ N0) (hd : x ∉ declNames N0)
    {tag E : Env V} {args0 : List (Rd V V)} {own : List Nat}
    (ho : Opened (paramScope O tag py args0 E0) by_ E own st.toHp) (hp : x ∉ paramNames py)
    (hs : x ∉ snipNames by_) (hs' : x ∉ declNames by_) {pre post : List (Nd V)} {opt : Bool}
    {args : List (Rd V V)} {K : List (In V)} (hby : by_ = pre ++ .render (.read x .ret) opt args :: post)
    (hf : Frag st.toHp ns r E by_ K) :
    ∃ i before k after, K = before ++ .blk (i + 1) [k] :: after ∧
      viewL K = viewL before ++ (view k ++ viewL after) ∧
      ShF O st.toHp (paramScope O E ps args E0) b k := by
  refine renders_declared hO hw0 hb0 hr h0 hn hx hd (.frag (.body tag py args0 .refl) ho) ?_
    (hby ▸ hf)
  simp only [List.append_nil, List.mem_append, not_or]
  exact ⟨⟨hs, hs'⟩, hp⟩

/-! ## Separate instances -/

omit [DecidableEq V] in
theorem idsL_append : ∀ a b : List (In V), idsL (a ++ b) = idsL a ++ idsL b
  | [], _ => rfl
  | x :: a, b => by simp [idsL, idsL_append a b]
omit [DecidableEq V] in
theorem ownedL_append : ∀ a b : List (In V), ownedL (a ++ b) = ownedL a ++ ownedL b
  | [], _ => rfl
  | x :: a, b => by simp [ownedL, ownedL_append a b]

omit [DecidableEq V] in
theorem idsL_get {xs : List (In V)} {x : In V} (h : x ∈ xs) : (ids x).Sublist (idsL xs) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  rw [idsL_append]; simp only [idsL]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
omit [DecidableEq V] in
theorem ownedL_get {xs : List (In V)} {x : In V} (h : x ∈ xs) : (owned x).Sublist (ownedL xs) := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  rw [ownedL_append]; simp only [ownedL]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

omit [DecidableEq V] in
theorem frag_sub {h : Hp V} {ns N : List (Nd V)} {x : In V} {E : Env V} {K : List (In V)}
    (hf : Frag h ns x E N K) : (idsL K).Sublist (ids x) ∧ (ownedL K).Sublist (owned x) := by
  have single : ∀ {k : In V} {key : Nat}, ids (.blk key [k]) = ids k ∧ owned (.blk key [k]) = owned k := by
    intro k key; simp [ids, idsL, owned, ownedL]
  have fr : ∀ {env : Env V} {own : List Nat} {ks : List (In V)} {y : In V}, y ∈ ks →
      (ids y).Sublist (ids (.fr env own ks)) ∧ (owned y).Sublist (owned (.fr env own ks)) := fun hm =>
    ⟨idsL_get hm, (ownedL_get hm).trans (List.sublist_append_right _ _)⟩
  induction hf with
  | here => exact ⟨.refl _, List.sublist_append_right _ _⟩
  | el _ h2 _ ih =>
    obtain ⟨h3, h4⟩ := fr (List.mem_of_getElem? h2)
    refine ⟨ih.1.trans (.trans ?_ h3), ih.2.trans h4⟩
    rw [ids_el]; exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  | ifb _ h2 _ ih | render _ h2 _ _ ih =>
    obtain ⟨h3, h4⟩ := fr (List.mem_of_getElem? h2)
    rw [single.1] at h3; rw [single.2] at h4
    exact ⟨ih.1.trans h3, ih.2.trans h4⟩
  | each _ h2 hm _ ih =>
    obtain ⟨h3, h4⟩ := fr (List.mem_of_getElem? h2)
    exact ⟨ih.1.trans ((idsL_get hm).trans h3), ih.2.trans ((ownedL_get hm).trans h4)⟩

omit [DecidableEq V] in
theorem apart {f : In V → List Nat} {g : List (In V) → List Nat} (hg : ∀ x xs, g (x :: xs) = f x ++ g xs)
    (h0 : ∀ {x : In V} {xs : List (In V)}, x ∈ xs → (f x).Sublist (g xs)) : ∀ (xs : List (In V)) (i j : Nat)
    (x y : In V), (g xs).Nodup → i < j → xs[i]? = some x → xs[j]? = some y → ∀ c ∈ f x, c ∉ f y
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | z :: xs, 0, j + 1, x, y, hn, _, h1, h2 => by
    simp at h1 h2; subst h1
    rw [hg] at hn
    intro c hc hc'
    exact (List.nodup_append.mp hn).2.2 c hc c ((h0 (List.mem_of_getElem? h2)).subset hc') rfl
  | z :: xs, i + 1, j + 1, x, y, hn, hij, h1, h2 => by
    simp at h1 h2
    rw [hg] at hn
    exact apart hg h0 xs i j x y (List.nodup_append.mp hn).2.1 (by omega) h1 h2

/-- **[snippet.render.instances]**, separate DOM nodes, effects and state: in every fragment of every
    reachable instance, two different nodes, in particular two render tags, whatever snippets they show
    (the same one, or one whose body renders the other), have no DOM node, no effect and no state cell of a
    declaration tag in common. The first part says it for the whole instance: all of them are different. -/
theorem instances_separate {env : Env V} {ns : List (Nd V)} {st0 : St V} {r : In V} {st : St V}
    (hr : Reach O env ns st0 r st) :
    (ids r).Nodup ∧ (owned r).Nodup ∧ ∀ {E : Env V} {N : List (Nd V)} {K : List (In V)},
      Frag st.toHp ns r E N K → ∀ {i j : Nat} {x y : In V}, i ≠ j → K[i]? = some x → K[j]? = some y →
      (∀ c ∈ ids x, c ∉ ids y) ∧ ∀ c ∈ owned x, c ∉ owned y := by
  obtain ⟨h1, h2⟩ := reach_distinct hr
  refine ⟨h1.1, h2.1, fun hf i j x y hij hx hy => ?_⟩
  obtain ⟨h3, h4⟩ := frag_sub hf
  have h5 := h3.nodup h1.1
  have h6 := h4.nodup h2.1
  have a1 := apart (V := V) (f := ids) (g := idsL) (fun _ _ => rfl) idsL_get
  have a2 := apart (V := V) (f := owned) (g := ownedL) (fun _ _ => rfl) ownedL_get
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨a1 _ _ _ _ _ h5 h hx hy, a2 _ _ _ _ _ h6 h hx hy⟩
  · exact ⟨fun c hc hc' => a1 _ _ _ _ _ h5 h hy hx c hc' hc,
      fun c hc hc' => a2 _ _ _ _ _ h6 h hy hx c hc' hc⟩

end

end SvelteRender.Pkg10TemplateTags06
