/-
  Annex D.7 (SvelteSSR), package 10-template-tags-10: the requirements on raw snippets on the client, for every
  reachable instance (`Reach`) and every render tag in it, at any depth (`Frag`).

  * `raw_tag`, `raw_inserted`, `mounted_tag`, `flushed_tag` (snippet.raw.render); `raw_getters`, `effect_reads`,
    `effect_reruns`, `getter_effect` (snippet.raw.getters);
  * `raw_events`, `flush_each`, `silent`, `unmounted` (snippet.raw.setup, snippet.raw.teardown);
  * `raw_kept`, `raw_removed`, `render_once` (snippet.raw.not-reactive, snippet.raw.teardown);
  * `single_element` (snippet.raw.single-element).

  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg10TemplateTags10Shows

namespace SvelteSSR.Pkg10TemplateTags10

open SvelteRender (R Err)
open SvelteRender.Pkg10TemplateTags06 (Rd Sg Res Bnd Env Ops bndVal envLook eval Param paramScope itemEnvs lift
  lift_ok Code run_code look_code)
open SvelteStatic.Pkg00Front09 (rawInsert trim SingleElement raw_new)

set_option autoImplicit false

variable {V : Type} {O : Ops V} {P : Prog V} [DecidableEq V]

/-! ## snippet.raw.render -/

omit [DecidableEq V] in
/-- The render tags whose callee evaluates to a raw snippet, in an instance that shows the values `σ`. -/
theorem shown_raw {σ : List V} {Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop} {E : Env V}
    {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {K : List (In V)}
    (hs : ShL O P σ Q E (pre ++ .render callee opt args :: post) K) {v : V}
    (hv : (eval O σ E callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i) {fn : RawFn V}
    (hd : P.defs[i]? = some (.raw fn)) :
    ∃ before a r after, K = before ++ .tag a (i + 1) [.raw r] :: after ∧ ShL O P σ Q E pre before ∧
      ShL O P σ Q E post after ∧ viewL K = viewL before ++ (r.node.toList ++ viewL after) ∧ Q E a args fn r := by
  obtain ⟨as, x, bs, rfl, h1, h2, h3⟩ := hs.split
  have ht := target_of (O := O) (P := P) opt hv hi hd
  cases h2 with
  | empty h => rw [ht] at h; cases h
  | block h _ => rw [ht] at h; cases h
  | raw h h4 =>
    rw [ht] at h; cases h
    exact ⟨as, _, _, bs, rfl, h1, h3, by simp [viewL_append, viewL, view], h4⟩

/-- **[snippet.raw.render]**, the place: in every fragment of every reachable instance, a render tag whose
    callee, any expression, evaluates to a raw snippet shows a rendering `r` of it for the arguments of the tag
    (`RawS`). The DOM at the tag is the element of `r`, and nothing else: after the DOM of the nodes before the
    tag, and before that of the nodes after it. -/
theorem raw_tag {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (hr : Reach O P ns ds σ xs st) {E : Env V} {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool}
    {args : List (Rd V V)} {K : List (In V)}
    (hf : Frag P P.root ns xs E (pre ++ .render callee opt args :: post) K) {v : V}
    (hv : (eval O σ E callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i) {fn : RawFn V}
    (hd : P.defs[i]? = some (.raw fn)) :
    ∃ before a r after, K = before ++ .tag a (i + 1) [.raw r] :: after ∧
      viewL K = viewL before ++ (r.node.toList ++ viewL after) ∧ RawS O P (Is O σ) E a args fn r := by
  obtain ⟨b, a, r, c, h1, _, _, h4, h5⟩ := shown_raw (frag_shows hf (reach_shows hr)) hv hi hd
  exact ⟨b, a, r, c, h1, h4, h5⟩

omit [DecidableEq V] in
/-- **[snippet.raw.render]**, the element: the function was called with the getters of the arguments, and
    returned an object whose `render` returned a String `html`; the element is the first node that parsing the
    trimmed `html` gives, and since then only `setup` and its effects changed it. Without `setup` it is that
    node. -/
theorem raw_inserted {C : Env V → EffS V → Prop} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V}
    {r : RawIn V} (h : RawS O P C tag a args fn r) (hc : r.b.hyd = false) :
    ∃ σ obj html, (eval O σ (getterScope tag args P.root) (fn (getters args.length))).2 = .ok obj ∧
      (eval O σ (getterScope tag args P.root) obj.render).2 = .ok html ∧
      r.b.first = (parseHtml (trim html)).head? ∧
      (∃ l : List (Hn → Hn), r.node = r.b.first.map (fun x => l.foldl (fun y f => f y) x) ∧
        ∀ f ∈ l, Edit O r.b f) ∧
      (obj.setup = none → r.node = (parseHtml (trim html)).head?) := by
  obtain ⟨σ, srv, r0, h1, h2⟩ := h.made
  obtain ⟨obj, h3, h4, h5⟩ := h1.obj
  have hs : srv = none := by
    have := h1.hyd; rw [h2, hc] at this; cases srv <;> simp at this ⊢
  subst hs
  obtain ⟨_, html, h6, h7, _⟩ := h4
  rw [h1.env] at h3 h6
  rw [h2] at h7
  refine ⟨σ, obj, html, h3, h6, h7, h.node, fun hn => ?_⟩
  simp only [hn] at h5
  obtain ⟨l, h8, h9⟩ := h.node
  cases l with
  | nil => rw [h8, h7]; simp
  | cons f l =>
    obtain ⟨su, h10, _⟩ := h9 f (.head _)
    rw [← h2, h5.1] at h10; cases h10

/-- What a mount, or a hydration, renders: every rendered raw snippet is made in it, with the values that the
    state cells have. -/
theorem mounted_now {σ : List V} {n : Nat} {ns : List (Nd V)} {ds : Option (List Sv)} {i : Nat} {st : St V}
    {xs : List (In V)} (h : mountC O σ P n ns ds ⟨i, []⟩ = .ok (xs, st)) :
    ∀ r ∈ rawsL xs, ∃ r0, r0.b = r.b ∧ New O P σ ds.isSome r0 := by
  obtain ⟨xs1, st1, l, h1, h2, _⟩ := mountC_ok h
  obtain ⟨d, _, _, _, _, h5, _⟩ := ((mount_led σ _ n).1 _ _ _ _ _ _ rfl h1).each ⟨by simp, by simp⟩
  intro r hr
  have h3 : r.b ∈ (rawsL xs1).map (·.b) := (pL_ok h2).1 ▸ List.mem_map_of_mem hr
  obtain ⟨r0, h4, h6⟩ := List.mem_map.mp h3
  rcases h5 r0 h4 with h7 | ⟨_, h7, _⟩
  · cases h7
  · exact ⟨r0, h6, h7⟩

/-- What a flush renders: every rendered raw snippet was there before, or it is made in this flush with the
    present values of the state cells, and not hydrated. -/
theorem flushed_now {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)} {st st' : St V}
    {n : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P n ns xs st = .ok (xs', st')) :
    ∀ r ∈ rawsL xs', (∃ r0 ∈ rawsL xs, r0.b = r.b) ∨ ∃ r0, r0.b = r.b ∧ New O P σ false r0 := by
  obtain ⟨xs1, st1, l, h1, h2, _⟩ := flushC_ok h
  obtain ⟨d, _, _, _, _, h5, _⟩ := ((update_led σ n).1 _ _ _ _ _ _ h1).each (reach_inv hr).ids
  intro r hr
  have h3 : r.b ∈ (rawsL xs1).map (·.b) := (pL_ok h2).1 ▸ List.mem_map_of_mem hr
  obtain ⟨r0, h4, h6⟩ := List.mem_map.mp h3
  rcases h5 r0 h4 with h7 | ⟨_, h7, _⟩
  · exact .inl ⟨r0, h7, h6⟩
  · exact .inr ⟨r0, h6, h7⟩

/-- `r` was made by RenderRawSnippet with the values `σ` of the state cells for the arguments `args` of a render tag
    with the anchor `a` in the scope `tag`; `srv` is given when it was hydrated. -/
def MadeNow (O : Ops V) (P : Prog V) (σ : List V) (tag : Env V) (a : Nat) (args : List (Rd V V)) (fn : RawFn V)
    (r : RawIn V) : Prop := ∃ srv r0, Made O P σ tag a args fn srv r0 ∧ r0.b = r.b

/-- **[snippet.raw.render]**, the time, for a mount or a hydration: what a render tag shows was made for the
    arguments of this tag, in its scope, with the values that the state cells have; and it is hydrated exactly
    when the component is. -/
theorem mounted_tag {σ : List V} {m : Nat} {ns : List (Nd V)} {ds : Option (List Sv)} {j : Nat} {st : St V}
    {xs : List (In V)} (h : mountC O σ P m ns ds ⟨j, []⟩ = .ok (xs, st)) {E : Env V} {pre post : List (Nd V)}
    {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {K : List (In V)}
    (hf : Frag P P.root ns xs E (pre ++ .render callee opt args :: post) K) {v : V}
    (hv : (eval O σ E callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i) {fn : RawFn V}
    (hd : P.defs[i]? = some (.raw fn)) :
    ∃ before a r after, K = before ++ .tag a (i + 1) [.raw r] :: after ∧ MadeNow O P σ E a args fn r ∧
      r.b.hyd = ds.isSome := by
  obtain ⟨xs1, st1, l, h1, h2, _⟩ := mountC_ok h
  have h3 : ShL O P σ (MadeNow O P σ) P.root ns xs :=
    ((mount_shows σ (Q := MadeNow O P σ) (fun _ _ _ _ srv r h => ⟨srv, r, h, rfl⟩) m).1 _ _ _ _ _ _ h1).eff
      (fun _ _ _ _ _ _ _ _ h _ => h) h2
  have h4 : ∀ r ∈ rawsL xs, r.b.hyd = ds.isSome := fun r hr => by
    obtain ⟨r0, h5, h6, _⟩ := mounted_now h r hr
    rw [← h5]; exact h6
  obtain ⟨b, a, r, c, k1, _, _, _, k2, k3⟩ := shown_raw (frag_shows hf (h3.all.2 h4)) hv hi hd
  exact ⟨b, a, r, c, k1, k2, k3⟩

/-- **[snippet.raw.render]**, the time, for a flush: what a render tag shows was there before the flush, or it was
    made in the flush, not hydrated, for the arguments of this tag, in its scope, with the present values of the
    state cells. -/
theorem flushed_tag {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)} {st st' : St V}
    {m : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P m ns xs st = .ok (xs', st')) {E : Env V}
    {pre post : List (Nd V)} {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {K : List (In V)}
    (hf : Frag P P.root ns xs' E (pre ++ .render callee opt args :: post) K) {v : V}
    (hv : (eval O σ E callee).2 = .ok v) {i : Nat} (hi : O.snip? v = some i) {fn : RawFn V}
    (hd : P.defs[i]? = some (.raw fn)) :
    ∃ before a r after, K = before ++ .tag a (i + 1) [.raw r] :: after ∧
      ((∃ r0 ∈ rawsL xs, r0.b = r.b) ∨ (r.b.hyd = false ∧ MadeNow O P σ E a args fn r)) := by
  obtain ⟨xs1, st1, l, h1, h2, _⟩ := flushC_ok h
  let Q : Env V → Nat → List (Rd V V) → RawFn V → RawIn V → Prop :=
    fun tag a args fn r => (∃ r0 ∈ rawsL xs, r0.b = r.b) ∨ MadeNow O P σ tag a args fn r
  have h0 : ShL O P σ0 Q P.root ns xs :=
    ((reach_shows hr).all (W := fun r => r ∈ rawsL xs)).2 (fun _ h => h) |>.imp fun _ _ _ _ r h => .inl ⟨r, h.2, rfl⟩
  have h3 : ShL O P σ Q P.root ns xs' :=
    ((update_shows σ0 σ (Q := Q) (fun _ _ _ _ srv r h => .inr ⟨srv, r, h, rfl⟩) m).1 _ _ _ _ _ _ h0 h1).eff
      (fun _ _ _ _ _ _ _ _ h _ => h) h2
  have h4 : ∀ r ∈ rawsL xs', (∃ r0 ∈ rawsL xs, r0.b = r.b) ∨ r.b.hyd = false := fun r hm =>
    (flushed_now hr h r hm).imp id fun ⟨r0, h5, h6, _⟩ => by rw [← h5]; exact h6
  obtain ⟨b, a, r, c, k1, _, _, _, k2, k3⟩ := shown_raw (frag_shows hf (h3.all.2 h4)) hv hi hd
  refine ⟨b, a, r, c, k1, ?_⟩
  rcases k2 with k2 | k2
  · exact .inl k2
  · exact k3.imp id fun k3 => ⟨k3, k2⟩

/-! ## snippet.raw.getters -/

omit [DecidableEq V] in
/-- **[snippet.raw.getters]**: the function received exactly one getter for each argument of the render tag, so
    none for a parameter without an argument; and a call of the getter number `i`, by the function, by `render`,
    by `setup` or by an effect, whatever the values `σ` of the state cells are at that time, reads and yields
    what the argument number `i` reads and yields in the scope of the render tag with these values. -/
theorem raw_getters {C : Env V → EffS V → Prop} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V}
    {r : RawIn V} (h : RawS O P C tag a args fn r) :
    r.b.n = args.length ∧
    (∃ σ obj, (eval O σ r.b.env (fn (getters args.length))).2 = .ok obj) ∧
    (getters (V := V) args.length).length = args.length ∧
    ∀ (i : Nat) (a g : Rd V V), args[i]? = some a → (getters args.length)[i]? = some g →
      ∀ σ, eval O σ r.b.env g = eval O σ tag a := by
  obtain ⟨σ, srv, r0, h1, h2⟩ := h.made
  obtain ⟨obj, h3, _⟩ := h1.obj
  rw [h2] at h3
  refine ⟨h2 ▸ h1.n, ⟨σ, obj, h3⟩, getters_length _, fun i a g ha hg σ => ?_⟩
  rw [← h2, h1.env]
  exact getter_read σ tag P.root ha hg

omit [DecidableEq V] in
theorem run_bind {α β : Type} (ρ : String → Res V V) (f : α → Rd V β) : ∀ e : Rd V α,
    (e.bind f).run ρ = match e.run ρ with
      | (t, .ok x) => (t ++ ((f x).run ρ).1, ((f x).run ρ).2)
      | (t, .error v) => (t, .error v)
  | .ret a => by simp [Rd.bind, Rd.run]
  | .err a => by simp [Rd.bind, Rd.run]
  | .read x k => by
    simp only [Rd.bind, Rd.run]
    cases hx : ρ x with
    | mk t r =>
      cases r with
      | error e => rfl
      | ok v =>
        simp only
        rw [run_bind ρ f (k v)]
        cases (k v).run ρ with
        | mk t' r' => cases r' <;> simp

omit [DecidableEq V] in
/-- The reads of a computation come before those of what follows it. -/
theorem run_prefix {α β : Type} (ρ : String → Res V V) (f : α → Rd V β) (e : Rd V α) :
    ∃ s, ((e.bind f).run ρ).1 = (e.run ρ).1 ++ s := by
  rw [run_bind]
  obtain ⟨t, v | v⟩ := e.run ρ
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

omit [DecidableEq V] in
/-- **[snippet.raw.getters]**, the dependency: an effect that evaluates something (`pre`), then calls the getter
    `g` of the argument `a`, and goes on in any way (`k`), depends on the argument: when what the argument reads
    changes from the values `σ0` to the values `σ`, what the effect reads changes. -/
theorem effect_reads {tag root : Env V} {args : List (Rd V V)} {i : Nat} {a g : Rd V V}
    (ha : args[i]? = some a) (hg : (getters args.length)[i]? = some g) {α β : Type} (pre : Rd V α)
    (k : α → V → Rd V β) {σ0 σ : List V} {x : α} (hp : (eval O σ0 (getterScope tag args root) pre).2 = .ok x)
    (hc : (eval O σ tag a).1 ≠ (eval O σ0 tag a).1) :
    (eval O σ (getterScope tag args root) (pre.bind fun x => g.bind (k x))).1 ≠
      (eval O σ0 (getterScope tag args root) (pre.bind fun x => g.bind (k x))).1 := by
  intro he
  apply hc
  have g1 := getter_read (O := O) σ tag root ha hg
  have g0 := getter_read (O := O) σ0 tag root ha hg
  simp only [eval] at he hp g1 g0 ⊢
  rw [run_bind, run_bind] at he
  have c1 := run_code (look_code (O := O) σ σ0 (getterScope tag args root)) pre
  generalize Rd.run (envLook O σ0 (getterScope tag args root)) pre = p0 at he hp c1
  generalize Rd.run (envLook O σ (getterScope tag args root)) pre = p1 at he c1
  obtain ⟨t0, r0⟩ := p0
  simp only at hp; subst hp
  obtain ⟨t1, r1⟩ := p1
  have c2 := run_code (look_code (O := O) σ σ0 (getterScope tag args root)) g
  rw [g1, g0] at c2
  cases r1 with
  | error e =>
    simp only at he
    obtain ⟨h1, _⟩ := c1 [] _ (by simpa using he)
    cases h1
  | ok y =>
    simp only at he
    obtain ⟨h1, h2⟩ := c1 _ _ he
    cases h1
    obtain ⟨s1, e1⟩ := run_prefix (envLook O σ (getterScope tag args root)) (k x) g
    obtain ⟨s0, e0⟩ := run_prefix (envLook O σ0 (getterScope tag args root)) (k x) g
    rw [e1, e0, g1, g0] at h2
    exact congrArg Prod.fst (c2 _ _ h2).1

/-! ## What a flush does to a rendered raw snippet -/

omit [DecidableEq V] in
theorem about_mono {i : Nat} {l : List (Ev V)} {rs : List (RawIn V)}
    (h : ∀ x ∈ l, x.life = false ∧ ∃ r ∈ rs, x.id = r.b.id) (hi : i ∉ rs.map (·.b.id)) : about i l = [] :=
  about_none fun e he heq => by
    obtain ⟨_, r, hr, h1⟩ := h e he
    exact hi (heq ▸ h1 ▸ List.mem_map_of_mem hr)

mutual
theorem pN_about {σ : List V} : ∀ {x x' : In V} {l : List (Ev V)}, pN O σ x = .ok (x', l) →
    ((raws x).map (·.b.id)).Nodup → ∀ r ∈ raws x, ∃ r' ∈ raws x', r'.b = r.b ∧
      runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (r'.effs, r'.node, about r.b.id l)
  | .text _ _, _, _, h, _ => by simp [raws]
  | .el _ _ _ _ ks, _, _, h, hn | .blk _ ks, _, _, h, hn | .tag _ _ ks, _, _, h, hn | .fr _ ks, _, _, h, hn => by
    simp only [pN] at h
    obtain ⟨⟨ks', l'⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    exact pL_about h1 hn
  | .raw r, _, _, h, _ => by
    simp only [pN] at h
    obtain ⟨⟨es, node, l'⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    intro r1 hr
    simp only [raws, List.mem_singleton] at hr
    subst hr
    refine ⟨⟨r1.b, node, es⟩, by simp only [raws, List.mem_singleton], rfl, ?_⟩
    rw [about_all fun x hx => (runEffs_ok h1 x hx).1]; exact h1
theorem pL_about {σ : List V} : ∀ {xs xs' : List (In V)} {l : List (Ev V)}, pL O σ xs = .ok (xs', l) →
    ((rawsL xs).map (·.b.id)).Nodup → ∀ r ∈ rawsL xs, ∃ r' ∈ rawsL xs', r'.b = r.b ∧
      runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (r'.effs, r'.node, about r.b.id l)
  | [], _, _, h, _ => by simp [rawsL]
  | x :: xs, _, _, h, hn => by
    simp only [pL] at h
    obtain ⟨⟨x1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨xs1, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    simp only [rawsL, List.map_append] at hn
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
    intro r hr
    simp only [rawsL, List.mem_append] at hr ⊢
    rcases hr with hr | hr
    · obtain ⟨r', a1, a2, a3⟩ := pN_about h1 n1 r hr
      refine ⟨r', .inl a1, a2, ?_⟩
      rw [about_append, about_mono (pL_ok h2).2 fun hm => n3 _ (List.mem_map_of_mem hr) _ hm rfl, List.append_nil]
      exact a3
    · obtain ⟨r', a1, a2, a3⟩ := pL_about h2 n2 r hr
      refine ⟨r', .inr a1, a2, ?_⟩
      rw [about_append, about_mono (pN_ok h1).2 fun hm => n3 _ hm _ (List.mem_map_of_mem hr) rfl, List.nil_append]
      exact a3
end

/-- **[snippet.raw.teardown], [snippet.raw.setup], [snippet.raw.not-reactive]**: a flush of a reachable instance,
    for any new values `σ` of the state cells. For a raw snippet `r` that was rendered before:

    * it is destroyed, and then the events about it are exactly the teardown functions of its effects, and the
      one that `setup` returned (`deaths`);
    * or it is still rendered, with the same creation `r.b`, and only its effects ran (`runEffs`). -/
theorem flush_each {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)} {st st' : St V}
    {n : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P n ns xs st = .ok (xs', st')) :
    ∃ d, st'.log = st.log ++ d ∧ ∀ r ∈ rawsL xs,
      (r.b.id ∉ (rawsL xs').map (·.b.id) ∧ about r.b.id d = halts r.b.id 0 r.effs ++ stopOf r.b) ∨
      ∃ r' ∈ rawsL xs', r'.b = r.b ∧
        runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (r'.effs, r'.node, about r.b.id d) := by
  obtain ⟨xs1, st1, l, h1, h2, rfl⟩ := flushC_ok h
  obtain ⟨d, a1, _, a3, a4, _, _⟩ := ((update_led σ n).1 _ _ _ _ _ _ h1).each (reach_inv hr).ids
  refine ⟨d ++ l, by simp [a1], fun r hr => ?_⟩
  have hids : (rawsL xs').map (·.b.id) = (rawsL xs1).map (·.b.id) := by
    have := congrArg (List.map Born.id) (pL_ok h2).1; simpa [Function.comp_def] using this
  rw [about_append]
  rcases a4 r hr with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · right
    obtain ⟨r', c1, c2, c3⟩ := pL_about h2 a3.1 r b1
    exact ⟨r', c1, c2, by rw [b2, List.nil_append]; exact c3⟩
  · exact .inl ⟨by rw [hids]; exact b1, by rw [b2, about_mono (pL_ok h2).2 b1, List.append_nil]; rfl⟩

omit [DecidableEq V] in
/-- The teardown functions that the destruction calls: that of the effect number `k` when its last run
    returned one (snippet.raw.setup: the effects that `setup` creates are destroyed with the rendered snippet). -/
theorem halts_mem {id : Nat} : ∀ {es : List (EffS V)} {k0 k : Nat} {v : V},
    .halt id k v ∈ halts id k0 es ↔ ∃ j e t w, k = k0 + j ∧ es[j]? = some (e, some (t, w)) ∧ w.stop = some v
  | [], _, _, _ => by simp [halts]
  | (e, s) :: es, k0, k, v => by
    simp only [halts, List.mem_append, halts_mem (es := es)]
    constructor
    · rintro (h | ⟨j, e', t, w, rfl, h1, h2⟩)
      · split at h
        · rename_i t say edit v'
          simp only [List.mem_singleton, Ev.halt.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, e, t, _, rfl, rfl, rfl⟩
        · simp at h
      · exact ⟨j + 1, e', t, w, by omega, by simpa using h1, h2⟩
    · rintro ⟨j, e', t, w, rfl, h1, h2⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨say, edit, stop⟩ := w
        simp only at h2; subst h2
        left; simp
      | succ j => exact .inr ⟨j, e', t, w, by omega, by simpa using h1, h2⟩

/-- The events about the effects of a rendered raw snippet are numbered. -/
theorem runEffs_from {σ : List V} {id : Nat} {env : Env V} : ∀ {es es' : List (EffS V)} {k k1 : Nat}
    {node node' : Option Hn} {l : List (Ev V)} {v : V}, runEffs O σ id env k node es = .ok (es', node', l) →
    .run id k1 v ∈ l → k ≤ k1
  | [], _, _, _, _, _, _, _, h, hm => by simp only [runEffs] at h; cases h; simp at hm
  | (e, s) :: es, _, k, k1, node, _, _, v, h, hm => by
    simp only [runEffs] at h
    obtain ⟨⟨e1, node1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨es1, node2, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    rcases List.mem_append.mp hm with hm | hm
    · cases s with
      | none =>
        simp only [runEff] at h1
        obtain ⟨o, _, h1⟩ := SvelteRender.E.bind_ok h1
        cases SvelteRender.E.pure_ok h1
        simp at hm; omega
      | some s =>
        simp only [runEff] at h1
        split at h1
        · cases h1; simp at hm
        · obtain ⟨o, _, h1⟩ := SvelteRender.E.bind_ok h1
          cases SvelteRender.E.pure_ok h1
          cases hs : s.2.stop <;> simp [hs] at hm <;> omega
    · have := runEffs_from h2 hm; omega

/-- The effect number `j` runs exactly when what it reads has changed. -/
theorem runEffs_run {σ : List V} {id : Nat} {env : Env V} : ∀ {es es' : List (EffS V)} {k j : Nat}
    {node node' : Option Hn} {l : List (Ev V)} {e : Rd V (Op V)} {t : List (Sg V)} {w : Op V},
    runEffs O σ id env k node es = .ok (es', node', l) → es[j]? = some (e, some (t, w)) →
    ((∃ v, .run id (k + j) v ∈ l) ↔ (eval O σ env e).1 ≠ t)
  | [], _, _, _, _, _, _, _, _, _, _, hj => by simp at hj
  | (e0, s) :: es, _, k, j, node, _, _, e, t, w, h, hj => by
    simp only [runEffs] at h
    obtain ⟨⟨e1, node1, l1⟩, h1, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨es1, node2, l2⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have h3 : ∀ v, .run id (k + 0) v ∉ l2 := fun v hm => by have := runEffs_from h2 hm; omega
      simp only [List.mem_append, h3, or_false]
      simp only [runEff] at h1
      split at h1
      · rename_i ht; cases h1; simp [ht]
      · rename_i ht
        obtain ⟨o, _, h1⟩ := SvelteRender.E.bind_ok h1
        cases SvelteRender.E.pure_ok h1
        exact ⟨fun _ => ht, fun _ => ⟨o.say, by simp⟩⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have h3 : ∀ v, .run id (k + (j + 1)) v ∉ l1 := fun v hm => by
        cases s with
        | none =>
          simp only [runEff] at h1
          obtain ⟨o, _, h1⟩ := SvelteRender.E.bind_ok h1
          cases SvelteRender.E.pure_ok h1
          simp at hm
        | some s =>
          simp only [runEff] at h1
          split at h1
          · cases h1; simp at hm
          · obtain ⟨o, _, h1⟩ := SvelteRender.E.bind_ok h1
            cases SvelteRender.E.pure_ok h1
            cases hs : s.2.stop <;> simp [hs] at hm
      simp only [List.mem_append, h3, false_or]
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact runEffs_run h2 hj

/-- **[snippet.raw.getters]**, effects: in a flush, the effect number `k` that `setup` created, with the body `e`,
    of any raw snippet that stays rendered, runs exactly when the reads of `e` yield something else with the new
    values than with the values of the last flush. (That it shows the present values afterwards is `raw_tag`.) -/
theorem effect_reruns {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)}
    {st st' : St V} {n : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P n ns xs st = .ok (xs', st')) :
    ∃ d, st'.log = st.log ++ d ∧ ∀ r ∈ rawsL xs, r.b.id ∈ (rawsL xs').map (·.b.id) → ∀ k e,
      (r.effs.map (·.1))[k]? = some e →
      ((∃ v, .run r.b.id k v ∈ d) ↔ (eval O σ r.b.env e).1 ≠ (eval O σ0 r.b.env e).1) := by
  obtain ⟨d, h1, h2⟩ := flush_each hr h
  refine ⟨d, h1, fun r hr' hm k e hk => ?_⟩
  obtain ⟨tag, a, args, fn, hs⟩ := (reach_shows hr).all (W := fun _ => True).1 r hr'
  rw [List.getElem?_map] at hk
  obtain ⟨⟨e', s⟩, hk2, he⟩ := Option.map_eq_some_iff.mp hk
  simp only at he; subst he
  obtain ⟨o, hs, _⟩ := hs.state _ (List.mem_of_getElem? hk2)
  simp only at hs; subst hs
  rcases h2 r hr' with ⟨h3, _⟩ | ⟨r', _, _, h4⟩
  · exact absurd hm h3
  · have h5 := runEffs_run h4 hk2
    rw [Nat.zero_add] at h5
    rw [← h5]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, List.mem_filter.mpr ⟨hv, by simp [Ev.id]⟩⟩,
      fun ⟨v, hv⟩ => ⟨v, (List.mem_filter.mp hv).1⟩⟩

/-- **[snippet.raw.getters]**, the dependency in a run: an effect of `setup` that evaluates something (`pre`), then
    calls the getter `g` of the argument number `i` of the render tag, and goes on in any way (`f`), runs again in
    every flush in which what the argument reads changes, while the raw snippet stays rendered. -/
theorem getter_effect {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)}
    {st st' : St V} {n : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P n ns xs st = .ok (xs', st')) :
    ∃ d, st'.log = st.log ++ d ∧ ∀ (tag : Env V) (a0 : Nat) (args : List (Rd V V)) (fn : RawFn V) (r : RawIn V),
      r ∈ rawsL xs → RawS O P (Is O σ0) tag a0 args fn r → r.b.id ∈ (rawsL xs').map (·.b.id) →
      ∀ (k i : Nat) (a g : Rd V V) (α : Type) (pre : Rd V α) (f : α → V → Rd V (Op V)),
        args[i]? = some a → (getters args.length)[i]? = some g →
        (r.effs.map (·.1))[k]? = some (pre.bind fun x => g.bind (f x)) →
        (eval O σ tag a).1 ≠ (eval O σ0 tag a).1 → ∃ v, .run r.b.id k v ∈ d := by
  obtain ⟨d, h1, h2⟩ := effect_reruns hr h
  refine ⟨d, h1, fun tag a0 args fn r hm hs hk k i a g α pre f ha hg he hc => (h2 r hm hk k _ he).mpr ?_⟩
  rw [List.getElem?_map] at he
  obtain ⟨⟨e', s⟩, he2, he'⟩ := Option.map_eq_some_iff.mp he
  simp only at he'; subst he'
  obtain ⟨o, _, ho⟩ := hs.state _ (List.mem_of_getElem? he2)
  obtain ⟨_, _, r0, h3, h4⟩ := hs.made
  have henv : r.b.env = getterScope tag args P.root := by rw [← h4]; exact h3.env
  rw [henv] at ho ⊢
  have hp : ∃ x, (eval O σ0 (getterScope tag args P.root) pre).2 = .ok x := by
    simp only [eval] at ho ⊢
    rw [run_bind] at ho
    generalize Rd.run (envLook O σ0 (getterScope tag args P.root)) pre = p at ho ⊢
    obtain ⟨t, x | x⟩ := p
    · cases ho
    · exact ⟨x, rfl⟩
  obtain ⟨x, hp⟩ := hp
  exact effect_reads ha hg pre f hp hc

/-! ## snippet.raw.setup -/

/-- **[snippet.raw.setup], [snippet.raw.not-reactive]**, the events: in the whole run so far, the events about a
    rendered raw snippet that was not hydrated and whose HTML has a node `x`, besides those of its effects, are
    exactly, in this order: one call of the function with one getter per argument, one call of `render`, the
    warning if there is one, the insertion of the element before the anchor `a` of the render tag, and, when the
    object has a `setup`, one call of `setup` with the element, which is in the tree before the anchor. The
    element has the content `x`: nothing has changed it before. -/
theorem raw_events {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (hr : Reach O P ns ds σ xs st) {r : RawIn V} (hm : r ∈ rawsL xs) (hc : r.b.hyd = false) {x : Hn}
    (hx : r.b.first = some x) :
    lifeOf r.b.id st.log = .call r.b.id r.b.n :: .render r.b.id ::
      ((if r.b.warned then [.warn r.b.id] else []) ++ .insert r.b.id r.b.anchor ::
        (match r.b.su with
          | some su => [.setup r.b.id ⟨r.b.el, some x, some r.b.anchor⟩ su.say]
          | none => [])) := by
  rw [(reach_inv hr).alive r hm]
  unfold births
  cases r.b.su <;> simp [hc, hx]

omit [DecidableEq V] in
/-- **[snippet.raw.setup]**, when: `setup` is called exactly when the object has one that is neither `undefined` nor
    `null`, with the element; and the effects of the rendered raw snippet are those that this call created. -/
theorem raw_setup {C : Env V → EffS V → Prop} {tag : Env V} {a : Nat} {args : List (Rd V V)} {fn : RawFn V}
    {r : RawIn V} (h : RawS O P C tag a args fn r) : r.b.anchor = a ∧
    ∃ σ obj, (eval O σ r.b.env (fn (getters args.length))).2 = .ok obj ∧
      (r.b.su = none ↔ obj.setup = none) ∧
      (∀ f, obj.setup = some f → ∃ su, r.b.su = some su ∧ (eval O σ r.b.env (f ⟨r.b.el, r.b.first,
        if r.b.hyd || r.b.first.isSome then some r.b.anchor else none⟩)).2 = .ok su ∧
        r.effs.map (·.1) = su.effs) := by
  obtain ⟨σ, srv, r0, h1, h2⟩ := h.made
  obtain ⟨obj, h3, _, h5⟩ := h1.obj
  rw [← h2]
  refine ⟨h1.anchor, σ, obj, h3, ?_, fun f hf => ?_⟩
  · cases hs : obj.setup with
    | none => simp only [hs] at h5; simp [h5.1]
    | some f => simp only [hs] at h5; obtain ⟨su, h6, _⟩ := h5; simp [h6]
  · simp only [hf] at h5
    obtain ⟨su, h6, h7, _⟩ := h5
    refine ⟨su, h6, h7, ?_⟩
    rw [h.effs, ← h2, h6]

/-! ## snippet.raw.teardown -/

/-- **[snippet.raw.teardown]**, over a run: a raw snippet that was rendered and is not any more, number `i`: the
    events about it, besides those of its effects, are those of its creation, and then exactly one call of the
    teardown function when `setup` returned a function (`stopOf`). While it is rendered, there is no such call
    (`raw_events`). -/
theorem torn_down {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (hr : Reach O P ns ds σ xs st) {i : Nat} (hi : i ∉ (rawsL xs).map (·.b.id)) (hs : about i st.log ≠ []) :
    ∃ b : Born V, b.id = i ∧ lifeOf i st.log = births b ++
      (match b.su with | some su => (match su.stop with | some v => [.stop i v] | none => []) | none => []) := by
  rcases (reach_inv hr).gone i hi with h | ⟨b, h1, h2⟩
  · exact absurd h hs
  · refine ⟨b, h1, ?_⟩
    rw [h2]; subst h1
    unfold stopOf
    cases b.su with
    | none => rfl
    | some su => obtain ⟨_, _, _, _ | v⟩ := su <;> rfl

/-- **[snippet.raw.teardown]**, the unmount: when the component is unmounted after any run, the events about every raw
    snippet that is rendered are exactly the teardown functions of its effects and the one that `setup` returned;
    and then, for every raw snippet that the whole run rendered, whenever it was destroyed, the events besides those
    of its effects are its creation and exactly one call of the function that `setup` returned, if any. -/
theorem unmounted {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (hr : Reach O P ns ds σ xs st) :
    (∃ d, (unmountC xs st).log = st.log ++ d ∧
      (∀ r ∈ rawsL xs, about r.b.id d = halts r.b.id 0 r.effs ++ stopOf r.b) ∧
      ∀ i, i ∉ (rawsL xs).map (·.b.id) → about i d = []) ∧
    ∀ i, about i (unmountC xs st).log ≠ [] → ∃ b : Born V, b.id = i ∧
      lifeOf i (unmountC xs st).log = births b ++
        (match b.su with | some su => (match su.stop with | some v => [.stop i v] | none => []) | none => []) := by
  have hl := Led.destroy (B := fun _ => True) st xs
  have hi := reach_inv hr
  constructor
  · obtain ⟨d, h1, _, _, h2, _, h3⟩ := hl.each hi.ids
    refine ⟨d, h1, fun r hm => ?_, fun i hn => h3 i hn (by simp)⟩
    rcases h2 r hm with ⟨h, _⟩ | ⟨_, h⟩
    · cases h
    · exact h
  · intro i hs
    rcases (Led.inv (xs' := []) hl hi).gone i (by simp [rawsL]) with h | ⟨b, h1, h2⟩
    · exact absurd h hs
    · refine ⟨b, h1, ?_⟩
      rw [show (unmountC xs st).log = (st.destroy xs).log from rfl, h2]; subst h1
      unfold stopOf
      cases b.su with
      | none => rfl
      | some su => obtain ⟨_, _, _, _ | v⟩ := su <;> rfl

theorem steps_reach {ns : List (Nd V)} {ds : Option (List Sv)} {σ σ' : List V} {xs xs' : List (In V)} {st st' : St V}
    (hr : Reach O P ns ds σ xs st) (h : Steps O P ns σ xs st σ' xs' st') : Reach O P ns ds σ' xs' st' := by
  induction h with
  | refl => exact hr
  | flush _ h ih => exact .flush (ih hr) h

/-- **[snippet.raw.setup]**, effects are destroyed with the rendered snippet: once the raw snippet number `i`, which
    was rendered, is not in the instance any more, nothing about it happens in any further run: no effect that its
    `setup` created runs, no teardown function is called again, and it does not come back. -/
theorem silent {ns : List (Nd V)} {ds : Option (List Sv)} {σ σ' : List V} {xs xs' : List (In V)} {st st' : St V}
    (hr : Reach O P ns ds σ xs st) (h : Steps O P ns σ xs st σ' xs' st') {i : Nat} (hi : i < st.next)
    (hn : i ∉ (rawsL xs).map (·.b.id)) :
    about i st'.log = about i st.log ∧ i ∉ (rawsL xs').map (·.b.id) ∧ i < st'.next := by
  induction h with
  | refl => exact ⟨rfl, hn, hi⟩
  | @flush _ _ _ xs1 xs3 _ st1 _ n h0 h ih =>
    obtain ⟨a1, a2, a3⟩ := ih hr hi hn
    obtain ⟨xs2, st2, l, h1, h2, rfl⟩ := flushC_ok h
    obtain ⟨d, b1, b2, _, _, b5, b6⟩ :=
      ((update_led _ n).1 _ _ _ _ _ _ h1).each (reach_inv (steps_reach hr h0)).ids
    have hids : (rawsL xs3).map (·.b.id) = (rawsL xs2).map (·.b.id) := by
      have := congrArg (List.map Born.id) (pL_ok h2).1; simpa [Function.comp_def] using this
    have hn2 : i ∉ (rawsL xs2).map (·.b.id) := fun hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      rcases b5 r hr with h | ⟨h, _⟩
      · exact a2 (List.mem_map_of_mem h)
      · omega
    refine ⟨?_, by rw [hids]; exact hn2, Nat.lt_of_lt_of_le a3 b2⟩
    simp only [b1, about_append]
    rw [b6 i a2 hn2, about_mono (pL_ok h2).2 hn2, List.append_nil, List.append_nil]
    exact a1

/-! ## snippet.raw.not-reactive -/

/-- **[snippet.raw.not-reactive]**: in the whole run, whatever flushes there were, the function and `render` are
    called at most once for a rendered raw snippet: exactly once when it is not hydrated. -/
theorem render_once {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (hr : Reach O P ns ds σ xs st) {r : RawIn V} (hm : r ∈ rawsL xs) :
    ((lifeOf r.b.id st.log).filter fun e => match e with | .call _ _ => true | _ => false).length = 1 ∧
    ((lifeOf r.b.id st.log).filter fun e => match e with | .render _ => true | _ => false).length =
      (if r.b.hyd then 0 else 1) := by
  rw [(reach_inv hr).alive r hm]
  unfold births
  cases r.b.su <;> cases r.b.hyd <;> cases r.b.warned <;> cases r.b.first <;> exact ⟨rfl, rfl⟩

/-- A fragment of an instance before and after a flush, in the same place: the blocks around it show the same
    branches, items and snippets. `K` was the instance of `N` in the scope `E`, and `K'` is what is there now. -/
inductive Flushed (P : Prog V) : Env V → List (Nd V) → List (In V) → List (In V) →
    Env V → List (Nd V) → List (In V) → List (In V) → Prop
  | here {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)} : Flushed P env ns xs xs' env ns xs xs'
  | el {env e0 e1 E : Env V} {ns N kids : List (Nd V)} {xs xs' ks ks' K K' : List (In V)} {j id id' : Nat}
      {tag t0 t1 : String} {acts a0 a1 : List (String × Rd V V)} : ns[j]? = some (.el tag acts kids) →
      xs[j]? = some (.el id t0 e0 a0 ks) → xs'[j]? = some (.el id' t1 e1 a1 ks') →
      Flushed P env kids ks ks' E N K K' → Flushed P env ns xs xs' E N K K'
  | ifb {env e e' E : Env V} {ns N c a : List (Nd V)} {xs xs' ks ks' K K' : List (In V)} {j key : Nat}
      {t : Rd V V} : ns[j]? = some (.ifb t c a) → xs[j]? = some (.blk key [.fr e ks]) →
      xs'[j]? = some (.blk key [.fr e' ks']) → Flushed P e (if key = 1 then c else a) ks ks' E N K K' →
      Flushed P env ns xs xs' E N K K'
  | each {env e e' E : Env V} {ns N body : List (Nd V)} {xs xs' fs fs' ks ks' K K' : List (In V)}
      {j p key key' : Nat} {coll : Rd V V} {ctx : String} {idx : Option String} :
      ns[j]? = some (.each coll ctx idx body) → xs[j]? = some (.blk key fs) → xs'[j]? = some (.blk key' fs') →
      fs[p]? = some (.fr e ks) → fs'[p]? = some (.fr e' ks') → Flushed P e body ks ks' E N K K' →
      Flushed P env ns xs xs' E N K K'
  | tag {env e e' E : Env V} {ns N body : List (Nd V)} {xs xs' ks ks' K K' : List (In V)} {j a a' i : Nat}
      {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} {ps : List (Param V)} :
      ns[j]? = some (.render callee opt args) → xs[j]? = some (.tag a (i + 1) [.fr e ks]) →
      xs'[j]? = some (.tag a' (i + 1) [.fr e' ks']) → P.defs[i]? = some (.block ps body) →
      Flushed P e body ks ks' E N K K' → Flushed P env ns xs xs' E N K K'

/-- A run of the block effects of the fragment `N` within the one from `st` to `st'`, which leads from the raw
    snippets `R` to `R'`, and then of its user effects, that leads from `K` to `K'`. The rest of `R` before and after
    those of `K` takes its own steps. -/
def Within (O : Ops V) (P : Prog V) (σ : List V) (st st' : St V) (R R' : List (RawIn V)) (E : Env V)
    (N : List (Nd V)) (K K' : List (In V)) : Prop :=
  ∃ n K1 st1 st2 l A A' C C', uL O σ P n E N K st1 = .ok (K1, st2) ∧ pL O σ K1 = .ok (K', l) ∧
    R = A ++ rawsL K ++ C ∧ R' = A' ++ rawsL K1 ++ C' ∧
    Led (New O P σ false) st st1 A A' ∧ Led (New O P σ false) st2 st' C C'

omit [DecidableEq V] in
theorem Led.none {B : RawIn V → Prop} (st : St V) : Led B st st [] [] := .same rfl (Nat.le_refl _) _

omit [DecidableEq V] in
theorem uL_get {σ : List V} : ∀ {n : Nat} {env : Env V} {ns : List (Nd V)} {xs xs' : List (In V)} {st st' : St V}
    {j : Nat} {nd : Nd V} {x : In V}, uL O σ P n env ns xs st = .ok (xs', st') → ns[j]? = some nd →
    xs[j]? = some x → ∃ m x' st1 st2 A A' C C', uN O σ P m env nd x st1 = .ok (x', st2) ∧ xs'[j]? = some x' ∧
      rawsL xs = A ++ raws x ++ C ∧ rawsL xs' = A' ++ raws x' ++ C' ∧
      Led (New O P σ false) st st1 A A' ∧ Led (New O P σ false) st2 st' C C'
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp only [uL] at h; cases h
  | n + 1, env, ns, xs, _, st, st', j, nd, x, h, h1, h2 => by
    cases ns with
    | nil => simp at h1
    | cons nd0 ns =>
      cases xs with
      | nil => simp at h2
      | cons x0 xs =>
        simp only [uL] at h
        obtain ⟨⟨y, s1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ys, s2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        cases j with
        | zero =>
          simp at h1 h2; subst h1; subst h2
          exact ⟨n, y, st, s1, [], [], _, _, h3, rfl, by simp [rawsL], by simp [rawsL], .none _,
            (update_led σ n).1 _ _ _ _ _ _ h4⟩
        | succ j =>
          simp at h1 h2
          obtain ⟨m, x', t1, t2, A, A', C, C', a1, a2, a3, a4, a5, a6⟩ := uL_get h4 h1 h2
          exact ⟨m, x', t1, t2, raws x0 ++ A, raws y ++ A', C, C', a1, by simpa using a2, by simp [rawsL, a3],
            by simp [rawsL, a4], ((update_led σ n).2.1 _ _ _ _ _ _ h3).seq a5, a6⟩

omit [DecidableEq V] in
theorem uFs_get {σ : List V} : ∀ {n : Nat} {es : List (Env V)} {ns : List (Nd V)} {xs xs' : List (In V)}
    {st st' : St V} {p : Nat} {e e' : Env V} {ks ks' : List (In V)}, uFs O σ P n es ns xs st = .ok (xs', st') →
    xs[p]? = some (.fr e ks) → xs'[p]? = some (.fr e' ks') → ∃ m st1 st2 A A' C C',
      uL O σ P m e ns ks st1 = .ok (ks', st2) ∧ rawsL xs = A ++ rawsL ks ++ C ∧ rawsL xs' = A' ++ rawsL ks' ++ C' ∧
      Led (New O P σ false) st st1 A A' ∧ Led (New O P σ false) st2 st' C C'
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp only [uFs] at h; cases h
  | n + 1, es, ns, xs, xs', st, st', p, e, e', ks, ks', h, h1, h2 => by
    cases xs with
    | nil => simp at h1
    | cons x xs =>
      cases es with
      | nil => simp only [uFs] at h; cases h; simp at h2
      | cons e0 es =>
        cases x <;> simp only [uFs] at h <;> try cases h
        obtain ⟨⟨k1, s1⟩, h3, h⟩ := SvelteRender.E.bind_ok h
        obtain ⟨⟨ys, s2⟩, h4, h⟩ := SvelteRender.E.bind_ok h
        cases SvelteRender.E.pure_ok h
        cases p with
        | zero =>
          simp at h1 h2
          obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
          exact ⟨n, st, s1, [], [], _, _, h3, by simp [rawsL, raws], by simp [rawsL, raws], .none _,
            (update_led σ n).2.2.2 _ _ _ _ _ _ h4⟩
        | succ p =>
          simp at h1 h2
          obtain ⟨m, t1, t2, A, A', C, C', a1, a2, a3, a4, a5⟩ := uFs_get h4 h1 h2
          exact ⟨m, t1, t2, _, _, C, C', a1, by simp only [rawsL, raws, a2]; simp only [← List.append_assoc],
            by simp only [rawsL, raws, a3]; simp only [← List.append_assoc],
            ((update_led σ n).1 _ _ _ _ _ _ h3).seq a4, a5⟩

theorem pL_get {σ : List V} : ∀ {xs xs' : List (In V)} {l : List (Ev V)} {j : Nat} {x : In V},
    pL O σ xs = .ok (xs', l) → xs[j]? = some x → ∃ x' l', pN O σ x = .ok (x', l') ∧ xs'[j]? = some x'
  | [], _, _, _, _, _, h => by simp at h
  | y :: xs, _, _, j, x, h, h1 => by
    simp only [pL] at h
    obtain ⟨⟨x1, l1⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨xs1, l2⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    cases j with
    | zero => simp at h1; subst h1; exact ⟨x1, l1, h2, rfl⟩
    | succ j => simp at h1; simpa using pL_get h3 h1

theorem pL_len {σ : List V} : ∀ {xs xs' : List (In V)} {l : List (Ev V)}, pL O σ xs = .ok (xs', l) →
    xs'.length = xs.length
  | [], _, _, h => by simp only [pL] at h; cases h; rfl
  | y :: xs, _, _, h => by
    simp only [pL] at h
    obtain ⟨⟨x1, l1⟩, h2, h⟩ := SvelteRender.E.bind_ok h
    obtain ⟨⟨xs1, l2⟩, h3, h⟩ := SvelteRender.E.bind_ok h
    cases SvelteRender.E.pure_ok h
    simp [pL_len h3]

theorem pL_ks {σ : List V} {ks : List (In V)} {mk : List (In V) → In V} {x' : In V} {l : List (Ev V)}
    (h : (do let (ks, l) ← pL O σ ks; pure (mk ks, l) : R V (In V × List (Ev V))) = .ok (x', l)) :
    ∃ ks', pL O σ ks = .ok (ks', l) ∧ x' = mk ks' := by
  obtain ⟨⟨ks', l'⟩, h1, h⟩ := SvelteRender.E.bind_ok h
  cases SvelteRender.E.pure_ok h
  exact ⟨ks', h1, rfl⟩

theorem Within.trans {σ : List V} {st st' s1 s2 : St V} {R R' R0 R0' A A' C C' : List (RawIn V)} {E : Env V}
    {N : List (Nd V)} {K K' : List (In V)} (h : Within O P σ s1 s2 R R' E N K K') (h1 : R0 = A ++ R ++ C)
    (h2 : R0' = A' ++ R' ++ C') (h3 : Led (New O P σ false) st s1 A A') (h4 : Led (New O P σ false) s2 st' C C') :
    Within O P σ st st' R0 R0' E N K K' := by
  obtain ⟨n, K1, t1, t2, l, a, a', c, c', h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨n, K1, t1, t2, l, A ++ a, A' ++ a', c ++ C, c' ++ C', h5, h6, by simp [h1, h7], by simp [h2, h8],
    h3.seq h9, h10.seq h4⟩

/-- The flush of a fragment that keeps its place is a part of the flush of the component. -/
theorem flushed_run {σ : List V} {env E : Env V} {ns N : List (Nd V)} {xs xs' K K' : List (In V)}
    (hf : Flushed P env ns xs xs' E N K K') : ∀ {n : Nat} {xs1 : List (In V)} {st st1 : St V} {l : List (Ev V)},
    uL O σ P n env ns xs st = .ok (xs1, st1) → pL O σ xs1 = .ok (xs', l) → Within O P σ st st1 (rawsL xs) (rawsL xs1) E N K K' := by
  induction hf with
  | here => intro n xs1 st st1 l h1 h2; exact ⟨n, _, st, st1, l, [], [], [], [], h1, h2, by simp, by simp, .none _, .none _⟩
  | el a1 a2 a3 _ ih =>
    intro n xs1 st st1 l h1 h2
    obtain ⟨m, x1, s1, s2, A, A', C, C', b1, b2, g1, g2, b3, b4⟩ := uL_get h1 a1 a2
    obtain ⟨x2, l2, c1, c2⟩ := pL_get h2 b2
    rw [a3] at c2; cases c2
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨⟨k1, t1⟩, b5, h⟩ := SvelteRender.E.bind_ok b1
      cases SvelteRender.E.pure_ok h
      simp only [pN] at c1
      obtain ⟨k2, c3, h⟩ := pL_ks (mk := fun ks => In.el _ _ _ _ ks) c1
      cases h
      exact (ih b5 c3).trans (by simpa [raws, rawsL] using g1) (by simpa [raws, rawsL] using g2) b3 b4
  | @ifb _ _ _ _ _ _ c a _ _ _ _ _ _ _ key _ a1 a2 a3 _ ih =>
    intro n xs1 st st1 l h1 h2
    obtain ⟨m, x1, s1, s2, A, A', C, C', b1, b2, g1, g2, b3, b4⟩ := uL_get h1 a1 a2
    obtain ⟨x2, l2, c1, c2⟩ := pL_get h2 b2
    rw [a3] at c2; cases c2
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨v, _, b1⟩ := SvelteRender.E.bind_ok b1
      by_cases hk : key = (if O.truthy v then 1 else 0)
      · rw [ite_eq_left hk] at b1
        obtain ⟨⟨k1, t1⟩, b5, h⟩ := SvelteRender.E.bind_ok b1
        cases SvelteRender.E.pure_ok h
        cases m with
        | zero => simp only [uB] at b5; cases b5
        | succ m =>
          obtain ⟨e1, k0, he, k2, b7, rfl⟩ := uB_ok b5
          cases he
          simp only [pN] at c1
          obtain ⟨k3, c3, h⟩ := pL_ks (mk := fun ks => In.blk _ ks) c1
          cases h
          obtain ⟨k4, l4, c4, h⟩ := pL_one c3
          cases h
          have hb : (if key = 1 then c else a) = (if O.truthy v then c else a) := by
            rw [hk]; cases O.truthy v <;> rfl
          exact (ih (hb ▸ b7) c4).trans (by simpa [raws, rawsL] using g1) (by simpa [raws, rawsL] using g2) b3 b4
      · rw [ite_eq_right hk] at b1
        obtain ⟨⟨k1, t1⟩, b5, h⟩ := SvelteRender.E.bind_ok b1
        cases SvelteRender.E.pure_ok h
        simp only [pN] at c1
        obtain ⟨k3, c3, h⟩ := pL_ks (mk := fun ks => In.blk _ ks) c1
        injection h with h _
        exact absurd h hk
  | each a1 a2 a3 a4 a5 _ ih =>
    intro n xs1 st st1 l h1 h2
    obtain ⟨m, x1, s1, s2, A, A', C, C', b1, b2, g1, g2, b3, b4⟩ := uL_get h1 a1 a2
    obtain ⟨x2, l2, c1, c2⟩ := pL_get h2 b2
    rw [a3] at c2; cases c2
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨v, _, b1⟩ := SvelteRender.E.bind_ok b1
      obtain ⟨⟨k1, t1⟩, b5, h⟩ := SvelteRender.E.bind_ok b1
      cases SvelteRender.E.pure_ok h
      simp only [pN] at c1
      obtain ⟨k3, c3, h⟩ := pL_ks (mk := fun ks => In.blk _ ks) c1
      cases h
      have hl := pL_len c3
      obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp a5
      obtain ⟨y, hy⟩ : ∃ y, k1[_]? = some y := ⟨_, List.getElem?_eq_getElem (hl ▸ hp)⟩
      obtain ⟨y', l3, d1, d2⟩ := pL_get c3 hy
      rw [a5] at d2; cases d2
      -- the item is a fragment before its user effects run, too
      cases y with
      | fr e1 k5 =>
        obtain ⟨k6, d1, h⟩ := pN_fr d1
        cases h
        obtain ⟨m1, u1, u2, B, B', D, D', d3, g3, g4, d4, d5⟩ := uFs_get b5 a4 hy
        exact ((ih d3 d1).trans g3 g4 d4 d5).trans (by simpa [raws, rawsL] using g1) (by simpa [raws, rawsL] using g2) b3 b4
      | text => simp only [pN] at d1; cases d1
      | raw =>
        simp only [pN] at d1
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok d1; cases SvelteRender.E.pure_ok h
      | el =>
        simp only [pN] at d1
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok d1; cases SvelteRender.E.pure_ok h
      | blk =>
        simp only [pN] at d1
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok d1; cases SvelteRender.E.pure_ok h
      | tag =>
        simp only [pN] at d1
        obtain ⟨_, _, h⟩ := SvelteRender.E.bind_ok d1; cases SvelteRender.E.pure_ok h
  | tag a1 a2 a3 a4 _ ih =>
    intro n xs1 st st1 l h1 h2
    obtain ⟨m, x1, s1, s2, A, A', C, C', b1, b2, g1, g2, b3, b4⟩ := uL_get h1 a1 a2
    obtain ⟨x2, l2, c1, c2⟩ := pL_get h2 b2
    rw [a3] at c2; cases c2
    cases m with
    | zero => simp only [uN] at b1; cases b1
    | succ m =>
      simp only [uN] at b1
      obtain ⟨r, ht, b1⟩ := SvelteRender.E.bind_ok b1
      cases r with
      | none =>
        cases SvelteRender.E.pure_ok b1
        simp only [pN] at c1
        obtain ⟨k3, _, h⟩ := pL_ks (mk := fun ks => In.tag _ _ ks) c1
        cases h
      | some r =>
        obtain ⟨i', s⟩ := r
        simp only at b1
        split at b1
        · rename_i hk
          cases Nat.succ.inj hk
          have := (target_some ht).1.symm.trans a4
          cases this
          simp only at b1
          obtain ⟨⟨k1, t1⟩, b5, h⟩ := SvelteRender.E.bind_ok b1
          cases SvelteRender.E.pure_ok h
          cases m with
          | zero => simp only [uB] at b5; cases b5
          | succ m =>
            obtain ⟨e1, k0, he, k2, b7, rfl⟩ := uB_ok b5
            cases he
            simp only [pN] at c1
            obtain ⟨k3, c3, h⟩ := pL_ks (mk := fun ks => In.tag _ _ ks) c1
            cases h
            obtain ⟨k4, l4, c4, h⟩ := pL_one c3
            cases h
            exact (ih b7 c4).trans (by simpa [raws, rawsL] using g1) (by simpa [raws, rawsL] using g2) b3 b4
        · rename_i hk
          obtain ⟨⟨k1, t1⟩, b5, h⟩ := SvelteRender.E.bind_ok b1
          cases SvelteRender.E.pure_ok h
          simp only [pN] at c1
          obtain ⟨k3, _, h⟩ := pL_ks (mk := fun ks => In.tag _ _ ks) c1
          injection h with _ h _
          exact absurd h hk

omit [DecidableEq V] in
theorem rawsL_mem {r : RawIn V} : ∀ {xs : List (In V)} {j : Nat} {x : In V}, xs[j]? = some x → r ∈ raws x →
    r ∈ rawsL xs
  | [], _, _, h, _ => by simp at h
  | y :: xs, 0, x, h, hr => by simp at h; subst h; simp [rawsL, hr]
  | y :: xs, j + 1, x, h, hr => by simp at h; simp [rawsL, rawsL_mem h hr]

omit [DecidableEq V] in
/-- The raw snippets of a fragment are among those of the instance. -/
theorem flushed_raws {env E : Env V} {ns N : List (Nd V)} {xs xs' K K' : List (In V)}
    (hf : Flushed P env ns xs xs' E N K K') : (∀ r ∈ rawsL K, r ∈ rawsL xs) ∧ ∀ r ∈ rawsL K', r ∈ rawsL xs' := by
  induction hf with
  | here => exact ⟨fun _ h => h, fun _ h => h⟩
  | el _ a2 a3 _ ih => exact ⟨fun r h => rawsL_mem a2 (ih.1 r h), fun r h => rawsL_mem a3 (ih.2 r h)⟩
  | ifb _ a2 a3 _ ih | tag _ a2 a3 _ _ ih =>
    exact ⟨fun r h => rawsL_mem a2 (by simp [raws, rawsL, ih.1 r h]),
      fun r h => rawsL_mem a3 (by simp [raws, rawsL, ih.2 r h])⟩
  | each _ a2 a3 a4 a5 _ ih =>
    exact ⟨fun r h => rawsL_mem a2 (rawsL_mem a4 (ih.1 r h)), fun r h => rawsL_mem a3 (rawsL_mem a5 (ih.2 r h))⟩

/-- **[snippet.raw.not-reactive]**: after any changes of the state cells, so also of the arguments, a render tag in
    a fragment that keeps its place, whose callee still evaluates to the same raw snippet `i`, shows the same
    rendered raw snippet: the same creation, so the same element identity, and the element only changed by the
    runs of its effects (`runEffs`), not by `render`. What was logged about it, besides its effects, is what it
    was. -/
theorem raw_kept {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)} {st st' : St V}
    {n : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P n ns xs st = .ok (xs', st')) {E : Env V}
    {N : List (Nd V)} {K K' : List (In V)} (hf : Flushed P P.root ns xs xs' E N K K') {j a i : Nat}
    {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} (hj : N[j]? = some (.render callee opt args))
    {r : RawIn V} (hk : K[j]? = some (.tag a (i + 1) [.raw r])) {v : V} (hv : (eval O σ E callee).2 = .ok v)
    (hi : O.snip? v = some i) {fn : RawFn V} (hd : P.defs[i]? = some (.raw fn)) :
    ∃ r' l, K'[j]? = some (.tag a (i + 1) [.raw r']) ∧ r'.b = r.b ∧
      runEffs O σ r.b.id r.b.env 0 r.node r.effs = .ok (r'.effs, r'.node, l) ∧
      lifeOf r.b.id st'.log = lifeOf r.b.id st.log := by
  obtain ⟨hm, hm'⟩ := flushed_raws hf
  have hlog : ∀ r', K'[j]? = some (.tag a (i + 1) [.raw r']) → r'.b = r.b →
      lifeOf r.b.id st'.log = lifeOf r.b.id st.log := fun r' h3 h4 => by
    have h5 := (reach_inv (hr.flush h)).alive r' (hm' r' (rawsL_mem h3 (by simp [raws, rawsL])))
    have h6 := (reach_inv hr).alive r (hm r (rawsL_mem hk (by simp [raws, rawsL])))
    rw [h4] at h5; rw [h5, h6]
  obtain ⟨xs1, st1, l, h1, h2, _⟩ := flushC_ok h
  obtain ⟨m, K1, t1, t2, l1, _, _, _, _, h3, h4, _⟩ := flushed_run hf h1 h2
  obtain ⟨m, x1, s1, s2, _, _, _, _, b1, b2, _⟩ := uL_get h3 hj hk
  obtain ⟨x2, l2, c1, c2⟩ := pL_get h4 b2
  cases m with
  | zero => simp only [uN] at b1; cases b1
  | succ m =>
    simp only [uN] at b1
    obtain ⟨t, ht, b1⟩ := SvelteRender.E.bind_ok b1
    rw [target_of (O := O) (P := P) opt hv hi hd] at ht
    cases ht
    simp only [ite_true] at b1
    cases SvelteRender.E.pure_ok b1
    simp only [pN] at c1
    obtain ⟨k3, c3, rfl⟩ := pL_ks (mk := fun ks => In.tag _ _ ks) c1
    obtain ⟨es, node, l3, c4, rfl⟩ := pL_raw c3
    exact ⟨⟨r.b, node, es⟩, l3, c2, rfl, c4, hlog _ c2 rfl⟩

omit [DecidableEq V] in
theorem Led.from_ {B : RawIn V → Prop} {st st' : St V} {xs xs' : List (RawIn V)} (h : Led B st st' xs xs') :
    st.next ≤ st'.next ∧ ∀ r ∈ xs', r ∈ xs ∨ st.next ≤ r.b.id := by
  obtain ⟨acts, _, h2, _, ⟨h4, _, h6⟩, _⟩ := h
  refine ⟨h4, fun r hr => ?_⟩
  rcases List.mem_append.mp (h2.mem_iff.mp (List.mem_append_left _ hr)) with h | h
  · exact .inl h
  · exact .inr (h6 r h).1

/-- **[snippet.raw.teardown]**, when the callee changes: a render tag in a fragment that keeps its place, whose
    callee does not evaluate to the raw snippet `i` any more (it evaluates to another snippet, or is nullish and
    the tag optional), does not show it after the flush. The rendered raw snippet is destroyed: it is nowhere in
    the instance, and the events of the flush about it are exactly the teardown functions of its effects and the
    one that `setup` returned. -/
theorem raw_removed {ns : List (Nd V)} {ds : Option (List Sv)} {σ0 σ : List V} {xs xs' : List (In V)}
    {st st' : St V} {n : Nat} (hr : Reach O P ns ds σ0 xs st) (h : flushC O σ P n ns xs st = .ok (xs', st'))
    {E : Env V} {N : List (Nd V)} {K K' : List (In V)} (hf : Flushed P P.root ns xs xs' E N K K') {j a i : Nat}
    {callee : Rd V V} {opt : Bool} {args : List (Rd V V)} (hj : N[j]? = some (.render callee opt args))
    {r : RawIn V} (hk : K[j]? = some (.tag a (i + 1) [.raw r]))
    (hn : ∀ v, (eval O σ E callee).2 = .ok v → O.snip? v ≠ some i) :
    (∃ key ks, K'[j]? = some (.tag a key ks) ∧ key ≠ i + 1) ∧ r.b.id ∉ (rawsL xs').map (·.b.id) ∧
      ∃ d, st'.log = st.log ++ d ∧ about r.b.id d = halts r.b.id 0 r.effs ++ stopOf r.b := by
  have key : (∃ key ks, K'[j]? = some (.tag a key ks) ∧ key ≠ i + 1) ∧ r.b.id ∉ (rawsL xs').map (·.b.id) := by
    have hrm : r ∈ rawsL xs := (flushed_raws hf).1 r (rawsL_mem hk (by simp [raws, rawsL]))
    have ids := (reach_inv hr).ids
    obtain ⟨xs1, st1, l, h1, h2, rfl⟩ := flushC_ok h
    have hids : (rawsL xs').map (·.b.id) = (rawsL xs1).map (·.b.id) := by
      have := congrArg (List.map Born.id) (pL_ok h2).1; simpa [Function.comp_def] using this
    obtain ⟨m, K1, t1, t2, l1, A, A', C, C', h3, h4, h5, h6, h7, h8⟩ := flushed_run hf h1 h2
    obtain ⟨m, x1, s1, s2, A2, A2', C2, C2', b1, b2, b3, b4, b5, b6⟩ := uL_get h3 hj hk
    obtain ⟨x2, l2, c1, c2⟩ := pL_get h4 b2
    -- what the tag shows, and that nothing in it is `r`
    have tag : (∃ key ks, x2 = .tag a key ks ∧ key ≠ i + 1) ∧ s1.next ≤ s2.next ∧
        ∀ q ∈ raws x1, s1.next ≤ q.b.id := by
      cases m with
      | zero => simp only [uN] at b1; cases b1
      | succ m =>
        simp only [uN] at b1
        obtain ⟨t, ht, b1⟩ := SvelteRender.E.bind_ok b1
        cases t with
        | none =>
          cases SvelteRender.E.pure_ok b1
          simp only [pN] at c1
          obtain ⟨k3, _, rfl⟩ := pL_ks (mk := fun ks => In.tag _ _ ks) c1
          exact ⟨⟨0, k3, rfl, by omega⟩, Nat.le_refl _, by simp [raws, rawsL]⟩
        | some t =>
          obtain ⟨i', s⟩ := t
          obtain ⟨_, v, e1, e2⟩ := target_some ht
          have hne : i + 1 ≠ i' + 1 := fun he => hn v e1 (by rw [e2, Nat.succ.inj he])
          simp only [hne, ite_false] at b1
          obtain ⟨⟨k1, t3⟩, b7, h9⟩ := SvelteRender.E.bind_ok b1
          cases SvelteRender.E.pure_ok h9
          simp only [pN] at c1
          obtain ⟨k3, _, rfl⟩ := pL_ks (mk := fun ks => In.tag _ _ ks) c1
          have hl := ((mount_led σ false m).2.2.1 _ _ _ _ _ _ _ _ rfl b7).from_
          exact ⟨⟨i' + 1, k3, rfl, Ne.symm hne⟩, hl.1, fun q hq => (hl.2 q hq).elim (fun h => by cases h) id⟩
    obtain ⟨⟨key, ks, rfl, hkey⟩, n1, n2⟩ := tag
    refine ⟨⟨key, ks, c2, hkey⟩, ?_⟩
    rw [hids, h6, b4]
    have hlt := ids.2 r hrm
    have hnd := ids.1
    simp only [h5, b3, raws, rawsL, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append] at hnd
    have notin : ∀ {S S' : List (RawIn V)} {u u' : St V}, Led (New O P σ false) u u' S S' → st.next ≤ u.next →
        r.b.id ∉ S.map (·.b.id) → r.b.id ∉ S'.map (·.b.id) := by
      intro S S' u u' hl hu hS hm
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
      rcases hl.from_.2 q hq with h | h
      · exact hS (List.mem_map.mpr ⟨q, h, he⟩)
      · omega
    have u1 := h7.from_.1; have u2 := b5.from_.1; have u3 := b6.from_.1
    obtain ⟨_, nA, dA⟩ := List.nodup_append.mp hnd
    obtain ⟨_, nA2, dA2⟩ := List.nodup_append.mp nA
    have nC := (List.nodup_cons.mp nA2).1
    simp only [List.mem_append, not_or] at nC
    simp only [List.map_append, List.mem_append, not_or]
    refine ⟨⟨notin h7 (Nat.le_refl _) fun hm => dA _ hm r.b.id (by simp) rfl,
      ⟨notin b5 u1 fun hm => dA2 _ hm r.b.id (by simp) rfl, fun hm => ?_⟩, notin b6 (by omega) nC.1⟩,
      notin h8 (by omega) nC.2⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    have := n2 q hq; omega
  refine ⟨key.1, key.2, ?_⟩
  have hrm : r ∈ rawsL xs := (flushed_raws hf).1 r (rawsL_mem hk (by simp [raws, rawsL]))
  obtain ⟨d, h1, h2⟩ := flush_each hr h
  refine ⟨d, h1, ?_⟩
  rcases h2 r hrm with ⟨_, h3⟩ | ⟨r', h3, h4, _⟩
  · exact h3
  · exact absurd (h4 ▸ List.mem_map_of_mem h3) key.2

/-! ## snippet.raw.single-element -/

/-- **[snippet.raw.single-element]**: for every rendered raw snippet of a reachable instance that was not hydrated,
    with `html` what `render` returned: the warning `invalid_raw_snippet_render` was emitted exactly in development
    mode when the trimmed HTML is not exactly one element, and then once; and of the nodes of the HTML only the
    first one is inserted. -/
theorem single_element {ns : List (Nd V)} {ds : Option (List Sv)} {σ : List V} {xs : List (In V)} {st : St V}
    (hr : Reach O P ns ds σ xs st) {C : Env V → EffS V → Prop} {tag : Env V} {a : Nat} {args : List (Rd V V)}
    {fn : RawFn V} {r : RawIn V} (hm : r ∈ rawsL xs) (h : RawS O P C tag a args fn r) (hc : r.b.hyd = false) :
    ∃ σ1 obj html, (eval O σ1 r.b.env (fn (getters args.length))).2 = .ok obj ∧
      (eval O σ1 r.b.env obj.render).2 = .ok html ∧
      ((lifeOf r.b.id st.log).filter fun e => match e with | .warn _ => true | _ => false) =
        (if r.b.warned then [.warn r.b.id] else []) ∧
      (r.b.warned = true ↔ P.dev = true ∧ ¬ SingleElement html) ∧
      r.b.first = (parseHtml (trim html)).head? ∧
      (r.b.first.isSome → .insert r.b.id a ∈ st.log) := by
  obtain ⟨σ1, srv, r0, h1, h2⟩ := h.made
  obtain ⟨obj, h3, h4, _⟩ := h1.obj
  have hs : srv = none := by
    have := h1.hyd; rw [h2, hc] at this; cases srv <;> simp at this ⊢
  subst hs
  obtain ⟨_, html, h6, h7, h8⟩ := h4
  rw [h2] at h3 h6 h7 h8
  have ha : r.b.anchor = a := h2 ▸ h1.anchor
  have hb := (reach_inv hr).alive r hm
  refine ⟨σ1, obj, html, h3, h6, ?_, h8, h7, fun hf => ?_⟩
  · rw [hb]
    unfold births
    cases r.b.su <;> cases r.b.warned <;> cases r.b.first <;> simp [hc]
  · have : .insert r.b.id a ∈ births r.b := by
      unfold births; cases hf' : r.b.first <;> simp [hc, hf', ha] at hf ⊢
    rw [← hb] at this
    exact (List.mem_filter.mp (List.mem_filter.mp this).1).1

end SvelteSSR.Pkg10TemplateTags10
