/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: one render with the options that the static methods
  pass (sec-legacy-component-api-option, sec-asclasscomponent).

  * `perform_sync`, `perform_async`: a render with `ROpts` is RenderComponent of package 18-ssr-hydration-02
    (`Pkg18SsrHydration02.render`), so its theorems hold for it; with the `csp` option, the `script` element
    of hydratable values has the nonce, and the hashes are those of its text;
  * `render_context`, `render_props`, `boundary_transform`: what the `context`, the props and the
    `transformError` function that a caller gives do in the render.
-/
import SvelteSSR.Pkg91AnnexBLegacy15

namespace SvelteSSR.Pkg91AnnexBLegacy15

open SvelteRender.Comp (CMap cget cset ckeys applySets)
open Pkg18SsrHydration02 (Val Expr Param Stmt Node Frag Comp Cfg World Err DN M Env)

variable (H : Host) (o : ROpts)

/-! ## RenderComponent -/

/-- The Strings of a result of RenderComponent, with hashes. -/
def outOf (hashes : List String) (r : Pkg18SsrHydration02.Res) : RenderOut :=
  { head := Pkg18SsrHydration02.Key.get r .head, body := Pkg18SsrHydration02.Key.get r .body, hashes }

theorem completionCsp_sync (c : Comp) (w : World) : completionCsp H o .sync c w =
    ((Pkg18SsrHydration02.completion (H.cfg o .sync) o.base c (o.world w)).1.map (outOf []),
      (Pkg18SsrHydration02.completion (H.cfg o .sync) o.base c (o.world w)).2) := by
  unfold completionCsp Pkg18SsrHydration02.completion
  split <;> rename_i he <;> simp only [he]
  · simp [cspScript, Pkg18SsrHydration02.serialize, Host.cfg, outOf, Pkg18SsrHydration02.Key.get, Except.map]
  · rfl

/-- **A synchronous render** (api.render.result, sec-rendercomponent): with every option, it is the render of
    package 18-ssr-hydration-02 with the props, the context and the `transformError` function; the `csp` option
    has no effect, and there are no hashes. -/
theorem renderCsp_sync (c : Comp) (w : World) : renderCsp H o .sync c w =
    ((Pkg18SsrHydration02.render (H.cfg o .sync) o.base c (o.world w)).1.map (outOf []),
      (Pkg18SsrHydration02.render (H.cfg o .sync) o.base c (o.world w)).2) := by
  unfold renderCsp Pkg18SsrHydration02.render
  rw [completionCsp_sync]
  rcases Pkg18SsrHydration02.completion (H.cfg o .sync) o.base c (o.world w) with ⟨_ | r, s⟩
  · rfl
  · simp only [Except.map]
    cases (Pkg18SsrHydration02.runCbs s.cbs none s.outside).1 <;> rfl

/-- What reading `body` of a new result of `svelte/server` gives, as a RenderOut would (`readKey` of package
    18-ssr-hydration-02). -/
theorem perform_sync (a : App) (σ : Store) (w : World) (k : Pkg18SsrHydration02.Key) :
    (Pkg18SsrHydration02.readKey (H.cfg o .sync) o.base (a.at σ) (o.world w) k).1 =
      (perform H o .sync a σ w).1.map fun x => match k with
        | .head => x.head
        | _ => x.body := by
  have h := renderCsp_sync H o (a.at σ) w
  have hc : ({ H.cfg o .sync with mode := .sync } : Cfg) = H.cfg o .sync := rfl
  unfold Pkg18SsrHydration02.readKey perform
  rw [hc]
  simp only [h]
  rcases Pkg18SsrHydration02.render (H.cfg o .sync) o.base (a.at σ) (o.world w) with ⟨_ | r, s⟩
  · rfl
  · cases k <;> rfl

/-- A synchronous render has no hashes (api.render.hashes). -/
theorem sync_hashes {a : App} {σ : Store} {w : World} {x : RenderOut} (h : (perform H o .sync a σ w).1 = .ok x) :
    x.hashes = [] := by
  unfold perform at h
  simp only [renderCsp_sync] at h
  revert h
  rcases Pkg18SsrHydration02.render (H.cfg o .sync) o.base (a.at σ) (o.world w) with ⟨_ | r, s⟩ <;> intro h <;>
    cases h
  rfl

theorem renderCsp_ok {m : Api.Mode} {c : Comp} {w : World} {x : RenderOut}
    (h : (renderCsp H o m c w).1 = .ok x) : (completionCsp H o m c w).1 = .ok x := by
  unfold renderCsp at h
  rcases hc : completionCsp H o m c w with ⟨_ | r, s⟩ <;> rw [hc] at h
  · cases h
  · simp only at h
    split at h
    · cases h
    · exact h

/-- **The output of an asynchronous render, with the `csp` option** (api.render.hashes, sec-hydratable-csp):
    when it succeeds, the content was produced from the given options, no callback threw, the `body` is its HTML,
    and the `head` is the `script` element of the hydratable values, if there are any, before the other nodes of
    the head. The element is made with the nonce and the hash of the option, and `hashes` has the hash of its
    text exactly when `hash` is truthy. -/
theorem perform_async {a : App} {σ : Store} {w : World} {x : RenderOut}
    (h : (perform H o .async a σ w).1 = .ok x) :
    ∃ out s, Pkg18SsrHydration02.content (H.cfg o .async) o.base (a.at σ) (o.world w) = (.ok out, s) ∧
      x.body = String.ofList (serList out.main) ∧
      ((s.hydr = [] ∧ x.head = String.ofList (serList (Pkg18SsrHydration02.headNodes none out s.styles)) ∧
          x.hashes = []) ∨
        (s.hydr ≠ [] ∧
          x.head = String.ofList (serList [Hydratable.scriptElem (L := Unit) H.Z (nonceOf o.csp) (hashOf o.csp) s.hydr])
            ++ String.ofList (serList (Pkg18SsrHydration02.headNodes none out s.styles)) ∧
          x.hashes = if hashOf o.csp = true then
            [Pkg18SsrHydration01.cspHash H.digest (String.ofList (Hydratable.scriptText H.Z s.hydr))] else [])) := by
  have h : (completionCsp H o .async (a.at σ) w).1 = .ok x := by
    apply renderCsp_ok
    unfold perform outcome at h
    revert h
    rcases renderCsp H o .async (a.at σ) w with ⟨_ | r, s⟩ <;> intro h <;> cases h
    rfl
  unfold completionCsp at h
  rcases hc : Pkg18SsrHydration02.content (H.cfg o .async) o.base (a.at σ) (o.world w) with ⟨_ | out, s⟩ <;>
    rw [hc] at h
  · cases h
  · refine ⟨out, s, rfl, ?_⟩
    simp only [cspScript, ite_true, Hydratable.serializeHydratables] at h
    by_cases ht : s.hydr = []
    · simp only [ht, List.isEmpty_nil, ite_true, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, .inl ⟨ht, rfl, rfl⟩⟩
    · have he : s.hydr.isEmpty = false := by cases hh : s.hydr <;> simp_all
      simp only [he, Bool.false_eq_true, ite_false] at h
      by_cases hp : ((Hydratable.promisesOf H.Z s.hydr).any fun p => p.settle != .fulfilled) = true
      · simp [hp] at h
      · simp only [hp, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
        subst h
        refine ⟨rfl, .inr ⟨ht, ?_, rfl⟩⟩
        rw [← String.ofList_append]
        simp only [Pkg18SsrHydration02.headNodes, Option.toList, List.cons_append, List.nil_append]
        simp [serList]

/-! ## The context -/

/-- **The context of the options** (legacy.api.v4.server-render, legacy.api.render). In every render with the options
    `o`, whatever the mode and the promises: each call of `getContext`, `hasContext` and `getAllContexts` of the root
    instance or an instance `p` inside it reads the entries of the given context (none when there is no `context`),
    with the `setContext` calls of `p` and its ancestors so far applied to them. -/
theorem render_context (m : Api.Mode) (a : App) (σ : Store) (w : World) (pre post : List Pkg18SsrHydration02.Ev)
    (p : Pkg18SsrHydration02.IPath) :
    let tr := (Pkg18SsrHydration02.content (H.cfg o m) o.base (a.at σ) (o.world w)).2.trace
    let entries := applySets (Pkg18SsrHydration02.setsFor p pre) (o.context.getD [])
    (∀ k r, tr = pre ++ .getCtx p k r :: post → r = cget k entries) ∧
    (∀ k b, tr = pre ++ .hasCtx p k b :: post → b = (cget k entries).isSome) ∧
    (∀ ks, tr = pre ++ .ctxKeys p ks :: post → ks = ckeys entries) := by
  have h : Pkg18SsrHydration02.optEntries o.base (o.world w) = o.context.getD [] := by
    unfold Pkg18SsrHydration02.optEntries ROpts.base ROpts.world
    cases o.context <;> rfl
  have := Pkg18SsrHydration02.context_visible (H.cfg o m) o.base (a.at σ) (o.world w) pre post p
  rwa [h] at this

/-! ## The props -/

/-- The value that the caller gives for a prop: undefined without one. -/
def ROpts.given (o : ROpts) (n : String) : Val := ((o.props.getD []).reverse.lookup n).getD .undef

theorem rParams_values (ps : List (String × Val)) : ∀ (ds : List Param) (env env' : Env) (s s' : RSt),
    Pkg18SsrHydration02.rParams ps [] env ds s = (.ok env', s') →
      (∃ Δ, s'.trace = s.trace ++ Δ) ∧ ∃ vs, env'.vars = env.vars ++ vs ∧
        ∀ (i : Nat) (d : Param), ds[i]? = some d →
          (ps.reverse.lookup d.name).getD .undef ≠ .undef ∨ d.fallback = none →
          ∃ a, vs[i]? = some a ∧ .alloc a ((ps.reverse.lookup d.name).getD .undef) ∈ s'.trace
  | [], env, env', s, s', h => by
    simp only [Pkg18SsrHydration02.rParams, Pkg18SsrHydration02.pure_eq, Pkg18SsrHydration02.pure_apply] at h
    cases h
    exact ⟨⟨[], by simp⟩, [], by simp, by simp⟩
  | d :: ds, env, env', s, s', h => by
    unfold Pkg18SsrHydration02.rParams at h
    simp only [Pkg18SsrHydration02.bind_eq, Pkg18SsrHydration02.pure_eq] at h
    obtain ⟨v, s1, h0, h⟩ := Pkg18SsrHydration02.bind_ok_inv h
    simp only [Pkg18SsrHydration02.propVal, List.lookup, Pkg18SsrHydration02.pure_eq, Pkg18SsrHydration02.pure_apply,
      Prod.mk.injEq, Except.ok.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    generalize hv : (ps.reverse.lookup d.name).getD .undef = v at h
    generalize hf : d.fallback = fb at h
    -- the value that the variable gets, and the state in which it is created
    obtain ⟨u, s2, hu, ⟨Δ0, ht⟩, h⟩ : ∃ u s2, (v ≠ .undef ∨ fb = none → u = v) ∧ (∃ Δ, s2.trace = s.trace ++ Δ) ∧
        (Pkg18SsrHydration02.M.bind (Pkg18SsrHydration02.alloc u) fun a =>
          Pkg18SsrHydration02.rParams ps [] (env.add a) ds) s2 = (.ok env', s') := by
      split at h
      · rename_i e
        obtain ⟨u, s2, h1, h⟩ := Pkg18SsrHydration02.bind_ok_inv h
        obtain ⟨Δ, h2, -⟩ := Pkg18SsrHydration02.ev_facts env e s
        rw [h1] at h2
        exact ⟨u, s2, by simp, ⟨Δ, h2⟩, h⟩
      · rw [Pkg18SsrHydration02.pure_bind] at h
        exact ⟨v, s, fun _ => rfl, ⟨[], by simp⟩, h⟩
    obtain ⟨a, s3, h1, h⟩ := Pkg18SsrHydration02.bind_ok_inv h
    cases h1
    obtain ⟨⟨Δ, h2⟩, vs, h3, h4⟩ := rParams_values ps ds _ env' _ s' h
    have h2 : s'.trace = (s2.trace ++ [.alloc s2.cells.length u]) ++ Δ := h2
    refine ⟨⟨Δ0 ++ [.alloc s2.cells.length u] ++ Δ, by rw [h2, ht]; simp⟩, s2.cells.length :: vs, ?_, ?_⟩
    · rw [h3]; simp [Pkg18SsrHydration02.Env.add]
    · intro i d' hi hd
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [hv, hf] at hd
        refine ⟨_, rfl, ?_⟩
        rw [hv, h2, hu hd]
        simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact h4 i d' hi hd

/-- **The props of the options** (legacy.api.v4.server-render, legacy.api.render): in a render with the options `o`, when
    the root instance has declared its props, each declared prop has a variable of its own, which was created with the
    value that the caller gave, unless this is undefined and the prop has a fallback. (`content` runs `rParams` with
    `o.base.props` at the start of the root instance.) -/
theorem render_props (params : List Param) (env env' : Env) (s s' : RSt)
    (h : Pkg18SsrHydration02.rParams o.base.props [] env params s = (.ok env', s')) (i : Nat) (d : Param)
    (hd : params[i]? = some d) (hv : o.given d.name ≠ .undef ∨ d.fallback = none) :
    ∃ a, env'.vars[env.vars.length + i]? = some a ∧ .alloc a (o.given d.name) ∈ s'.trace := by
  obtain ⟨-, vs, h1, h2⟩ := rParams_values _ params env env' s s' h
  obtain ⟨a, h3, h4⟩ := h2 i d hd hv
  exact ⟨a, by rw [h1, List.getElem?_append_right (by omega)]; simpa using h3, h4⟩

/-! ## transformError -/

/-- **`transformError`** (legacy.api.render.options, sec-svelte-boundary-server). In a render with the options `o`, at
    any place, let the content of a boundary with a `failed` snippet throw `v`. Without a `transformError` function the
    exception propagates. With the function `f` of the caller: when `f v` returns `x`, the boundary is the `failed`
    snippet, whose parameter is a new variable with the value `x`; when `f v` throws `x`, the boundary throws `x`. -/
theorem boundary_transform (m : Api.Mode) (env : Env) (q : Pkg18SsrHydration02.Pos) (body failed : Frag) (s s' : RSt) (v : Val)
    (h : Pkg18SsrHydration02.rFrag (H.cfg o m) env (q ++ [1]) 0 body s = (.error (.user v), s')) :
    match (o.transformError.map fun f => f v : Option (Except Val Val)) with
    | none => Pkg18SsrHydration02.rNode (H.cfg o m) env q (.boundaryF body failed) s = (.error (.user v), s')
    | some (.error x) => (Pkg18SsrHydration02.rNode (H.cfg o m) env q (.boundaryF body failed) s).1 = .error (.user x)
    | some (.ok x) => ∃ (env1 : Env) (s1 : RSt) (a : Nat), env1.vars = env.vars ++ [a] ∧ s1.cells[a]? = some x ∧
        Pkg18SsrHydration02.rNode (H.cfg o m) env q (.boundaryF body failed) s =
          Pkg18SsrHydration02.rFrag (H.cfg o m) env1 [] 0 failed s1 := by
  unfold Pkg18SsrHydration02.rNode Pkg18SsrHydration02.guard
  have ht : (H.cfg o m).tf = o.transformError := rfl
  simp only [h, ht]
  cases o.transformError with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    cases hf : f v with
    | error x => rfl
    | ok x =>
      simp only [Pkg18SsrHydration02.bind_eq]
      refine ⟨{ (env.add s'.cells.length) with tid := s'.tmpls.length },
        { s' with trace := s'.trace ++ [.caught] ++ [.part env.tid (q ++ [2])] ++ [.alloc s'.cells.length x],
                  tmpls := s'.tmpls ++ [failed], cells := s'.cells ++ [x] }, s'.cells.length, rfl, by simp, ?_⟩
      simp only [Pkg18SsrHydration02.bind_apply, Pkg18SsrHydration02.startPart, Pkg18SsrHydration02.alloc]
      rfl

/-- The `transformError` function is not called, and a `failed` snippet not rendered, when the content of the boundary
    does not throw; a boundary without a `failed` snippet propagates the exception, whatever the option is. -/
theorem boundary_no_transform (m : Api.Mode) (env : Env) (q : Pkg18SsrHydration02.Pos) (body failed : Frag) (s s' : RSt) :
    (∀ out, Pkg18SsrHydration02.rFrag (H.cfg o m) env (q ++ [1]) 0 body s = (.ok out, s') →
      Pkg18SsrHydration02.rNode (H.cfg o m) env q (.boundaryF body failed) s = (.ok out, s')) ∧
    (∀ e, Pkg18SsrHydration02.rFrag (H.cfg o m) env (q ++ [1]) 0 body s = (.error e, s') →
      Pkg18SsrHydration02.rNode (H.cfg o m) env q (.boundary body) s = (.error e, s')) := by
  constructor
  · intro out h
    unfold Pkg18SsrHydration02.rNode Pkg18SsrHydration02.guard
    simp only [h]
  · intro e h
    unfold Pkg18SsrHydration02.rNode Pkg18SsrHydration02.guard
    simp only [h]
    cases e <;> rfl

end SvelteSSR.Pkg91AnnexBLegacy15
