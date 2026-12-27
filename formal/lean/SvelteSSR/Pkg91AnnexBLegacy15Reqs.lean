/-
  Annex D.7 (SvelteSSR), package 91-annex-b-legacy-15: the theorems of the requirements
  legacy.api.v4.server-render, legacy.api.render, legacy.api.render.options, legacy.api.render.async and
  legacy.api.server-stubs, for the server of `Pkg91AnnexBLegacy15.lean`. They hold for every component, all
  options, and every program that runs before and after the call.
-/
import SvelteSSR.Pkg91AnnexBLegacy15Server

namespace SvelteSSR.Pkg91AnnexBLegacy15

open SvelteRender.Comp (CMap cget cset ckeys applySets)
open Pkg18SsrHydration02 (Val Param Node Frag World Err M Env)

variable (H : Host)

/-! ## Calls of the static methods -/

/-- The object that a call of the function `k` returns, before anything is read. -/
def newObj (k : Kind) (a : App) (props : Option (List (String × Val))) (opts : Option LOpts) : Obj :=
  { kind := k, app := a, opts := k.passes props opts }

/-- What a call of a function that renders does: it returns a new object, or throws. -/
theorem step_render (S : Srv) (k : Kind) (a : App) (props : Option (List (String × Val))) (opts : Option LOpts)
    (hk : k = .v4 → a.api4 = true) :
    step H S (.render k a props opts) = if cspInvalid (k.passes props opts).csp = true
      then S.add [.threw (.svelte "invalid_csp")]
      else { S with objs := S.objs ++ [newObj k a props opts], log := S.log ++ [.created S.objs.length] } := by
  have : ¬(k = .v4 ∧ a.api4 = false) := fun h => by rw [hk h.1] at h; cases h.2
  simp only [step, this, ite_false, create, newObj]

theorem cspInvalid_iff (c : Option Csp) :
    cspInvalid c = true ↔ ∃ n h, c = some ⟨some n, some h⟩ ∧ n.truthy = true ∧ h.truthy = true := by
  cases c with
  | none => simp [cspInvalid, hashOf, toBool]
  | some c =>
    obtain ⟨n, h⟩ := c
    cases n <;> cases h <;> simp [cspInvalid, hashOf, toBool]
    rename_i n h
    exact ⟨fun ⟨h1, h2⟩ => ⟨n, h, ⟨rfl, rfl⟩, h2, h1⟩, fun ⟨_, _, ⟨e1, e2⟩, h1, h2⟩ => by subst e1; subst e2; exact ⟨h2, h1⟩⟩

/-- **An invalid `csp`** (legacy.api.render.options): the call of the static method `render` of a constructor that
    `asClassComponent` returned throws a runtime error with code `invalid_csp` exactly when its `options` have a `csp`
    whose `hash` and `nonce` are both truthy. Then there is no result, and nothing has been rendered. -/
theorem as_class_csp_invalid (S : Srv) (a : App) (props : Option (List (String × Val))) (opts : Option LOpts) :
    ((step H S (.render .asClass a props opts)).log = S.log ++ [.threw (.svelte "invalid_csp")] ↔
      ∃ x n h, opts = some x ∧ x.csp = some ⟨some n, some h⟩ ∧ n.truthy = true ∧ h.truthy = true) ∧
    ((step H S (.render .asClass a props opts)).log = S.log ++ [.threw (.svelte "invalid_csp")] →
      (step H S (.render .asClass a props opts)).objs = S.objs ∧ (step H S (.render .asClass a props opts)).world = S.world) := by
  rw [step_render H S .asClass a props opts nofun]
  have hc := cspInvalid_iff (Kind.asClass.passes props opts).csp
  by_cases h : cspInvalid (Kind.asClass.passes props opts).csp = true
  · simp only [h, ite_true, Srv.add]
    refine ⟨iff_of_true trivial ?_, fun _ => ⟨trivial, trivial⟩⟩
    obtain ⟨n, h', h1, h2⟩ := hc.mp h
    cases opts with
    | none => simp [Kind.passes] at h1
    | some x => exact ⟨x, n, h', rfl, h1, h2⟩
  · simp only [h, Bool.false_eq_true, ite_false]
    have hl : S.log ++ [Ev.created S.objs.length] ≠ S.log ++ [.threw (.svelte "invalid_csp")] := by simp
    refine ⟨iff_of_false hl ?_, fun e => absurd e hl⟩
    rintro ⟨x, n, h', rfl, h1, h2⟩
    exact h (hc.mpr ⟨n, h', h1, h2⟩)

/-! ## Reading the result -/

/-- What a read of a property adds to the log. -/
theorem step_read {S : Srv} {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (key : Key) :
    (step H S (.read i key)).log = S.log ++ [.read i key (readKey H i ob key S).1] := by
  have hg : (getSync H i ob S).2.log = S.log := by
    rcases getSync_objs H i ob S with e | ⟨w, -, e⟩ <;> rw [e]
  simp only [step, hi]
  cases key
  · show (getSync H i ob S).2.log ++ _ = _; rw [hg]
  · show (getSync H i ob S).2.log ++ _ = _; rw [hg]
  · rfl

/-- The object that a call created is there in every later state. -/
theorem static_obj (S : Srv) (k : Kind) (a : App) (props : Option (List (String × Val))) (opts : Option LOpts)
    (hk : k = .v4 → a.api4 = true) (hc : cspInvalid (k.passes props opts).csp = false) (ops : List Op) :
    ∃ ob, (run H S (.render k a props opts :: ops)).objs[S.objs.length]? = some ob ∧
      ob.kind = k ∧ ob.app = a ∧ ob.opts = k.passes props opts := by
  have h : (step H S (.render k a props opts)).objs[S.objs.length]? = some (newObj k a props opts) := by
    rw [step_render H S k a props opts hk]
    simp [hc]
  obtain ⟨ob, h1, h2⟩ := run_later H ops _ _ _ h
  exact ⟨ob, h1, h2.kind, h2.app, h2.opts⟩

/-- The synchronous result of an object is that of RenderComponent in some state of the modules. -/
theorem getSync_spec {S : Srv} (hs : SyncInv H S) {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) :
    ∃ w, (getSync H i ob S).1 = (perform H ob.opts .sync ob.app (fun _ => none) w).1 := by
  unfold getSync
  split
  · rename_i r hr
    obtain ⟨w, hw⟩ := hs i ob r hi hr
    exact ⟨w, hw.symm⟩
  · exact ⟨S.world, rfl⟩

/-- **The static methods `render` render the component** (legacy.api.v4.server-render, legacy.api.render,
    legacy.api.render.options). Let a program call the static method `render` of a component compiled with
    `componentApi: 4`, or that of a constructor that `asClassComponent` returned, with any `props` and `options`, and let the
    call not throw. In every later state, whatever the program did in between, there is one state `w` of the modules such that
    reading `html` gives what `body`, and reading `head` what `head`, of the result of `render` of `svelte/server` gives for this
    component in `w`, with the props `props`, the context `options.context` and, for `asClassComponent`, the function
    `options.transformError` (`Kind.passes`): the String, or the exception. -/
theorem static_reads (w0 : World) (ops ops' : List Op) (k : Kind) (a : App) (props : Option (List (String × Val)))
    (opts : Option LOpts) (hk : k = .v4 → a.api4 = true) (hc : cspInvalid (k.passes props opts).csp = false) :
    let i := (run H (.init w0) ops).objs.length
    let T := run H (.init w0) (ops ++ .render k a props opts :: ops')
    let o := k.passes props opts
    ∃ w,
      (step H T (.read i .html)).log = T.log ++ [.read i .html
        ((Pkg18SsrHydration02.readKey (H.cfg o .sync) o.base (a.at fun _ => none) (o.world w) .body).1.map .str)] ∧
      (step H T (.read i .head)).log = T.log ++ [.read i .head
        ((Pkg18SsrHydration02.readKey (H.cfg o .sync) o.base (a.at fun _ => none) (o.world w) .head).1.map .str)] := by
  intro i T o
  obtain ⟨ob, h1, h2, h3, h4⟩ := static_obj H (run H (.init w0) ops) k a props opts hk hc ops'
  have hT : T = run H (run H (.init w0) ops) (.render k a props opts :: ops') := run_append H _ _ _
  rw [← hT] at h1
  obtain ⟨w, hw⟩ := getSync_spec H (run_syncInv H w0 _) h1
  rw [h3, h4] at hw
  have hw : (getSync H (run H (.init w0) ops).objs.length ob T).1 = _ := hw
  refine ⟨w, ?_, ?_⟩ <;> rw [step_read H h1, perform_sync] <;> simp only [readKey, hw] <;>
    cases (perform H (k.passes props opts) .sync a (fun _ => none) w).1 <;> rfl

/-- **The `css` property** (legacy.api.render): reading it on an object of `asClassComponent` gives `{ code: '', map: null }`
    in every state, also when the render fails, and renders nothing. -/
theorem as_class_css {S : Srv} {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (hk : ob.kind = .asClass) :
    step H S (.read i .css) = S.add [.read i .css (.ok (.css ⟨""⟩))] := by
  simp only [step, hi, readKey, hk]

/-- An object whose synchronous render succeeded gives the same Strings in every later state. -/
theorem kept {S : Srv} {i : Nat} {ob : Obj} {r : RenderOut} (hi : S.objs[i]? = some ob) (hr : ob.sync = some r) (ops : List Op) :
    let T := run H S ops
    (step H T (.read i .html)).log = T.log ++ [.read i .html (.ok (.str r.body))] ∧
    (step H T (.read i .head)).log = T.log ++ [.read i .head (.ok (.str r.head))] := by
  intro T
  obtain ⟨ob', h1, h2⟩ := run_later H ops S i ob hi
  constructor <;> refine (step_read H h1 _).trans ?_ <;> simp only [readKey, getSync, h2.sync r hr, Except.map] <;> rfl

/-- **One render** (legacy.api.render, api.render.result): once a read of `html` or `head` has given a String, all the reads of
    both properties in every later state give the `body` and the `head` of the same render. -/
theorem reads_one_render {S : Srv} {i : Nat} {ob : Obj} {r : RenderOut} (hi : S.objs[i]? = some ob)
    (hr : (getSync H i ob S).1 = .ok r) (key : Key) (hkey : key ≠ .css) (ops : List Op) :
    let T := run H (step H S (.read i key)) ops
    (step H S (.read i .html)).log = S.log ++ [.read i .html (.ok (.str r.body))] ∧
    (step H S (.read i .head)).log = S.log ++ [.read i .head (.ok (.str r.head))] ∧
    (step H T (.read i .html)).log = T.log ++ [.read i .html (.ok (.str r.body))] ∧
    (step H T (.read i .head)).log = T.log ++ [.read i .head (.ok (.str r.head))] := by
  intro T
  have hs : ∃ ob', (step H S (.read i key)).objs[i]? = some ob' ∧ ob'.sync = some r := by
    have h1 : (step H S (.read i key)).objs = (getSync H i ob S).2.objs := by
      simp only [step, hi]
      cases key
      · rfl
      · rfl
      · exact absurd rfl hkey
    rw [h1]
    unfold getSync at hr ⊢
    split
    · rename_i x hx
      simp only [hx, Except.ok.injEq] at hr
      subst hr
      exact ⟨ob, hi, hx⟩
    · rename_i hx
      simp only [hx] at hr
      exact ⟨_, set_get _ hi, by simp only [hr]; rfl⟩
  obtain ⟨ob', h1, h2⟩ := hs
  refine ⟨?_, ?_, kept H h1 h2 ops⟩ <;> rw [step_read H hi] <;> simp [readKey, hr, Except.map]

/-! ## The options in the render -/

/-- **The context** (legacy.api.v4.server-render, legacy.api.render): in the render of a call of either static method, each
    `getContext`, `hasContext` and `getAllContexts` call of an instance `p` reads the entries of `options.context`, or none
    without `options` or `context`, with the `setContext` calls of `p` and its ancestors so far applied to them. -/
theorem static_context (k : Kind) (props : Option (List (String × Val))) (opts : Option LOpts) (m : Api.Mode) (a : App)
    (σ : Store) (w : World) (pre post : List Pkg18SsrHydration02.Ev) (p : Pkg18SsrHydration02.IPath) :
    let o := k.passes props opts
    let tr := (Pkg18SsrHydration02.content (H.cfg o m) o.base (a.at σ) (o.world w)).2.trace
    let entries := applySets (Pkg18SsrHydration02.setsFor p pre) ((opts.bind (·.context)).getD [])
    (∀ x r, tr = pre ++ .getCtx p x r :: post → r = cget x entries) ∧
    (∀ x b, tr = pre ++ .hasCtx p x b :: post → b = (cget x entries).isSome) ∧
    (∀ ks, tr = pre ++ .ctxKeys p ks :: post → ks = ckeys entries) := by
  have h : (k.passes props opts).context = opts.bind (·.context) := by cases k <;> cases opts <;> rfl
  have := render_context H (k.passes props opts) m a σ w pre post p
  rwa [h] at this

/-- **The props** (legacy.api.v4.server-render, legacy.api.render): the root instance of the render of a call of either
    static method receives `props`: each prop that it declares has the value that the caller gave, unless this is undefined and
    the prop has a fallback. -/
theorem static_props (k : Kind) (props : Option (List (String × Val))) (opts : Option LOpts) (params : List Param)
    (env env' : Env) (s s' : RSt)
    (h : Pkg18SsrHydration02.rParams (k.passes props opts).base.props [] env params s = (.ok env', s')) (i : Nat) (d : Param)
    (hd : params[i]? = some d) (hv : ((props.getD []).reverse.lookup d.name).getD .undef ≠ .undef ∨ d.fallback = none) :
    ∃ a, env'.vars[env.vars.length + i]? = some a ∧
      .alloc a (((props.getD []).reverse.lookup d.name).getD .undef) ∈ s'.trace := by
  have hp : (k.passes props opts).props = props := by cases k <;> rfl
  have := render_props (k.passes props opts) params env env' s s' h i d hd
  simp only [ROpts.given, hp] at this
  exact this hv

/-- **`options.transformError`** (legacy.api.render.options): in the render of a call of the static method `render` of
    `asClassComponent`, in either mode, when the content of a boundary with a `failed` snippet throws `v`: with a function
    `transformError` that returns `x` for `v`, the boundary is the `failed` snippet, whose parameter is `x`; with one that
    throws `x`, the boundary throws `x`; without one, the exception propagates. -/
theorem as_class_transform (props : Option (List (String × Val))) (opts : Option LOpts) (m : Api.Mode) (env : Env)
    (q : Pkg18SsrHydration02.Pos) (body failed : Frag) (s s' : RSt) (v : Val) :
    let C := H.cfg (Kind.asClass.passes props opts) m
    Pkg18SsrHydration02.rFrag C env (q ++ [1]) 0 body s = (.error (.user v), s') →
    match ((opts.bind (·.transformError)).map fun f => f v : Option (Except Val Val)) with
    | none => Pkg18SsrHydration02.rNode C env q (.boundaryF body failed) s = (.error (.user v), s')
    | some (.error x) => (Pkg18SsrHydration02.rNode C env q (.boundaryF body failed) s).1 = .error (.user x)
    | some (.ok x) => ∃ (env1 : Env) (s1 : RSt) (a : Nat), env1.vars = env.vars ++ [a] ∧ s1.cells[a]? = some x ∧
        Pkg18SsrHydration02.rNode C env q (.boundaryF body failed) s = Pkg18SsrHydration02.rFrag C env1 [] 0 failed s1 := by
  intro C h
  have ht : (Kind.asClass.passes props opts).transformError = opts.bind (·.transformError) := by cases opts <;> rfl
  have := boundary_transform H (Kind.asClass.passes props opts) m env q body failed s s' v h
  rwa [ht] at this

/-! ## `then` without async mode -/

/-- The object with which the first function of `then` is called. -/
def gotOf (r : RenderOut) (hashes : Option (List String)) : Got :=
  { html := some r.body, head := r.head, css := some ⟨""⟩, hashes }

theorem step_then_sync (hm : H.asyncMode = false) {S : Srv} {i : Nat} {ob : Obj} (b : Bool) :
    (thenCall H b i ob S).log = S.log ++ [.thenned i S.calls, match (getSync H i ob S).1 with
      | .ok x => .called i S.calls (.ok (ob.kind.payload false x))
      | .error e => if b = true then .called i S.calls (.error e) else .thenThrew i S.calls e] ∧
    (thenCall H b i ob S).objs = (getSync H i ob S).2.objs := by
  unfold thenCall
  simp only [hm, ite_true, Srv.add]
  unfold getSync
  split
  · simp
  · cases (perform H ob.opts .sync ob.app (fun _ => none) S.world).1 <;> simp

/-- **`then` calls its function with the same `html`, `head` and `css`** (legacy.api.render), without async mode. In any state
    in which the synchronous render of an object of `asClassComponent` succeeds (or has succeeded) with `r`, so that reading `html`
    and `head` gives `r.body` and `r.head`: `then(onfulfilled)`, and awaiting the object, call the function once, with an object
    whose `html` is `r.body`, whose `head` is `r.head` and whose `css` is `{ code: '', map: null }`; and in every later state
    reading the object gives these values. -/
theorem as_class_then (hm : H.asyncMode = false) {S : Srv} {i : Nat} {ob : Obj} {r : RenderOut} (hi : S.objs[i]? = some ob)
    (hk : ob.kind = .asClass) (hr : (getSync H i ob S).1 = .ok r) (op : Op) (hop : op = .then i ∨ op = .await i) (ops : List Op) :
    let T := run H (step H S op) ops
    (step H S (.read i .html)).log = S.log ++ [.read i .html (.ok (.str r.body))] ∧
    (step H S (.read i .head)).log = S.log ++ [.read i .head (.ok (.str r.head))] ∧
    (step H S op).log = S.log ++ [.thenned i S.calls, .called i S.calls (.ok (gotOf r none))] ∧
    (step H T (.read i .html)).log = T.log ++ [.read i .html (.ok (.str r.body))] ∧
    (step H T (.read i .head)).log = T.log ++ [.read i .head (.ok (.str r.head))] := by
  intro T
  have hs : ∃ b, step H S op = thenCall H b i ob S := by
    rcases hop with rfl | rfl <;> simp only [step, hi] <;> exact ⟨_, rfl⟩
  obtain ⟨b, hs⟩ := hs
  obtain ⟨h1, h2⟩ := step_then_sync H hm (S := S) (i := i) (ob := ob) b
  have h3 : ∃ ob', (getSync H i ob S).2.objs[i]? = some ob' ∧ ob'.sync = some r := by
    unfold getSync at hr ⊢
    split
    · rename_i x hx
      simp only [hx, Except.ok.injEq] at hr
      subst hr
      exact ⟨ob, hi, hx⟩
    · rename_i hx
      simp only [hx] at hr
      exact ⟨_, set_get _ hi, by simp only [hr]; rfl⟩
  obtain ⟨ob', h3, h4⟩ := h3
  have hread : ∀ key, (step H S (.read i key)).log = S.log ++ [.read i key (readKey H i ob key S).1] := step_read H hi
  refine ⟨?_, ?_, ?_, kept H (S := step H S op) (by rw [hs, h2]; exact h3) h4 ops⟩
  · rw [hread]; simp [readKey, hr, Except.map]
  · rw [hread]; simp [readKey, hr, Except.map]
  · rw [hs, h1, hr, hk]; rfl

/-- **A failed render without async mode** (legacy.api.render): when the synchronous render throws `e`, `then` calls its second
    function with `e`, or throws `e` itself; awaiting the object rejects with `e`. -/
theorem as_class_then_fails (hm : H.asyncMode = false) {S : Srv} {i : Nat} {ob : Obj} {e : Exc} (hi : S.objs[i]? = some ob)
    (hr : (getSync H i ob S).1 = .error e) :
    ((step H S (.then i)).log = S.log ++ [.thenned i S.calls, .called i S.calls (.error e)] ∨
      (step H S (.then i)).log = S.log ++ [.thenned i S.calls, .thenThrew i S.calls e]) ∧
    (step H S (.await i)).log = S.log ++ [.thenned i S.calls, .called i S.calls (.error e)] := by
  simp only [step, hi]
  rw [(step_then_sync H hm _).1, (step_then_sync H hm _).1, hr]
  refine ⟨?_, by simp⟩
  cases H.thenThrows <;> simp

/-! ## `then` in async mode -/

/-- `x` is before `y` in the list. -/
def Before {α : Type} (x y : α) (l : List α) : Prop := ∃ a b c, l = a ++ x :: b ++ y :: c

theorem before_filter {α : Type} {p : α → Bool} {x y : α} {l : List α} (h : Before x y (l.filter p)) : Before x y l := by
  obtain ⟨a, b, c, h⟩ := h
  rw [List.append_assoc] at h
  obtain ⟨l1, l2, rfl, -, h2⟩ := List.filter_eq_append_iff.mp h
  obtain ⟨m1, m2, rfl, -, -, h3⟩ := List.filter_eq_cons_iff.mp h2
  obtain ⟨n1, n2, rfl, -, h4⟩ := List.filter_eq_append_iff.mp h3
  obtain ⟨o1, o2, rfl, -, -, -⟩ := List.filter_eq_cons_iff.mp h4
  exact ⟨l1 ++ m1, n1 ++ o1, o2, by simp⟩

/-- Whether the event is the call of a function of the call number `k` of `then` on the object `i`. -/
def Ev.isCall (i k : Nat) : Ev → Bool
  | .called j n _ | .thenThrew j n _ => j == i && n == k
  | _ => false

theorem firstOpen_awaits {σ : Store} : ∀ {ss : List AStmt} {pre : List Pkg18SsrHydration02.Stmt} {p : Nat},
    firstOpen σ ss = some (pre, p) → .await p ∈ ss ∧ σ p = none
  | [], _, _, h => by cases h
  | .sync s :: ss, pre, p, h => by
    simp only [firstOpen, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, h, -, rfl⟩ := h
    obtain ⟨h1, h2⟩ := firstOpen_awaits (pre := x.1) (p := x.2) h
    exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | .await q :: ss, pre, p, h => by
    unfold firstOpen at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, h, -, rfl⟩ := h
      obtain ⟨h1, h2⟩ := firstOpen_awaits (pre := x.1) (p := x.2) h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · cases h
    · cases h; exact ⟨List.mem_cons_self .., ‹_›⟩

/-- A render waits only for a promise that its script awaits and that has not settled. -/
theorem waitsFor_awaits {o : ROpts} {a : App} {σ : Store} {w : World} {p : Nat} (h : waitsFor H o a σ w = some p) :
    .await p ∈ a.script ∧ σ p = none := by
  unfold waitsFor at h
  split at h
  · cases h
  · split at h
    · cases h; exact firstOpen_awaits ‹_›
    · cases h

/-! ### A complete render does not depend on the other promises -/

theorem scriptAt_open {σ σ' : Store} (hσ : σ.Le σ') : ∀ ss : List AStmt,
    match firstOpen σ ss with
    | none => scriptAt σ' ss = scriptAt σ ss
    | some (pre, _) => ∃ t t', scriptAt σ ss = pre ++ t ∧ scriptAt σ' ss = pre ++ t'
  | [] => rfl
  | .sync s :: ss => by
    have := scriptAt_open hσ ss
    simp only [firstOpen, scriptAt]
    cases h : firstOpen σ ss with
    | none => simp only [h] at this; simp only [Option.map_none, this]
    | some x =>
      simp only [h] at this
      obtain ⟨t, t', h1, h2⟩ := this
      exact ⟨t, t', by simp [h1], by simp [h2]⟩
  | .await p :: ss => by
    have := scriptAt_open hσ ss
    simp only [firstOpen, scriptAt]
    cases hp : σ p with
    | none => exact ⟨_, _, rfl, rfl⟩
    | some r =>
      rw [hσ p r hp]
      cases r with
      | error e => rfl
      | ok v =>
        cases h : firstOpen σ ss with
        | none => simp only [h] at this; simp only [Option.map_none, this]
        | some x =>
          simp only [h] at this
          obtain ⟨t, t', h1, h2⟩ := this
          exact ⟨t, t', by simp [h1], by simp [h2]⟩

theorem rScript_append (C : Pkg18SsrHydration02.Cfg) (rest : List Pkg18SsrHydration02.Stmt) :
    ∀ (pre : List Pkg18SsrHydration02.Stmt) (env : Env), Pkg18SsrHydration02.rScript C env (pre ++ rest) =
      M.bind (Pkg18SsrHydration02.rScript C env pre) fun env => Pkg18SsrHydration02.rScript C env rest
  | [], env => by
    simp only [List.nil_append, Pkg18SsrHydration02.rScript, Pkg18SsrHydration02.pure_eq, Pkg18SsrHydration02.pure_bind]
  | st :: pre, env => by
    have ih := rScript_append C rest pre
    cases st <;> simp only [List.cons_append, Pkg18SsrHydration02.rScript, Pkg18SsrHydration02.bind_eq,
      Pkg18SsrHydration02.bind_assoc, ih]
    cases C.hydrErr <;> simp only [Pkg18SsrHydration02.bind_assoc, Pkg18SsrHydration02.raise_bind]

/-- When the declared props or the statements `pre` throw, neither the statements after them nor the template are reached. -/
theorem instBody_prefix (C : Pkg18SsrHydration02.Cfg) (hf : C.fuel ≠ 0) (path : Pkg18SsrHydration02.IPath) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)) (params : List Param)
    (pre rest : List Pkg18SsrHydration02.Stmt) (body : Frag) (id : Nat) (s : RSt) (e : Err)
    (h : (Pkg18SsrHydration02.instBody C path inHead props binds params pre .nil id s).1 = .error e) :
    Pkg18SsrHydration02.instBody C path inHead props binds params (pre ++ rest) body id s =
      Pkg18SsrHydration02.instBody C path inHead props binds params pre .nil id s := by
  unfold Pkg18SsrHydration02.instBody at h ⊢
  simp only [Pkg18SsrHydration02.bind_eq, Pkg18SsrHydration02.pure_eq, rScript_append, Pkg18SsrHydration02.bind_assoc] at h ⊢
  rcases h1 : Pkg18SsrHydration02.rParams props binds { path := id :: path, inHead := inHead } params s with ⟨_ | env, s1⟩
  · rw [Pkg18SsrHydration02.bind_error h1, Pkg18SsrHydration02.bind_error h1]
  · rw [Pkg18SsrHydration02.bind_ok h1] at h ⊢
    rw [Pkg18SsrHydration02.bind_ok h1]
    rcases h2 : Pkg18SsrHydration02.rScript C env pre s1 with ⟨_ | env', s2⟩
    · rw [Pkg18SsrHydration02.bind_error h2, Pkg18SsrHydration02.bind_error h2]
    · rw [Pkg18SsrHydration02.bind_ok h2] at h
      exfalso
      cases hn : C.fuel with
      | zero => exact hf hn
      | succ n =>
        rw [hn] at h
        simp only [Pkg18SsrHydration02.settle, Pkg18SsrHydration02.rFrag, Pkg18SsrHydration02.bind_eq, Pkg18SsrHydration02.pure_eq,
          Pkg18SsrHydration02.bind_apply, Pkg18SsrHydration02.pure_apply, Pkg18SsrHydration02.startRender,
          Pkg18SsrHydration02.readSettled, Pkg18SsrHydration02.St.emit, ite_true, Pkg18SsrHydration02.readFinals] at h
        cases h

/-- **The rendering is complete** (legacy.api.render.async): when a render waits for no promise, its outcome is the one that it would have if any
    number of the other promises had settled too, with any outcomes: nothing that it has not waited for has a part in it. (`fuel ≠ 0`: a
    template is rendered at least once.) -/
theorem complete_final (hf : H.fuel ≠ 0) (o : ROpts) (a : App) (σ σ' : Store) (w : World) (hσ : σ.Le σ')
    (h : waitsFor H o a σ w = none) : (perform H o .async a σ' w).1 = (perform H o .async a σ w).1 := by
  have hs := scriptAt_open hσ a.script
  unfold waitsFor at h
  cases hp : firstOpen σ a.script with
  | none =>
    simp only [hp] at hs
    simp only [perform, App.at, hs]
  | some x =>
    obtain ⟨pre, p⟩ := x
    simp only [hp] at hs h
    obtain ⟨t, t', h1, h2⟩ := hs
    split at h
    · cases h
    · rename_i e he
      have key : ∀ (t : List Pkg18SsrHydration02.Stmt) (body : Frag),
          Pkg18SsrHydration02.content (H.cfg o .async) o.base (.mk a.params (pre ++ t) body a.css) (o.world w) =
            Pkg18SsrHydration02.content (H.cfg o .async) o.base (.mk a.params pre .nil a.css) (o.world w) := by
        intro t body
        unfold Pkg18SsrHydration02.content at he ⊢
        rw [Pkg18SsrHydration02.rComp_eq] at he ⊢
        rw [Pkg18SsrHydration02.rComp_eq]
        have hi : ∃ e, (Pkg18SsrHydration02.instBody (H.cfg o .async) [] false o.base.props [] a.params pre .nil
            (Pkg18SsrHydration02.St.init o.base (o.world w)).nInst
            (((Pkg18SsrHydration02.St.init o.base (o.world w)).enter a.css).emit
              (.inst [(Pkg18SsrHydration02.St.init o.base (o.world w)).nInst] a.css none))).1 = .error e := by
          unfold Pkg18SsrHydration02.withInst at he
          rcases hx : Pkg18SsrHydration02.instBody (H.cfg o .async) [] false o.base.props [] a.params pre .nil
            (Pkg18SsrHydration02.St.init o.base (o.world w)).nInst
            (((Pkg18SsrHydration02.St.init o.base (o.world w)).enter a.css).emit
              (.inst [(Pkg18SsrHydration02.St.init o.base (o.world w)).nInst] a.css none)) with ⟨e' | y, s'⟩
          · exact ⟨e', rfl⟩
          · rw [hx] at he; cases he
        obtain ⟨e', hi⟩ := hi
        unfold Pkg18SsrHydration02.withInst
        rw [instBody_prefix (H.cfg o .async) hf [] false o.base.props [] a.params pre t body _ _ e' hi]
      simp only [perform, renderCsp, completionCsp, App.at, h1, h2, key]

theorem filter_once {α : Type} (f : Nat → α) (p : α → Bool) (k : Nat) (hp : ∀ n, p (f n) = (n == k)) :
    ∀ {ks : List Nat}, ks.Nodup → k ∈ ks → (ks.map f).filter p = [f k]
  | n :: ks, hn, hk => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.filter_cons, hp]
    by_cases e : n = k
    · subst e
      have : (ks.map f).filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
        rw [hp]
        simp only [beq_iff_eq]
        rintro rfl
        exact hn.1 hm
      simp [this]
    · rcases List.mem_cons.mp hk with h | h
      · exact absurd h.symm e
      · have : (n == k) = false := by simpa using e
        simp only [this, Bool.false_eq_true, ite_false]
        exact filter_once f p k hp hn.2 h

theorem filter_none {α : Type} (f : Nat → α) (p : α → Bool) (k : Nat) (hp : ∀ n, p (f n) = (n == k)) {ks : List Nat}
    (hk : k ∉ ks) : (ks.map f).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  rw [hp]
  simp only [beq_iff_eq]
  rintro rfl
  exact hk hm

theorem filter_pairs (i k : Nat) (c : Except Exc Got) : ∀ ks : List Nat,
    (ks.flatMap fun n => [Ev.thenned i n, .called i n c]).filter (Ev.isCall i k) =
      (ks.map fun n => Ev.called i n c).filter (Ev.isCall i k)
  | [] => rfl
  | n :: ks => by
    have := filter_pairs i k c ks
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append, List.filter_cons, this]
    simp [Ev.isCall]

theorem isCall_filter (i k : Nat) (l : List Ev) : (l.filter (Ev.on i)).filter (Ev.isCall i k) = l.filter (Ev.isCall i k) := by
  rw [List.filter_filter]
  congr 1
  funext e
  cases e <;> simp [Ev.isCall, Ev.on]
  all_goals intro h _; exact h

/-- **`then` waits for the asynchronous rendering** (legacy.api.render.async, api.render.thenable). In async mode, in every state of the
    server, for every call number `k` of `then` (or `await`) on the object `i` that a program has made:

    * either the asynchronous rendering is not complete: it waits for a promise that a script awaits and that has not settled; no
      function of the call has been called;
    * or it completed, with the outcome `r` of RenderComponent for the component and the options of the object, when it did not wait for
      a promise any more; and since then exactly one function of the call has been called, once: the first one with the object for the
      result, or the second one with the reason. -/
theorem then_async (hm : H.asyncMode = true) (w0 : World) (ops : List Op) (i k : Nat) :
    let S := run H (.init w0) ops
    .thenned i k ∈ S.log → ∃ ob, S.objs[i]? = some ob ∧
      ((∃ p, .await p ∈ ob.app.script ∧ S.σ p = none ∧ S.log.filter (Ev.isCall i k) = [] ∧ ∀ r, .rendered i r ∉ S.log) ∨
        ∃ r, Completed H S.σ ob r ∧ S.log.filter (Ev.isCall i k) = [.called i k (r.map (ob.kind.payload true))] ∧
          Before (.rendered i r) (.called i k (r.map (ob.kind.payload true))) S.log) := by
  intro S hk
  have hI : Inv H S := run_inv H hm w0 ops
  have hk' : .thenned i k ∈ S.log.filter (Ev.on i) := List.mem_filter.mpr ⟨hk, by simp [Ev.on]⟩
  have hlt : i < S.objs.length := by
    rcases Nat.lt_or_ge i S.objs.length with h | h
    · exact h
    · rw [hI.out i h] at hk'; cases hk'
  obtain ⟨ob, hi⟩ : ∃ ob, S.objs[i]? = some ob := ⟨_, List.getElem?_eq_getElem hlt⟩
  refine ⟨ob, hi, ?_⟩
  have hs := hI.shape i ob hi
  have hf : ∀ (c : Except Exc Got) (n : Nat), Ev.isCall i k (.called i n c) = (n == k) := fun c n => by simp [Ev.isCall]
  have ht : ∀ ks : List Nat, (ks.map (Ev.thenned i)).filter (Ev.isCall i k) = [] := fun ks => by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp ha
    simp [Ev.isCall]
  cases hp : ob.prom with
  | idle =>
    simp only [Shape, hp] at hs
    rw [hs] at hk'; cases hk'
  | waiting ks =>
    simp only [Shape, hp] at hs
    obtain ⟨w, p, hw⟩ := hI.waits i ob ks hi hp
    obtain ⟨h1, h2⟩ := waitsFor_awaits H hw
    refine .inl ⟨p, h1, h2, by rw [← isCall_filter, hs, ht], fun r hr => ?_⟩
    have : .rendered i r ∈ S.log.filter (Ev.on i) := List.mem_filter.mpr ⟨hr, by simp [Ev.on]⟩
    rw [hs] at this
    simp at this
  | done r =>
    simp only [Shape, hp] at hs
    obtain ⟨ks, ks', hs⟩ := hs
    refine .inr ⟨r, hI.done i ob r hi hp, ?_, ?_⟩
    · -- the numbers of the calls on this object are different
      have hnum : (S.log.filter (Ev.on i)).filterMap Ev.number = ks ++ ks' := by
        rw [hs]
        have e1 : ∀ l : List Nat, (l.map (Ev.thenned i)).filterMap Ev.number = l := fun l => by
          induction l <;> simp_all [Ev.number]
        have e2 : ∀ (c : Except Exc Got) (l : List Nat), (l.flatMap fun n => [Ev.thenned i n, .called i n c]).filterMap Ev.number = l :=
          fun c l => by
            induction l with
            | nil => rfl
            | cons n l ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filterMap_cons, Ev.number, ih]
        simp only [List.filterMap_append, List.filterMap_cons, Ev.number, e1, e2, number_map_called, List.nil_append]
      have hnd : (ks ++ ks').Nodup := by
        rw [← hnum]
        exact hI.nodup.sublist (List.filter_sublist.filterMap _)
      have hmem : k ∈ ks ++ ks' := by
        rw [← hnum]
        exact List.mem_filterMap.mpr ⟨_, hk', rfl⟩
      rw [List.nodup_append] at hnd
      rw [← isCall_filter, hs, List.filter_append, ht, List.filter_cons]
      simp only [Ev.isCall, Bool.false_eq_true, ite_false, List.nil_append, List.filter_append]
      rw [filter_pairs]
      rcases List.mem_append.mp hmem with h | h
      · rw [filter_once _ _ k (hf _) hnd.1 h, filter_none _ _ k (hf _) (fun h' => hnd.2.2 k h k h' rfl)]
        rfl
      · rw [filter_once _ _ k (hf _) hnd.2.1 h, filter_none _ _ k (hf _) (fun h' => hnd.2.2 k h' k h rfl)]
        rfl
    · apply before_filter (p := Ev.on i)
      rw [hs] at hk' ⊢
      have hin : Ev.called i k (r.map (ob.kind.payload true)) ∈ ks.map (fun k => Ev.called i k (r.map (ob.kind.payload true))) ++
          ks'.flatMap fun k => [.thenned i k, .called i k (r.map (ob.kind.payload true))] := by
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap, reduceCtorEq, false_or, Ev.thenned.injEq,
          true_and, exists_eq_right, List.not_mem_nil, or_false, and_false, exists_false] at hk'
        rcases hk' with h | ⟨n, h, rfl⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨k, h, rfl⟩)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, h, by simp⟩)
      obtain ⟨b, c, hbc⟩ := List.append_of_mem hin
      exact ⟨ks.map (.thenned i), b, c, by rw [hbc]; simp⟩

/-- **Awaiting an object of `asClassComponent` in async mode** (legacy.api.render.async). When every promise that the script of the
    component awaits has settled, each call of `then(onfulfilled, onrejected)` on the object has called exactly one of the two, once, after
    the rendering completed: `onfulfilled` with the object `{ html, head, css: { code: '', map: null }, hashes }`, where `html` is the `body`,
    `head` the `head` and `hashes` the CSP hashes of the result of RenderComponent in async mode with the component and the options of the
    object; or, if this fails, `onrejected` with the reason. -/
theorem as_class_then_async (hm : H.asyncMode = true) (w0 : World) (ops : List Op) (i k : Nat) (ob : Obj)
    (hi : (run H (.init w0) ops).objs[i]? = some ob) (hk : ob.kind = .asClass) (hc : .thenned i k ∈ (run H (.init w0) ops).log)
    (hσ : ∀ p, .await p ∈ ob.app.script → (run H (.init w0) ops).σ p ≠ none) :
    ∃ σ w, σ.Le (run H (.init w0) ops).σ ∧ waitsFor H ob.opts ob.app σ w = none ∧
      (∀ r, (perform H ob.opts .async ob.app σ w).1 = .ok r →
        (run H (.init w0) ops).log.filter (Ev.isCall i k) = [.called i k (.ok (gotOf r (some r.hashes)))]) ∧
      (∀ e, (perform H ob.opts .async ob.app σ w).1 = .error e →
        (run H (.init w0) ops).log.filter (Ev.isCall i k) = [.called i k (.error e)]) := by
  obtain ⟨ob', h1, h2⟩ := then_async H hm w0 ops i k hc
  rw [hi] at h1
  cases h1
  rcases h2 with ⟨p, h3, h4, -⟩ | ⟨r, ⟨σ, w, h3, h4, h5⟩, h6, -⟩
  · exact absurd h4 (hσ p h3)
  · refine ⟨σ, w, h3, h4, fun x hx => ?_, fun e he => ?_⟩
    · rw [h6, ← h5, hx, hk]; rfl
    · rw [h6, ← h5, he]; rfl

/-- **The hashes and the script** (legacy.api.render.async, legacy.api.render.options, api.render.hashes): when the asynchronous rendering
    for a call of `asClassComponent(C).render(props, options)` succeeds with `r`, the hydratable table of the render has entries
    or not. If it has, the `head` starts with the `script` element that is made with the nonce and the hash of `options.csp`, and
    `r.hashes` is the hash of its text when `options.csp.hash` is truthy and is empty otherwise; if it has none, there is no hash. -/
theorem as_class_hashes (props : Option (List (String × Val))) (opts : Option LOpts) (a : App) (σ : Store) (w : World) (r : RenderOut)
    (h : (perform H (Kind.asClass.passes props opts) .async a σ w).1 = .ok r) :
    let c := opts.bind (·.csp)
    ∃ s : RSt, s = (Pkg18SsrHydration02.content (H.cfg (Kind.asClass.passes props opts) .async) (Kind.asClass.passes props opts).base
        (a.at σ) ((Kind.asClass.passes props opts).world w)).2 ∧
      ((s.hydr = [] ∧ r.hashes = []) ∨
        (s.hydr ≠ [] ∧
          (∃ more, r.head = String.ofList (serList [Hydratable.scriptElem (L := Unit) H.Z (nonceOf c) (hashOf c) s.hydr]) ++ more) ∧
          r.hashes = if hashOf c = true then
            [Pkg18SsrHydration01.cspHash H.digest (String.ofList (Hydratable.scriptText H.Z s.hydr))] else [])) := by
  intro c
  have hc : (Kind.asClass.passes props opts).csp = c := by cases opts <;> rfl
  obtain ⟨out, s, h1, -, h2⟩ := perform_async H (Kind.asClass.passes props opts) h
  refine ⟨s, by rw [h1], ?_⟩
  rw [hc] at h2
  rcases h2 with ⟨h3, -, h4⟩ | ⟨h3, h4, h5⟩
  · exact .inl ⟨h3, h4⟩
  · exact .inr ⟨h3, ⟨_, h4⟩, h5⟩

/-- **`then` gives what the properties give, also in async mode** (legacy.api.render), when the component has no asynchronous work: neither
    `await` in its script nor calls of `hydratable`. The first call of `then` on a new object of `asClassComponent` calls its function at
    once: with the `html`, `head` and `css` that reading the object in this state gives, and no hashes; or, when reading throws, the second
    function with the exception. -/
theorem as_class_then_quiet (hm : H.asyncMode = true) {S : Srv} {i : Nat} {ob : Obj} (hi : S.objs[i]? = some ob) (hk : ob.kind = .asClass)
    (hq : ob.app.quiet = true) (hs : ob.sync = none) (hp : ob.prom = .idle) (op : Op) (hop : op = .then i ∨ op = .await i) :
    (∀ r, (getSync H i ob S).1 = .ok r →
      (step H S (.read i .html)).log = S.log ++ [.read i .html (.ok (.str r.body))] ∧
      (step H S (.read i .head)).log = S.log ++ [.read i .head (.ok (.str r.head))] ∧
      (step H S op).log = S.log ++ [.thenned i S.calls, .rendered i (.ok r), .called i S.calls (.ok (gotOf r (some [])))]) ∧
    (∀ e, (getSync H i ob S).1 = .error e →
      (step H S op).log = S.log ++ [.thenned i S.calls, .rendered i (.error e), .called i S.calls (.error e)]) := by
  obtain ⟨b, hst⟩ : ∃ b, step H S op = thenCall H b i ob S := by
    rcases hop with rfl | rfl <;> simp only [step, hi] <;> exact ⟨_, rfl⟩
  have hg : (getSync H i ob S).1 = (perform H ob.opts .sync ob.app (fun _ => none) S.world).1 := by unfold getSync; rw [hs]
  obtain ⟨h1, h2⟩ := quiet_modes H ob.opts ob.app hq S.σ (fun _ => none) S.world S.world
  have hl : (step H S op).log = S.log ++ [.thenned i S.calls, .rendered i (getSync H i ob S).1,
      .called i S.calls ((getSync H i ob S).1.map (ob.kind.payload true))] := by
    rw [hst]
    unfold thenCall
    simp only [hm, Bool.true_eq_false, ite_false, hp]
    unfold advance
    simp only [set_get _ hi, h1, h2, hg]
    simp
  refine ⟨fun r hr => ?_, fun e he => by rw [hl, he]; rfl⟩
  have hh : r.hashes = [] := sync_hashes H ob.opts (hg ▸ hr)
  refine ⟨?_, ?_, ?_⟩
  · rw [step_read H hi]; simp [readKey, hr, Except.map]
  · rw [step_read H hi]; simp [readKey, hr, Except.map]
  · rw [hl, hr, hk, ← hh]; rfl

/-! ## `then` of the method of `componentApi: 4`, and stateless components -/

/-- The object with which the first function of `then` is called for a result of the method of `componentApi: 4`: that of the render
    result of `svelte/server`, with `html` outside async mode only (api.render.html-alias, api.render.html-deprecated). -/
def gotV4 (async : Bool) (r : RenderOut) : Got :=
  { html := if async then none else some r.body, head := r.head, css := none, hashes := some r.hashes, body := some r.body }

/-- **`then` of the method of `componentApi: 4` without async mode** (legacy.api.v4.server-render, api.render.thenable): when the
    synchronous render succeeds (or has succeeded) with `r`, `then` and `await` call their first function once, with the `head`,
    `body` and `html` that reading the object gives. -/
theorem v4_then (hm : H.asyncMode = false) {S : Srv} {i : Nat} {ob : Obj} {r : RenderOut} (hi : S.objs[i]? = some ob)
    (hk : ob.kind = .v4) (hr : (getSync H i ob S).1 = .ok r) (op : Op) (hop : op = .then i ∨ op = .await i) :
    (step H S (.read i .html)).log = S.log ++ [.read i .html (.ok (.str r.body))] ∧
    (step H S (.read i .head)).log = S.log ++ [.read i .head (.ok (.str r.head))] ∧
    (step H S op).log = S.log ++ [.thenned i S.calls, .called i S.calls (.ok (gotV4 false r))] := by
  obtain ⟨b, hs⟩ : ∃ b, step H S op = thenCall H b i ob S := by
    rcases hop with rfl | rfl <;> simp only [step, hi] <;> exact ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [step_read H hi]; simp [readKey, hr, Except.map]
  · rw [step_read H hi]; simp [readKey, hr, Except.map]
  · rw [hs, (step_then_sync H hm b).1, hr, hk]; rfl

/-- **Awaiting the result of the method of `componentApi: 4` in async mode** (legacy.api.v4.server-render, api.render.thenable): when
    every promise that the script awaits has settled, each call of `then` has called exactly one of its functions, once: the first one with
    the `head`, the `body` and the hashes of the result of RenderComponent in async mode, or the second one with the reason. -/
theorem v4_then_async (hm : H.asyncMode = true) (w0 : World) (ops : List Op) (i k : Nat) (ob : Obj)
    (hi : (run H (.init w0) ops).objs[i]? = some ob) (hk : ob.kind = .v4) (hc : .thenned i k ∈ (run H (.init w0) ops).log)
    (hσ : ∀ p, .await p ∈ ob.app.script → (run H (.init w0) ops).σ p ≠ none) :
    ∃ σ w, σ.Le (run H (.init w0) ops).σ ∧ waitsFor H ob.opts ob.app σ w = none ∧
      (run H (.init w0) ops).log.filter (Ev.isCall i k) =
        [.called i k ((perform H ob.opts .async ob.app σ w).1.map (gotV4 true))] := by
  obtain ⟨ob', h1, h2⟩ := then_async H hm w0 ops i k hc
  rw [hi] at h1
  cases h1
  rcases h2 with ⟨p, h3, h4, -⟩ | ⟨r, ⟨σ, w, h3, h4, h5⟩, h6, -⟩
  · exact absurd h4 (hσ p h3)
  · refine ⟨σ, w, h3, h4, ?_⟩
    rw [h6, h5, hk]
    cases r <;> rfl

/-- **`then` gives what the properties give, in every program in async mode** (legacy.api.render, api.render.sync-mode-await), for a
    component without asynchronous work whose render does not depend on the variables of the modules (reading and awaiting may render
    twice, sec-render-result): whatever reads, calls of `then` and other renders came before, in any order, reading `html` and `head` of an
    object of `asClassComponent` gives the Strings of one output `out`, and every call of `then` so far has called one function, once, with
    the same `html`, `head` and `css` and no hashes; or all of them give the same exception. -/
theorem as_class_then_same (hm : H.asyncMode = true) (w0 : World) (ops : List Op) (i : Nat) (ob : Obj)
    (hi : (run H (.init w0) ops).objs[i]? = some ob) (hk : ob.kind = .asClass) (hq : ob.app.quiet = true)
    (out : Except Exc RenderOut) (hw : ∀ w, (perform H ob.opts .sync ob.app (fun _ => none) w).1 = out) :
    let S := run H (.init w0) ops
    (step H S (.read i .html)).log = S.log ++ [.read i .html (out.map fun r => .str r.body)] ∧
    (step H S (.read i .head)).log = S.log ++ [.read i .head (out.map fun r => .str r.head)] ∧
    ∀ k, .thenned i k ∈ S.log → S.log.filter (Ev.isCall i k) = [.called i k (out.map fun r => gotOf r (some []))] := by
  intro S
  have hg : (getSync H i ob S).1 = out := by
    obtain ⟨w, h⟩ := getSync_spec H (run_syncInv H w0 ops) hi
    exact h.trans (hw w)
  refine ⟨?_, ?_, fun k hc => ?_⟩
  · rw [step_read H hi]; simp only [readKey]; rw [show (getSync H i ob (run H (.init w0) ops)).1 = out from hg]
  · rw [step_read H hi]; simp only [readKey]; rw [show (getSync H i ob (run H (.init w0) ops)).1 = out from hg]
  · obtain ⟨ob', h1, h2⟩ := then_async H hm w0 ops i k hc
    rw [hi] at h1
    cases h1
    rcases h2 with ⟨p, h3, -⟩ | ⟨r, ⟨σ, w, -, -, h5⟩, h6, -⟩
    · simp only [App.quiet, Bool.and_eq_true, List.all_eq_true] at hq
      exact absurd (hq.1 _ h3) (by simp)
    · have h7 := (quiet_modes H ob.opts ob.app hq σ (fun _ => none) w w).2
      rw [h5, hw w] at h7
      subst h7
      rw [h6, hk]
      cases r with
      | error e => rfl
      | ok x =>
        have : x.hashes = [] := sync_hashes H ob.opts (hw w)
        show [Ev.called i k (.ok (gotOf x (some x.hashes)))] = _
        rw [this]; rfl

/-! ## The functions that do nothing on the server -/

/-- **The event helpers on the server** (legacy.api.server-stubs): each of `handlers`, `createBubbler`, `preventDefault`,
    `stopPropagation`, `stopImmediatePropagation`, `self`, `trusted`, `once`, `passive` and `nonpassive` is exported by the server build,
    and a call with any arguments, also functions that throw or have effects, in any state, inside a component or without a current component
    context, returns undefined and changes nothing: no argument is called, nothing is thrown and nothing is logged. -/
theorem stubs_do_nothing (n : String) (hn : n ∈ stubs) (args : List Arg) (s : RSt) : callLegacy n args s = (.ok .undef, s) := by
  have : exports.lookup n = some .noop := by
    simp only [stubs, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [callLegacy, this, Export.call, Pkg18SsrHydration02.pure_eq, Pkg18SsrHydration02.pure_apply]

/-- So a script that calls one of them does what it would do with undefined in the place of the call. -/
theorem stubs_replaced (n : String) (hn : n ∈ stubs) (args : List Arg) {α : Type} (f : Val → M α) :
    M.bind (callLegacy n args) f = f .undef := by
  funext s
  exact Pkg18SsrHydration02.bind_ok (stubs_do_nothing n hn args s)

end SvelteSSR.Pkg91AnnexBLegacy15
