/-
  Annex D.7 (SvelteSSR), package 15-components-11: component wrappers behave as the component
  (component.function.wrapper), and the `context` option gives the only inherited entries, as if an ancestor
  had set them (context.mount-option), for `mount`, `hydrate` and `render`.
  See spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg15Components11Sim

namespace SvelteSSR.Pkg15Components11

open SvelteRender.Pkg15Components06
open SvelteRender.Comp (CMap cset cget)

/-! ## A program and the state around it -/

/-- The smallest state in which code sees what it sees in `s`. -/
def St.small (s : St) : St := { s.alone with x := ofView (view s.x) }

theorem small_rel (s : St) (h : Good s.x) : ∃ c N, SRel c N s.alone s.small := by
  obtain ⟨c, N, hx⟩ := sim_ofView s.x h
  exact ⟨c, N, hx, rfl, rfl, rfl, rfl, .nil, .nil, .nil⟩

theorem small_congr {s s' : St} (hv : view s.x = view s'.x) (h1 : s.vars = s'.vars) (h2 : s.counts = s'.counts) :
    s.small = s'.small := by
  simp only [St.small, St.alone, hv, h1, h2]

/-- Code leaves a state that a program can reach. -/
theorem good_run (srv : Bool) (k : Code) (p : Ex) (s : St) (h : Good s.x) : Good (run srv k p s.alone).2.x := by
  obtain ⟨c, N, hr⟩ := small_rel s h
  exact (run_sim srv k p _ _ hr).st.x.good

/-- The page that corresponds to `pageOf` in the smallest state. -/
def Page.ofRes (r : Res) : Page := { ts := .seq r.2.out r.2.own, s := { r.2 with out := .nil, own := .nil } }

theorem ofRes_sim {c N : Nat} {r q : Res} (h : SRel c N r.2 q.2) : PRel c N (Page.ofRes r) (Page.ofRes q) :=
  .of (.seq h.out h.own) rfl ⟨h.x, h.vars, h.counts, h.log, h.ret, .nil, h.cbs, .nil⟩

theorem life_small (fuel : Nat) (k : Code) (p : Ex) (s : St) (h : Good s.x) (evs : List Event) :
    life fuel k p s evs = (play fuel (.ofRes (run false k.simp p s.small)) evs).obs := by
  obtain ⟨c, N, hr⟩ := small_rel s h
  exact obs_sim (play_sim fuel evs (ofRes_sim (run_sim false k p _ _ hr).st))

theorem renderOf_small (l : Nat) (k : Code) (e : Ex) (opt : Option (List (Lit × Lit))) (s : St) (h : Good s.x) :
    renderOf l k e opt s = ((run true (.render l false k.simp e opt) (.lit 0) s.small).1,
      (run true (.render l false k.simp e opt) (.lit 0) s.small).2.log) := by
  obtain ⟨c, N, hr⟩ := small_rel s h
  have := run_sim true (.render l false k e opt) (.lit 0) _ _ hr
  exact Prod.ext this.res this.st.log

/-- What a run of a component or of other code gives in the state `s`, on the client or on the server: how it ends,
    the log, the exported value and the HTML. -/
def content (srv : Bool) (k : Code) (p : Ex) (s : St) : Option String × List Ev × Option Nat × String :=
  let r := run srv k p s.alone
  (r.1, r.2.log, r.2.ret.map (·.eval r.2.vars), r.2.out.html r.2.vars)

theorem content_small (srv : Bool) (k : Code) (p : Ex) (s : St) (h : Good s.x) :
    content srv k p s = content srv k.simp p s.small := by
  obtain ⟨c, N, hr⟩ := small_rel s h
  have := run_sim srv k p _ _ hr
  have h1 : s.small.alone = s.small := rfl
  simp only [content, h1, this.res, this.st.log, this.st.ret, this.st.vars, html_sim this.st.out]

/-- **What a component does depends only on the context entries that are visible where it is called**, on the
    state of the modules and on its props (context.mount-option, component.function.wrapper): in two states with
    the same visible entries, whatever other component contexts, instances and output exist, two programs that
    are equal up to wrappers do the same. `content` is the run itself, `life` the page on the client after
    any flushes, writes of state and `unmount`, and `renderOf` a complete server rendering with its
    `onDestroy` callbacks. -/
theorem depends_on_visible {k k' : Code} (hk : k.simp = k'.simp) (s s' : St) (h : Good s.x) (h' : Good s'.x)
    (hv : view s.x = view s'.x) (h1 : s.vars = s'.vars) (h2 : s.counts = s'.counts) (p : Ex) :
    (∀ srv, content srv k p s = content srv k' p s') ∧
    (∀ fuel evs, life fuel k p s evs = life fuel k' p s' evs) ∧
    (∀ l opt, renderOf l k p opt s = renderOf l k' p opt s') := by
  have hs := small_congr hv h1 h2
  refine ⟨fun srv => ?_, fun fuel evs => ?_, fun l opt => ?_⟩
  · rw [content_small srv k p s h, content_small srv k' p s' h', hk, hs]
  · rw [life_small fuel k p s h, life_small fuel k' p s' h', hk, hs]
  · rw [renderOf_small l k p opt s h, renderOf_small l k' p opt s' h', hk, hs]

/-! ## Wrappers -/

/-- The function that calls `c` with the arguments that it receives and returns the result
    (component.function.wrapper). -/
def wrapped (c : Code) : Code := .wrap .skip c

theorem simp_wrapped (c : Code) : (wrapped c).simp = c.simp := rfl

/-- **A wrapper behaves as the component wherever a component is expected** (component.function.wrapper). For every
    component `c`, props, options and every state in which the call is made, in or outside of a component:
    1. with `mount` and `hydrate` (`f`), `mount(wrapped(c))` and `mount(c)` give the same log, with
       the exports that the call returns, the same HTML, the same bound instances, and so after every sequence of
       flushes, changes of state and `unmount`;
    2. with `render`, the same exception or HTML and the same callbacks;
    3. as the component of a static component element with the same props and `bind:this`, and
    4. as a value of a dynamic component element, in a template on the client and on the server, whatever the
       template of the parent has besides (`k`, before and after the element). -/
theorem wrapper_behaves (c : Code) (s : St) (h : Good s.x) :
    (∀ l f e opt p fuel evs, life fuel (.api l f false (wrapped c) e opt) p s evs = life fuel (.api l f false c e opt) p s evs) ∧
    (∀ l e opt, renderOf l (wrapped c) e opt s = renderOf l c e opt s) ∧
    (∀ ref e a b p,
      let k := fun x : Code => Code.seq a (.seq (.elem ref x e) b)
      (∀ srv, content srv (k (wrapped c)) p s = content srv (k c) p s) ∧
      ∀ fuel evs, life fuel (k (wrapped c)) p s evs = life fuel (k c) p s evs) ∧
    (∀ l i e (cs : Nat → Code) n a b p,
      let k := fun x : Code => Code.seq a (.seq (.dyn l i (fun m => if m = n then x else cs m) e) b)
      (∀ srv, content srv (k (wrapped c)) p s = content srv (k c) p s) ∧
      ∀ fuel evs, life fuel (k (wrapped c)) p s evs = life fuel (k c) p s evs) := by
  have hd : ∀ (cs : Nat → Code) (n : Nat), (fun m => (if m = n then wrapped c else cs m).simp) =
      fun m => (if m = n then c else cs m).simp := by
    intro cs n; funext m; split <;> simp [simp_wrapped]
  refine ⟨fun l f e opt p fuel evs => ?_, fun l e opt => ?_, fun ref e a b p => ?_, fun l i e cs n a b p => ?_⟩
  · exact (depends_on_visible (by simp only [Code.simp, simp_wrapped]) s s h h rfl rfl rfl p).2.1 fuel evs
  · exact (depends_on_visible (simp_wrapped c) s s h h rfl rfl rfl e).2.2 l opt
  · have := depends_on_visible (k := .seq a (.seq (.elem ref (wrapped c) e) b)) (k' := .seq a (.seq (.elem ref c e) b))
      (by simp only [Code.simp, simp_wrapped]) s s h h rfl rfl rfl p
    exact ⟨this.1, this.2.1⟩
  · have := depends_on_visible (k := .seq a (.seq (.dyn l i (fun m => if m = n then wrapped c else cs m) e) b))
      (k' := .seq a (.seq (.dyn l i (fun m => if m = n then c else cs m) e) b))
      (by simp only [Code.simp, hd]) s s h h rfl rfl rfl p
    exact ⟨this.1, this.2.1⟩

/-! ## The `context` option -/

/-- `setContext(k, v)` for each entry of a `context` option, in order (sec-setcontext). -/
def sets (es : List (Lit × Lit)) : Code := es.foldr (fun e k => .seq (.set e.1 e.2) k) .skip

theorem good_enter {x : Ctx} (h : Good x) (d : Option Nat) (hd : ∀ j, d = some j → j < x.recs.length)
    (g : Option (List (Val × Val))) : Good (enter x d g) :=
  ⟨wf_append h.wf _ hd, fun c hc => by simp only [enter, Option.some.injEq] at hc; simp [enter, ← hc]⟩

/-- What the root of a tree sees (sec-mount step 2.b, sec-rendercomponent step 3): the entries of the option; and
    without it what the parent of the root context sees. -/
def rootView (x : Ctx) (d : Option Nat) : Option (List (Val × Val)) → CMap Val Val
  | some es => mapSets es []
  | none => match d with
    | some p => mapOf x.recs p
    | none => []

theorem view_enter {x : Ctx} (h : Good x) (d : Option Nat) (hd : ∀ j, d = some j → j < x.recs.length)
    (g : Option (List (Val × Val))) : view (enter x d g) = some (rootView x d g) := by
  have hr : (enter x d g).recs[x.recs.length]? = some ⟨g, d, g.map fun es => mapSets es []⟩ := by simp [enter]
  have hw := (good_enter h d hd g).wf
  simp only [view, enter, Option.map_some, Option.some.injEq]
  rw [show x.recs ++ [_] = (enter x d g).recs from rfl, mapOf_eq hw hr]
  cases g with
  | some es => rfl
  | none =>
    cases d with
    | none => rfl
    | some p => exact mapOf_append h.wf (hd p rfl) _

theorem view_set {x : Ctx} (h : Good x) {m : CMap Val Val} (hv : view x = some m) (k v : Val) :
    Good (x.set k v).1 ∧ view (x.set k v).1 = some (cset (canon k) v m) := by
  rcases Option.eq_none_or_eq_some x.cur with hc | ⟨c, hc⟩
  · simp [view, hc] at hv
  · have hl := h.lt c hc
    have hm : mapOf x.recs c = m := by simpa [view, hc] using hv
    simp only [Ctx.set, getMap_eq h.wf hc hl]
    rw [setMap_setMap, hm]
    refine ⟨⟨wf_setMap h.wf _ _, fun d hd => ?_⟩, ?_⟩
    · rw [setMap_length]; exact h.lt d hd
    · simp only [view, hc, Option.map_some, mapOf_setMap hl]

/-- `sets` changes the visible entries only, and does so as the constructor of the Map of the option does. -/
theorem run_sets (srv : Bool) (es : List (Lit × Lit)) : ∀ (p : Ex) (s : St) (m : CMap Val Val), Good s.x →
    view s.x = some m → ∃ x, run srv (sets es) p s = (none, { s with x := x }) ∧ Good x ∧
      view x = some (mapSets (entries es) m) := by
  induction es with
  | nil => intro p s m h hv; exact ⟨s.x, rfl, h, hv⟩
  | cons e es ih =>
    intro p s m h hv
    have h1 := view_set h hv e.1.val e.2.val
    obtain ⟨x, h2, h3, h4⟩ := ih p { s with x := (s.x.set e.1.val e.2.val).1 } _ h1.1 h1.2
    exact ⟨x, h2, h3, h4⟩

/-- The state in which the component of a root is called, alone. -/
theorem openT_alone (s : St) (d : Option Nat) (opt : Option (List (Lit × Lit))) :
    (openT s.alone d opt).alone = openT s.alone d opt := rfl

/-- The page of a call of `mount` or `hydrate`, from what the component has done. -/
def mountPage (l : Nat) (q : Res) : Page := Page.ofRes (mounted l {} q)

theorem mountPage_sim {c N : Nat} (l : Nat) (s : St) {r q : Res} (h : SRel c N r.2 q.2) :
    PRel c N (Page.ofRes (mounted l s.alone r)) (mountPage l q) := by
  refine ⟨?_, rfl, ⟨h.x.cur' none (by simp), h.vars, h.counts, ?_, rfl, .nil, .nil, .nil⟩⟩
  · refine .seq (.seq .nil ?_) .nil
    rw [h.ret]
    exact .tree _ _ _ _ (.seq h.out h.own)
  · simp only [mountPage, Page.ofRes, mounted, closeT, St.emit, h.ret, h.log, h.vars]

/-- The page after a call of `mount` or `hydrate`, whose component is called in the state `u`, in terms of the
    component in the smallest state with the same visible entries. -/
theorem mounted_small (fuel l : Nat) (k : Code) (p : Ex) (s u : St) (hu : u.alone = u) (h : Good u.x) (evs : List Event) :
    (play fuel (Page.ofRes (mounted l s.alone (run false k p u))) evs).obs =
      (play fuel (mountPage l (run false k.simp p u.small)) evs).obs := by
  obtain ⟨c, N, hr⟩ := small_rel u h
  rw [hu] at hr
  exact obs_sim (play_sim fuel evs (mountPage_sim l s (run_sim false k p _ _ hr).st))

theorem life_api (fuel l : Nat) (f : Fn) (hf : f ≠ .unmount) (k : Code) (e : Ex) (opt : Option (List (Lit × Lit)))
    (p : Ex) (s : St) (evs : List Event) :
    life fuel (.api l f false k e opt) p s evs = (play fuel (Page.ofRes (mounted l s.alone
      (run false k (.lit ((e.subst p).eval s.vars)) (openT s.alone s.x.cur opt)))) evs).obs := by
  cases f <;> first | rfl | exact absurd rfl hf

/-- A call of `mount` or `hydrate` from any place, in terms of the component in the smallest state with the same
    visible entries. -/
theorem life_mount (fuel l : Nat) (f : Fn) (hf : f ≠ .unmount) (k : Code) (e : Ex) (opt : Option (List (Lit × Lit)))
    (p : Ex) (s : St) (h : Good s.x) (evs : List Event) :
    life fuel (.api l f false k e opt) p s evs =
      (play fuel (mountPage l (run false k.simp (.lit ((e.subst p).eval s.vars)) (openT s.alone s.x.cur opt).small)) evs).obs := by
  rw [life_api fuel l f hf]
  exact mounted_small fuel l k _ s _ rfl (good_enter h _ h.lt _) evs

/-- The end of a render that is called outside of a component, whose component is called in the state `u`, in terms
    of the component in the smallest state with the same visible entries. -/
theorem rendered_small (l : Nat) (k : Code) (p : Ex) (s u : St) (hs : s.x.cur = none) (hu : u.alone = u) (h : Good u.x) :
    (rendered l s.alone (run true k p u)).1 = (rendered l {} (run true k.simp p u.small)).1 ∧
    (rendered l s.alone (run true k p u)).2.log = (rendered l {} (run true k.simp p u.small)).2.log := by
  obtain ⟨c, N, hr⟩ := small_rel u h
  rw [hu] at hr
  have h1 := run_sim true k p _ _ hr
  generalize run true k p u = r at h1 ⊢
  generalize run true k.simp p u.small = q at h1 ⊢
  have h2 : SRel c N (closeT l s.alone r.2) (closeT l {} q.2) := by
    refine ⟨?_, h1.st.vars, h1.st.counts, h1.st.log, rfl, .nil, .nil, .seq .nil ?_⟩
    · have := h1.st.x.cur' none (by simp)
      simp only [closeT, St.alone, hs]
      exact this
    · rw [h1.st.ret]
      exact .tree _ _ _ _ (.seq h1.st.out h1.st.own)
  have h3 := calls_sim (.seq h1.st.cbs h1.st.own) _ _ h2
  simp only [rendered, h1.res, h3.res]
  cases q.1.or (calls (.seq q.2.cbs q.2.own) (closeT l {} q.2)).1 with
  | some e => exact ⟨rfl, h3.st.log⟩
  | none => exact ⟨rfl, by simp only [St.emit, h3.st.log, h3.st.vars, html_sim h1.st.out]⟩

theorem renderOf_eq (l : Nat) (k : Code) (p : Ex) (opt : Option (List (Lit × Lit))) (s : St) :
    renderOf l k p opt s = ((rendered l s.alone (run true k (.lit ((p.subst (.lit 0)).eval s.vars)) (openT s.alone none opt))).1,
      (rendered l s.alone (run true k (.lit ((p.subst (.lit 0)).eval s.vars)) (openT s.alone none opt))).2.log) := by
  simp only [renderOf, run, ite_true]
  generalize hr : rendered l s.alone _ = r
  have : rendered l s.alone (run true k (.lit ((p.subst (.lit 0)).eval s.vars)) (openT s.alone none opt)) = r := hr
  rw [this]
  rcases r with ⟨_ | e, t⟩ <;> rfl

theorem small_openT_some {s s' : St} (h : Good s.x) (h' : Good s'.x) (h1 : s.vars = s'.vars) (h2 : s.counts = s'.counts)
    (d d' : Option Nat) (hd : ∀ j, d = some j → j < s.x.recs.length) (hd' : ∀ j, d' = some j → j < s'.x.recs.length)
    (es : List (Lit × Lit)) : (openT s.alone d (some es)).small = (openT s'.alone d' (some es)).small :=
  small_congr (by simp only [openT, St.alone, Option.map_some]; rw [view_enter h d hd, view_enter h' d' hd']; rfl) h1 h2

/-- **The entries of the `context` option are the only inherited ones** (context.mount-option): a tree that is
    created with the option does the same wherever the function is called. `s` and `s'` are any states with the
    same module state: in `s` the call can be made in a component whose ancestors have set any context, in
    `s'` outside of all components.
    1. For `mount` and `hydrate`: the log (with every result of `getContext`, `hasContext` and
       `getAllContexts` in scripts, wrapper functions and later in effects), the HTML and the bound instances are
       the same after the call and after any events.
    2. For `render`: the content has the same log, HTML, exports and exception. -/
theorem option_only (k : Code) (e p : Ex) (es : List (Lit × Lit)) (s s' : St) (h : Good s.x) (h' : Good s'.x)
    (h1 : s.vars = s'.vars) (h2 : s.counts = s'.counts) :
    (∀ l f, f ≠ .unmount → ∀ fuel evs,
      life fuel (.api l f false k e (some es)) p s evs = life fuel (.api l f false k e (some es)) p s' evs) ∧
    content true k p (openT s.alone none (some es)) = content true k p (openT s'.alone none (some es)) := by
  refine ⟨fun l f hf fuel evs => ?_, ?_⟩
  · rw [life_mount fuel l f hf k e _ p s h, life_mount fuel l f hf k e _ p s' h',
      small_openT_some h h' h1 h2 s.x.cur s'.x.cur h.lt h'.lt es, h1]
  · rw [content_small true k p _ (good_enter h none (by simp) _), content_small true k p _ (good_enter h' none (by simp) _),
      small_openT_some h h' h1 h2 none none (by simp) (by simp) es]

/-- The state of the instance of an ancestor whose script sets the entries `es`, in a page (or a render) where no
    component context was current. -/
def ancestor (srv : Bool) (es : List (Lit × Lit)) (s : St) : St := (run srv (sets es) (.lit 0) (openI s.alone)).2

theorem ancestor_view (srv : Bool) (es : List (Lit × Lit)) (s : St) (h : Good s.x) (hc : s.x.cur = none) :
    Good (ancestor srv es s).x ∧ view (ancestor srv es s).x = some (mapSets (entries es) []) ∧
      (ancestor srv es s).vars = s.vars ∧ (ancestor srv es s).counts = s.counts := by
  have hg : Good (openI s.alone).x := good_enter h _ h.lt _
  have hv : view (openI s.alone).x = some [] := by
    simp only [openI, St.alone]
    rw [view_enter h s.x.cur h.lt, hc]
    rfl
  obtain ⟨x, h1, h2, h3⟩ := run_sets srv es (.lit 0) _ _ hg hv
  simp only [ancestor, h1]
  exact ⟨h2, h3, rfl, rfl⟩

/-- **The entries of the `context` option are visible as if an ancestor had set them** (context.mount-option). For
    every component (or wrapper) `k`, entries `es` and state `s` in which the function is called:
    1. what `k` does as the root of a tree that `mount`, `hydrate` or `render` creates with the option (`openT`
       is the state of the root context) is what it does as a descendant of an instance whose script calls
       `setContext` for each entry and that has no other context (`ancestor`, in any state `s'` with the same
       module state): the run itself on both sides, and on the client the later life of its instances;
    2. a call of `mount` or `hydrate` with the option is, after any events, the call without it, outside of all
       components, of the wrapper function that sets the entries;
    3. so is `render`, when no component context is current. -/
theorem option_as_ancestor (k : Code) (p : Ex) (es : List (Lit × Lit)) (s s' : St) (h : Good s.x) (h' : Good s'.x)
    (hc : s'.x.cur = none) (h1 : s.vars = s'.vars) (h2 : s.counts = s'.counts) :
    (∀ d, (∀ j, d = some j → j < s.x.recs.length) →
      (∀ srv, content srv k p (openT s.alone d (some es)) = content srv k p (ancestor srv es s')) ∧
      ∀ fuel evs, life fuel k p (openT s.alone d (some es)) evs = life fuel k p (ancestor false es s') evs) ∧
    (∀ l f, f ≠ .unmount → ∀ e fuel evs, life fuel (.api l f false k e (some es)) p s evs =
      life fuel (.api l f false (.wrap (sets es) k) e none) p s' evs) ∧
    (∀ l, renderOf l k p (some es) s' = renderOf l (.wrap (sets es) k) p none s') := by
  -- the root context after the wrapper has set the entries
  have hroot : ∀ srv q, ∃ x, run srv (.wrap (sets es) k) q (openT s'.alone none none) =
      run srv k q { openT s'.alone none none with x := x } ∧ Good x ∧ view x = some (mapSets (entries es) []) := by
    intro srv q
    have hg : Good (openT s'.alone none none).x := good_enter h' none (by simp) _
    obtain ⟨x, e1, e2, e3⟩ := run_sets srv es q _ [] hg (view_enter h' none (by simp) none)
    exact ⟨x, by simp only [run, e1, Res.andThen], e2, e3⟩
  refine ⟨fun d hd => ?_, fun l f hf e fuel evs => ?_, fun l => ?_⟩
  · have hv := view_enter h d hd (some (entries es))
    have hg : Good (openT s.alone d (some es)).x := good_enter h d hd _
    constructor
    · intro srv
      obtain ⟨a1, a2, a3, a4⟩ := ancestor_view srv es s' h' hc
      exact (depends_on_visible rfl _ _ hg a1 (hv.trans a2.symm) (h1.trans a3.symm) (h2.trans a4.symm) p).1 srv
    · intro fuel evs
      obtain ⟨a1, a2, a3, a4⟩ := ancestor_view false es s' h' hc
      exact (depends_on_visible rfl _ _ hg a1 (hv.trans a2.symm) (h1.trans a3.symm) (h2.trans a4.symm) p).2.1 fuel evs
  · obtain ⟨x, e1, e2, e3⟩ := hroot false (.lit ((e.subst p).eval s'.vars))
    rw [life_mount fuel l f hf k e _ p s h, life_api fuel l f hf, hc, e1, h1,
      mounted_small fuel l k _ s' _ rfl e2]
    exact congrArg (fun u => (play fuel (mountPage l (run false k.simp _ u)) evs).obs)
      (small_congr ((view_enter h _ h.lt _).trans e3.symm) h1 h2)
  · obtain ⟨x, e1, e2, e3⟩ := hroot true (.lit ((p.subst (.lit 0)).eval s'.vars))
    have hg : Good (openT s'.alone none (some es)).x := good_enter h' none (by simp) _
    have a := rendered_small l k (.lit ((p.subst (.lit 0)).eval s'.vars)) s' _ hc rfl hg
    have b := rendered_small l k (.lit ((p.subst (.lit 0)).eval s'.vars)) s' { openT s'.alone none none with x := x } hc rfl e2
    have hs : (openT s'.alone none (some es)).small = ({ openT s'.alone none none with x := x } : St).small :=
      small_congr ((view_enter h' none (by simp) _).trans e3.symm) rfl rfl
    rw [renderOf_eq, renderOf_eq, e1]
    exact Prod.ext (by rw [a.1, b.1, hs]) (by rw [a.2, b.2, hs])

/-- **Context set by a wrapper is visible as if an ancestor had set it** (component.function.wrapper), for every
    component `c`, also one that sets the same keys itself or creates trees with a `context` option. The wrapper
    sets the entries `es` and calls `c`, in any state `s` with a current component context: the root context under
    `mount`, `hydrate` and `render`, or that of the parent instance. What it does is what `c` does as a child of
    a new instance in the same place whose script sets the entries (the state `u`): the run on the client and
    on the server, and the later life of its instances. In `u` the visible entries are those of `s`, in which
    the entries `es` have been set. -/
theorem wrapper_as_ancestor (c : Code) (es : List (Lit × Lit)) (p : Ex) (s : St) (h : Good s.x) {m : CMap Val Val}
    (hm : view s.x = some m) (srv : Bool) :
    let u := (run srv (sets es) p (openI s)).2
    view u.x = some (mapSets (entries es) m) ∧
    content srv (.wrap (sets es) c) p s = content srv c p u ∧
    ∀ fuel evs, srv = false → life fuel (.wrap (sets es) c) p s evs = life fuel c p u evs := by
  have hg : Good (openI s).x := good_enter h _ h.lt _
  have hv : view (openI s).x = some m := by
    simp only [openI]
    rw [view_enter h s.x.cur h.lt]
    cases hc : s.x.cur with
    | none => simp [view, hc] at hm
    | some i => simpa [view, hc, rootView] using hm
  obtain ⟨x, a1, a2, a3⟩ := run_sets srv es p (openI s) m hg hv
  obtain ⟨y, b1, b2, b3⟩ := run_sets srv es p s.alone m h hm
  intro u
  have hu : u = { openI s with x := x } := by simp only [u, a1]
  have hd := depends_on_visible (k := c) (k' := c) rfl { s.alone with x := y } u b2 (hu ▸ a2)
    (b3.trans (hu ▸ a3.symm)) (hu ▸ rfl) (hu ▸ rfl) p
  refine ⟨hu ▸ a3, ?_, fun fuel evs hs => ?_⟩
  · rw [← hd.1 srv]
    simp only [content, run, b1, Res.andThen]
    rfl
  · subst hs
    rw [← hd.2.1 fuel evs]
    simp only [life, pageOf, run, b1, Res.andThen]
    rfl

end SvelteSSR.Pkg15Components11
