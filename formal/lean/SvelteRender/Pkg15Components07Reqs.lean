/-
  Annex D.6 (SvelteRender), package 15-components-07: the requirements, as statements about every state that
  a program can reach (`Reach`) and about every later state (`Later`).

  * sec-currentcomponentcontext: `current`.
  * context.in-reaction: `reaction_context`, `in_reaction`.
  * context.snippet-content: `render_snippet`, `snippet_content`, `snippet_read`, `snippet_expression`.
  * context.set.after-init: `set_async`, `set_after_init`, `set_during_init`, `set_sync`.
  * lifecycle.outside: `lifecycle_outside`, `lifecycle_inside`, `handler_act`.
  * lifecycle.legacy-only: `legacy_only`, `legacy_only_init`, `server_nothing`, `server_no_effects`.
-/
import SvelteRender.Pkg15Components07Later

namespace SvelteRender.Pkg15Components07

open SvelteRender.Comp (CMap cset cget)
open SvelteRender.Pkg15Components06

/-! ## The current component context -/

/-- The component context of an activity (sec-currentcomponentcontext): the instance that is initialized,
    the context in which the reaction was created, or null outside of a component. -/
def ctxOf (s : St) : Option Act → Option Nat
  | none => none
  | some (.init c) | some (.root c) | some (.resumed c) => some c
  | some (.react r) => (s.rs[r]?).bind (·.ctx)

theorem frames_act {s : St} {ini : List Bool} {home : List (Option Nat)} : ∀ (code : List Instr) (c q f : Option Nat),
    Frames s.rs ini home code c q f →
      c = ctxOf s (act code) ∧
      (∀ r, act code = some (.react r) → q = none ∨ q = some r) ∧ ((∀ r, act code ≠ some (.react r)) → q = none) ∧
      (∀ i, act code = some (.init i) → ini[i]? = some false) ∧
      (∀ i, act code = some (.resumed i) → ini[i]? = some true) := by
  intro code
  induction code with
  | nil => intro c q f h; simp [act, ctxOf, h.1, h.2.1]
  | cons i t ih =>
    intro c q f h
    cases i with
    | endInit j p r => simp [act, ctxOf, h.1.1, h.1.2.1, h.1.2.2.1]
    | endMount j p r g => simp [act, ctxOf, h.1.1, h.1.2.1]
    | endRun j p r g =>
      obtain ⟨⟨⟨R, hR, hc, _⟩, hq⟩, _⟩ := h
      simp [act, ctxOf, hR, hc, hq]
    | endResume j => simp [act, ctxOf, h.1.1, h.1.2.1, h.1.2.2]
    | resume j as e =>
      obtain ⟨⟨_, _, h1, h2, h3⟩, h4⟩ := h
      subst h1 h2 h3
      exact ih _ _ _ h4
    | endBranch b r g =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ _ h.2
      exact ⟨h1, fun _ _ => .inl h.1, fun _ => h.1, h4, h5⟩
    | endTears r =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih _ _ _ h.2
      exact ⟨h1, fun _ _ => .inl h.1, fun _ => h.1, h4, h5⟩
    | stmt | script | legacyInit => exact ih _ _ _ h.2
    | refresh | scan | dep | cmp | tears | start | kill | passR | passU | flush => exact ih _ _ _ h

/-- **CurrentComponentContext** (sec-currentcomponentcontext): at every point of every execution the current
    component context is that of the innermost activity on the control stack: the instance that is being
    initialized, the root context of `mount`, the instance whose script continues after an `await`, or, in a
    run of a reaction, the context of the reaction; it is null when the code runs outside of all of them.
    So everything that InstantiateComponent, `mount` and UpdateReaction make current is restored. -/
theorem current {cfg : Cfg} {s : St} (h : Reach cfg s) : s.x.cur = ctxOf s (act s.code) :=
  (frames_act _ _ _ _ (inv_reach h).code.frames).1

/-- ActiveReaction is null unless a reaction is the innermost activity (sec-updatereaction steps 3 and 9). -/
theorem running {cfg : Cfg} {s : St} (h : Reach cfg s) (ha : ∀ r, act s.code ≠ some (.react r)) : s.run = none :=
  (frames_act _ _ _ _ (inv_reach h).code.frames).2.2.1 ha

theorem frames_plain {rs : List Reac} {ini : List Bool} {home : List (Option Nat)} (r : Nat) :
    ∀ (code : List Instr) (c q f : Option Nat), Frames rs ini home code c q f → act code = some (.react r) →
      plain code = true → q = some r := by
  intro code
  induction code with
  | nil => intro c q f _ ha; simp [act] at ha
  | cons i t ih =>
    intro c q f h ha hp
    cases i with
    | endInit | endMount | endResume => simp [act] at ha
    | endRun j p r' g => simp only [act, Option.some.injEq, Act.react.injEq] at ha; subst ha; exact h.1.2
    | endBranch | endTears => simp [plain] at hp
    | resume j as e =>
      obtain ⟨⟨_, _, h1, h2, h3⟩, h4⟩ := h
      subst h1 h2 h3
      exact ih _ _ _ h4 ha hp
    | stmt | script | legacyInit => exact ih _ _ _ h.2 ha hp
    | refresh | scan | dep | cmp | tears | start | kill | passR | passU | flush => exact ih _ _ _ h ha hp

/-- ActiveReaction is the reaction whose function calls the code (sec-updatereaction step 3). -/
theorem running_plain {cfg : Cfg} {s : St} (h : Reach cfg s) {r : Nat} (ha : act s.code = some (.react r))
    (hp : plain s.code = true) : s.run = some r :=
  frames_plain r _ _ _ _ (inv_reach h).code.frames ha hp

/-- [[Initialized]] is false during the initialization of an instance and true after an `await` of its
    script (sec-instantiatecomponent step 5). -/
theorem initialized {cfg : Cfg} {s : St} (h : Reach cfg s) (c : Nat) :
    (act s.code = some (.init c) → s.inited[c]? = some false) ∧
      (act s.code = some (.resumed c) → s.inited[c]? = some true) := by
  have hf := frames_act _ _ _ _ (inv_reach h).code.frames
  exact ⟨hf.2.2.2.1 c, hf.2.2.2.2 c⟩

/-- `ctxOf` of a reaction that exists does not change. -/
theorem ctx_later {cfg : Cfg} {s t : St} (hs : Reach cfg s) (h : Later cfg s t) {r : Nat} {R : Reac}
    (hR : s.rs[r]? = some R) : ctxOf t (some (.react r)) = R.ctx := by
  obtain ⟨R', h1, h2⟩ := (grow_later hs h).rs r R hR
  simp only [ctxOf, h1, Option.bind_some]
  exact (Prod.mk.inj (Prod.mk.inj h2).2).1

theorem stmt_code (cfg : Cfg) {s : St} {l : Nat} {q : Query} {e : Env} {k : List Instr}
    (hc : s.code = .stmt (.read l q) e :: k) :
    step cfg s = { s with x := (query s.x q).1, born := touch s.x s.born, code := k, log := s.log ++ [(l, (query s.x q).2)] } := by
  simp only [step, hc, exec]

/-- The active effect in a run of a reaction: the effect itself, or the parent of a derived
    (sec-updatereaction). -/
theorem effect_active {cfg : Cfg} {s : St} (h : Reach cfg s) {r : Nat} {R : Reac} (hR : s.rs[r]? = some R)
    (ha : act s.code = some (.react r)) (hp : plain s.code = true) :
    s.eff = if R.kind = .derived then R.parent else some r := by
  have key : ∀ (code : List Instr) (c q f : Option Nat), Frames s.rs s.inited s.home code c q f →
      act code = some (.react r) → plain code = true → f = if R.kind = .derived then R.parent else some r := by
    intro code
    induction code with
    | nil => intro c q f _ ha; simp [act] at ha
    | cons i t ih =>
      intro c q f h ha hp
      cases i with
      | endInit | endMount | endResume => simp [act] at ha
      | endRun j p r' g =>
        simp only [act, Option.some.injEq, Act.react.injEq] at ha
        subst ha
        obtain ⟨⟨⟨R', hR', _, hf⟩, _⟩, _⟩ := h
        rw [hR] at hR'; cases hR'; exact hf
      | endBranch | endTears => simp [plain] at hp
      | resume j as e =>
        obtain ⟨⟨_, _, h1, h2, h3⟩, h4⟩ := h
        subst h1 h2 h3
        exact ih _ _ _ h4 ha hp
      | stmt | script | legacyInit => exact ih _ _ _ h.2 ha hp
      | refresh | scan | dep | cmp | tears | start | kill | passR | passU | flush => exact ih _ _ _ h ha hp
  exact key _ _ _ _ (inv_reach h).code.frames ha hp

/-- What a reading context function gives in the component context `c` (sec-getcontext, sec-hascontext,
    sec-getallcontexts): `getContext(k)` the value that the nearest context from `c` outwards has set last
    under `k`, or undefined, `hasContext(k)` whether there is one, and `getAllContexts()` the entries of
    `c` and its ancestors in the order in which they were set. -/
def reads (x : Ctx) (c : Nat) : Query → Out
  | .get k => .val ((x.nearest c k.val).getD .undef)
  | .has k => .val (.bool (x.nearest c k.val).isSome)
  | .all => .map (mapSets (x.visible c) [])

theorem query_reads {x : Ctx} {born : List Nat} (h : Maps x born) {c : Nat} (hc : x.cur = some c)
    (hl : c < x.recs.length) (hs : Settled x born c) (q : Query) : (query x q).2 = reads x c q := by
  cases q with
  | get k => simp only [query]; rw [get_closed h hc hl, cget_mapOf h hl hs]; rfl
  | has k => simp only [query]; rw [has_closed h hc hl, cget_mapOf h hl hs]; rfl
  | all => simp only [query]; rw [all_closed h hc hl, h.ok c hl hs]; rfl

/-! ## Reactions -/

/-- **A reaction runs with the component context in which it was created** (context.in-reaction,
    sec-updatereaction step 4): when a step from `s` creates the reaction `r` (a derived, or an effect of any
    kind), in every later state in which the code belongs to a run of `r`, the first one or any other, the
    current component context is the one that was current in `s`. -/
theorem reaction_context {cfg : Cfg} {s t : St} (hs : Reach cfg s) {r : Nat} (hn : s.rs.length ≤ r)
    (hr : r < (step cfg s).rs.length) (ht : Later cfg (step cfg s) t) (ha : act t.code = some (.react r)) :
    t.x.cur = s.x.cur := by
  have hR := List.getElem?_eq_getElem hr
  rw [current (ht.reach (.step hs)), ha, ctx_later (.step hs) ht hR]
  exact (made_step cfg (inv_reach hs)).news r _ hR hn

/-- **The context functions work in a derived or an effect of a component, in every run**
    (context.in-reaction): `r` is created while the component context `c` is current, by code of a
    component; whenever a run of `r` calls `getContext`, `hasContext` or `getAllContexts`, directly or
    through functions of other modules, the call logs what `c` and its ancestors have set, and no error;
    the reads of a component that is mounted, or a derived that is evaluated, in this run are not part of it.
    The hypothesis `Settled` excludes context that an ancestor has set after its descendant had first called
    a context function (implementation-defined). -/
theorem in_reaction {cfg : Cfg} {s t : St} (hs : Reach cfg s) {r c : Nat} (hc : s.x.cur = some c)
    (hn : s.rs.length ≤ r) (hr : r < (step cfg s).rs.length) (ht : Later cfg (step cfg s) t)
    (ha : act t.code = some (.react r)) {l : Nat} {q : Query} {e : Env} {k : List Instr}
    (hk : t.code = .stmt (.read l q) e :: k) (hset : Settled t.x t.born c) :
    (step cfg t).log = t.log ++ [(l, reads t.x c q)] := by
  have hcur : t.x.cur = some c := (reaction_context hs hn hr ht ha).trans hc
  have hi := inv_reach (ht.reach (.step hs))
  rw [stmt_code cfg hk]
  simp only [query_reads hi.core.maps hcur (hi.lt c hcur) hset]

/-- The same without the hypothesis `Settled`: the call never throws, and it reads the map that
    GetContextMap gives for the context `c` (context.in-reaction, sec-getcontextmap). -/
theorem in_reaction_map {cfg : Cfg} {s t : St} (hs : Reach cfg s) {r c : Nat} (hc : s.x.cur = some c)
    (hn : s.rs.length ≤ r) (hr : r < (step cfg s).rs.length) (ht : Later cfg (step cfg s) t)
    (ha : act t.code = some (.react r)) (k : Lit) :
    (query t.x (.get k)).2 = .val ((cget (canon k.val) (mapOf t.x.recs c)).getD .undef) ∧
      (query t.x (.has k)).2 = .val (.bool (cget (canon k.val) (mapOf t.x.recs c)).isSome) ∧
      (query t.x .all).2 = .map (mapOf t.x.recs c) := by
  have hcur : t.x.cur = some c := (reaction_context hs hn hr ht ha).trans hc
  have hi := inv_reach (ht.reach (.step hs))
  have hl := hi.lt c hcur
  refine ⟨?_, ?_, ?_⟩ <;> simp only [query]
  · rw [get_closed hi.core.maps hcur hl]
  · rw [has_closed hi.core.maps hcur hl]
  · rw [all_closed hi.core.maps hcur hl]

/-! ## Snippets -/

/-- `{@render children()}` executes the content of the snippet in the environment that names the current
    component context, that of the component that renders the snippet, and does not change it
    (sec-render-tag). -/
theorem render_snippet (cfg : Cfg) {s : St} {e e' : Env} {k : List Instr} {body : List Stmt}
    (hk : s.code = .stmt .render e :: k) (hb : e.kids = some (body, e')) :
    (step cfg s).code = stmts body (e'.at s.x.cur) ++ k ∧ (step cfg s).x = s.x ∧ (e'.at s.x.cur).host = s.x.cur := by
  have : step cfg s = { s with code := stmts body (e'.at s.x.cur) ++ k } := by simp only [step, hk, exec, hb]
  rw [this]; exact ⟨rfl, rfl, rfl⟩

/-- **Code of a snippet runs in the context of the component that renders it** (context.snippet-content):
    whenever a statement of the content of a snippet that was rendered while `c` was current is executed,
    `c` is the current component context, whatever the component is whose template contains the snippet. -/
theorem snippet_content {cfg : Cfg} {s : St} (hs : Reach cfg s) {a : Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt a e :: k) {c : Nat} (he : e.host = some c) : s.x.cur = some c :=
  (code_stmt.mp (hk ▸ (inv_reach hs).code)).1 c he

/-- **A call of a context function in the content of a snippet reads the context of the component that renders
    it** (context.snippet-content), on the client and during server rendering: the call logs what this
    component and its ancestors have set, and no error, whatever the component that contains the snippet has
    set. -/
theorem snippet_read {cfg : Cfg} {s : St} (hs : Reach cfg s) {l : Nat} {q : Query} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.read l q) e :: k) {c : Nat} (he : e.host = some c) (hset : Settled s.x s.born c) :
    (step cfg s).log = s.log ++ [(l, reads s.x c q)] := by
  have hcur := snippet_content hs hk he
  have hi := inv_reach hs
  rw [stmt_code cfg hk]
  simp only [query_reads hi.core.maps hcur (hi.lt c hcur) hset]

/-- **An expression of a snippet reads the context of the component that renders the snippet, at first and
    whenever it is evaluated again** (context.snippet-content): the statement in `s` is a reaction of the
    content of a snippet (an expression, a block, an attachment, ...) that was rendered while `c` was
    current. In every run of it, a call of a context function logs what `c` and its ancestors have set. -/
theorem snippet_expression {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {kind : EKind}
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.effect kind fn) e :: k)
    (hkind : kind ≠ .user) {c : Nat} (he : e.host = some c) :
    (step cfg s).rs.length = s.rs.length + 1 ∧
    ∀ {t : St}, Later cfg (step cfg s) t → act t.code = some (.react s.rs.length) →
      t.x.cur = some c ∧
      ∀ {l : Nat} {q : Query} {e' : Env} {k' : List Instr}, t.code = .stmt (.read l q) e' :: k' →
        Settled t.x t.born c → (step cfg t).log = t.log ++ [(l, reads t.x c q)] := by
  have hc := snippet_content hs hk he
  have hlen : (step cfg s).rs.length = s.rs.length + 1 := by
    simp only [step, hk, exec, hcl, Bool.false_eq_true, ite_false, hkind]
    split <;> simp [create]
  refine ⟨hlen, fun {t} ht ha => ⟨?_, fun hk' hset => ?_⟩⟩
  · exact (reaction_context hs (Nat.le_refl _) (by omega) ht ha).trans hc
  · exact in_reaction hs hc (Nat.le_refl _) (by omega) ht ha hk' hset

/-! ## setContext after the initialization -/

theorem isInit_eq {s : St} {c : Nat} {b : Bool} (h : s.inited[c]? = some b) : s.isInit c = b := by
  simp [St.isInit, List.getD_eq_getElem?_getD, h]

/-- What `setContext(k, v)` does in async mode (context.set.after-init): with a current component context,
    it throws `set_context_after_init` exactly when the initialization of the instance has finished or a
    reaction runs. Then no value of a key changes in any context; otherwise it returns `v` and the entry is
    added to the current context. -/
theorem set_async {cfg : Cfg} (hm : cfg.async = true) {s : St} (hs : Reach cfg s) {l : Nat} {kv vv : Lit} {e : Env}
    {k : List Instr} (hk : s.code = .stmt (.set l kv vv) e :: k) {c : Nat} (hc : s.x.cur = some c) :
    let t := step cfg s
    (s.inited[c]? = some true ∨ s.run ≠ none →
      t.log = s.log ++ [(l, .err "set_context_after_init")] ∧ t.x.sets = s.x.sets ∧
        ∀ i, mapOf t.x.recs i = mapOf s.x.recs i) ∧
    (s.inited[c]? = some false ∧ s.run = none →
      t.log = s.log ++ [(l, .val vv.val)] ∧ t.x.sets = s.x.sets ++ [(c, kv.val, vv.val)]) := by
  intro t
  have hi := inv_reach hs
  have hcl := hi.lt c hc
  have heq := setContext_closed cfg hi.core.maps hc hcl kv.val vv.val
  have ht : t = { s with x := (setContext cfg s kv.val vv.val).1, born := touch s.x s.born, code := k,
                         log := s.log ++ [(l, (setContext cfg s kv.val vv.val).2)] } := by
    show step cfg s = _; simp only [step, hk, exec]
  constructor
  · intro h
    have hb : (cfg.async && (s.isInit c || s.run.isSome)) = true := by
      rcases h with h | h
      · simp [hm, isInit_eq h]
      · cases hr : s.run with
        | none => exact absurd hr h
        | some r => simp [hm]
    simp only [hb, ite_true] at heq
    rw [ht, heq]
    exact ⟨rfl, rfl, fun i => mapOf_touch hi.core.maps.wf c i i (Nat.le_refl _)⟩
  · rintro ⟨h1, h2⟩
    have hb : (cfg.async && (s.isInit c || s.run.isSome)) = false := by simp [hm, isInit_eq h1, h2]
    rw [hb] at heq
    rw [ht, heq]
    exact ⟨rfl, rfl⟩

/-- **`setContext` after the synchronous initialization throws in async mode** (context.set.after-init): in
    every run of a reaction `r` of a component (an effect or a derived), the first one or a later one, and in
    the part of an instance script after an `await`, directly or through functions of other modules, the
    call throws `set_context_after_init`, and the map of no context changes. The hypothesis `plain` leaves
    out the content of a branch that a block creates, for which `set_async` gives the condition. -/
theorem set_after_init {cfg : Cfg} (hm : cfg.async = true) {s : St} (hs : Reach cfg s) {l : Nat} {kv vv : Lit}
    {e : Env} {k : List Instr} (hk : s.code = .stmt (.set l kv vv) e :: k) {c : Nat}
    (h : (∃ r, act s.code = some (.react r) ∧ plain s.code = true ∧ s.x.cur = some c) ∨
      act s.code = some (.resumed c)) :
    let t := step cfg s
    t.log = s.log ++ [(l, .err "set_context_after_init")] ∧ t.x.sets = s.x.sets ∧
      ∀ i, mapOf t.x.recs i = mapOf s.x.recs i := by
  rcases h with ⟨r, ha, hp, hc⟩ | ha
  · exact (set_async hm hs hk hc).1 (.inr (by rw [running_plain hs ha hp]; simp))
  · have hc : s.x.cur = some c := by rw [current hs, ha]; rfl
    exact (set_async hm hs hk hc).1 (.inl ((initialized hs c).2 ha))

/-- During the initialization of an instance `setContext` works in async mode as well, also in a component
    that is created by an effect or after the start of the application (context.set, context.set.after-init). -/
theorem set_during_init {cfg : Cfg} (hm : cfg.async = true) {s : St} (hs : Reach cfg s) {l : Nat} {kv vv : Lit}
    {e : Env} {k : List Instr} (hk : s.code = .stmt (.set l kv vv) e :: k) {c : Nat}
    (ha : act s.code = some (.init c)) :
    let t := step cfg s
    t.log = s.log ++ [(l, .val vv.val)] ∧ t.x.sets = s.x.sets ++ [(c, kv.val, vv.val)] := by
  have hc : s.x.cur = some c := by rw [current hs, ha]; rfl
  exact (set_async hm hs hk hc).2 ⟨(initialized hs c).1 ha, running hs (by rw [ha]; simp)⟩

/-- Without a current component context `setContext` throws `lifecycle_outside_component`, also in async mode
    (sec-setcontext step 1). -/
theorem set_outside {cfg : Cfg} {s : St} {l : Nat} {kv vv : Lit} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.set l kv vv) e :: k) (hc : s.x.cur = none) :
    (step cfg s).log = s.log ++ [(l, .err "lifecycle_outside_component")] ∧ (step cfg s).x = s.x := by
  simp [step, hk, exec, setContext, getMap_none hc, outside]

/-- When async mode is not enabled, `setContext` never throws `set_context_after_init`
    (context.set.after-init requires the error in async mode only). -/
theorem set_sync {cfg : Cfg} (hm : cfg.async = false) {s : St} (hs : Reach cfg s) {l : Nat} {kv vv : Lit}
    {e : Env} {k : List Instr} (hk : s.code = .stmt (.set l kv vv) e :: k) {c : Nat} (hc : s.x.cur = some c) :
    (step cfg s).log = s.log ++ [(l, .val vv.val)] := by
  have hi := inv_reach hs
  have heq := setContext_closed cfg hi.core.maps hc (hi.lt c hc) kv.val vv.val
  simp only [step, hk, exec, heq, hm]
  simp

/-! ## Lifecycle functions outside of a component -/

/-- What a lifecycle function that throws leaves as it is: only the log and the control stack change. -/
def Unchanged (s t : St) (k : List Instr) (l : Nat) (o : Out) : Prop :=
  t = { s with code := k, log := s.log ++ [(l, o)] }

/-- **The lifecycle functions throw outside of a component** (lifecycle.outside): on the client, in code
    that is part of no initialization, no reaction and no instance script (an event handler, a timer
    callback, code of the page), and in functions of other modules that this code calls, each of `onMount`,
    `onDestroy`, `beforeUpdate` and `afterUpdate` throws `lifecycle_outside_component`; nothing is
    registered and no effect is created. -/
theorem lifecycle_outside {cfg : Cfg} (hcl : cfg.server = false) {s : St} (hs : Reach cfg s) {l : Nat} {h : Hook}
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k)
    (ha : act s.code = none) : Unchanged s (step cfg s) k l (.err "lifecycle_outside_component") := by
  have hc : s.x.cur = none := by rw [current hs, ha]; rfl
  simp only [Unchanged, step, hk, exec, lifecycle, hcl, hc]
  rfl

/-- The error is thrown in this case only (lifecycle.outside): with a current component context `onMount` and
    `onDestroy` do not throw. -/
theorem lifecycle_inside {cfg : Cfg} {s : St} {l : Nat} {h : Hook} (hh : h.update = false) {fn : List Stmt} {e : Env}
    {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k) {c : Nat} (hc : s.x.cur = some c) :
    (step cfg s).log = s.log ++ [(l, .val .undef)] := by
  simp only [step, hk, exec, lifecycle, hc, hh]
  split
  · rfl
  · split <;> rfl

theorem act_stmts (as : List Stmt) (e : Env) (t : List Instr) : act (stmts as e ++ t) = act t := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

/-- A call of a function of another module is part of the same activity, with the same component context
    (lifecycle.during-init, lifecycle.outside). -/
theorem call_act (cfg : Cfg) {s : St} {fn : List Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.call fn) e :: k) :
    act (step cfg s).code = act s.code ∧ (step cfg s).x = s.x ∧ (step cfg s).code = stmts fn e ++ k := by
  have : step cfg s = { s with code := stmts fn e ++ k } := by simp only [step, hk, exec]
  rw [this, hk]; exact ⟨act_stmts _ _ _, rfl, rfl⟩

/-- The code of an event handler, a timer callback or the page is part of no component when it starts
    (lifecycle.outside, context.outside); the continuation of an instance script is not such code. -/
theorem handler_act (s : St) (ev : Event) : act (dispatch s ev).code = none := by
  cases ev with
  | run fn => exact act_stmts _ _ _
  | click h =>
    show act ((match s.handlers[h]? with | some f => stmts f.body f.env | none => []) ++ [.flush]) = none
    split
    · exact act_stmts _ _ _
    · rfl
  | resume =>
    show act ((s.waiting.map fun w => .resume w.1 w.2.1 w.2.2) ++ [.flush]) = none
    induction s.waiting with
    | nil => rfl
    | cons w ws ih => exact ih

/-! ## beforeUpdate and afterUpdate -/

/-- The mode of a component context is that of its component, from the instantiation on
    (lifecycle.legacy-only, sec-legacy-lifecycle-registration step 3). -/
theorem mode_later {cfg : Cfg} {s t : St} (hs : Reach cfg s) {runes : Bool} {script template children : List Stmt}
    {e : Env} {k : List Instr} (hk : s.code = .stmt (.comp runes script template children) e :: k)
    (ht : Later cfg (step cfg s) t) :
    (step cfg s).x.recs.length = s.x.recs.length + 1 ∧ t.runes[s.x.recs.length]? = some runes := by
  have hl := (inv_reach hs).core.lenR
  constructor
  · simp [step, hk, exec, enter]
  · refine (grow_later (.step hs) ht).runes _ _ ?_
    simp [step, hk, exec, enter, ← hl]

/-- **`beforeUpdate` and `afterUpdate` throw in a runes mode component** (lifecycle.legacy-only): on the client,
    whenever the component context of a runes mode component is current, the call throws
    `lifecycle_legacy_only`, and nothing is registered and no effect is created. -/
theorem legacy_only {cfg : Cfg} (hcl : cfg.server = false) {s : St} {l : Nat} {h : Hook} (hh : h.update = true)
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k) {c : Nat}
    (hc : s.x.cur = some c) (hr : s.runes[c]? = some true) :
    Unchanged s (step cfg s) k l (.err "lifecycle_legacy_only") := by
  simp only [Unchanged, step, hk, exec, lifecycle, hcl, hc, hh, List.getD_eq_getElem?_getD, hr]
  rfl

/-- **During the initialization of a component in runes mode** (lifecycle.legacy-only): the step from `s`
    instantiates a runes mode component; at every later point of the initialization of this instance,
    directly or through functions of other modules, `beforeUpdate` and `afterUpdate` throw
    `lifecycle_legacy_only` and register nothing. -/
theorem legacy_only_init {cfg : Cfg} (hcl : cfg.server = false) {s t : St} (hs : Reach cfg s)
    {script template children : List Stmt} {e : Env} {k : List Instr}
    (hk : s.code = .stmt (.comp true script template children) e :: k) (ht : Later cfg (step cfg s) t)
    (ha : act t.code = some (.init s.x.recs.length)) {l : Nat} {h : Hook} (hh : h.update = true) {fn : List Stmt}
    {e' : Env} {k' : List Instr} (hk' : t.code = .stmt (.hook l h fn) e' :: k') :
    Unchanged t (step cfg t) k' l (.err "lifecycle_legacy_only") := by
  have hc : t.x.cur = some s.x.recs.length := by rw [current (ht.reach (.step hs)), ha]; rfl
  exact legacy_only hcl hh hk' hc (mode_later hs hk ht).2

/-- In a legacy component they do not throw: the callback is registered with the current context
    (sec-legacy-lifecycle-registration step 4). -/
theorem legacy_registers {cfg : Cfg} (hcl : cfg.server = false) {s : St} {l : Nat} {h : Hook}
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k) {c : Nat}
    (hc : s.x.cur = some c) (hr : s.runes[c]? = some false) :
    (step cfg s).log = s.log ++ [(l, .val .undef)] ∧
      (step cfg s).legacy = s.legacy ++ [(c, h.list, ⟨h.fn fn, e⟩)] := by
  simp only [step, hk, exec, lifecycle, hcl, hc, List.getD_eq_getElem?_getD, hr]
  exact ⟨rfl, rfl⟩

/-- **During server rendering `beforeUpdate` and `afterUpdate` do nothing** (lifecycle.legacy-only): in a runes
    mode or a legacy component, or outside of a component, they return undefined, and the state is what it
    was. The same holds for `onMount` (lifecycle.onmount.server). -/
theorem server_nothing {cfg : Cfg} (hsv : cfg.server = true) {s : St} {l : Nat} {h : Hook}
    (_hh : h.update = true ∨ h = .onMount)
    {fn : List Stmt} {e : Env} {k : List Instr} (hk : s.code = .stmt (.hook l h fn) e :: k) :
    Unchanged s (step cfg s) k l (.val .undef) := by
  simp only [Unchanged, step, hk, exec, lifecycle, hsv, ite_true]

/-- What does not exist during server rendering: an effect, or a registered callback. -/
structure Bare (s : St) : Prop where
  rs : ∀ R ∈ s.rs, R.kind = .derived
  deferred : s.deferred = []
  legacy : s.legacy = []

theorem bare_modify {rs : List Reac} (h : ∀ R ∈ rs, R.kind = .derived) (i : Nat) (f : Reac → Reac)
    (hf : ∀ R, (f R).kind = R.kind) : ∀ R ∈ rs.modify i f, R.kind = .derived := by
  intro R hR
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hR
  rw [List.getElem?_modify] at hj
  cases hq : rs[j]? with
  | none => simp [hq] at hj
  | some Q =>
    have hQ := h Q (List.mem_of_getElem? hq)
    by_cases e : i = j
    · simp [e, hq] at hj; subst hj; exact (hf Q).trans hQ
    · simp [e, hq] at hj; subst hj; exact hQ

theorem bare_dep {s : St} (h : Bare s) (d : Dep) : ∀ R ∈ (addDep s d).rs, R.kind = .derived := by
  unfold addDep
  split
  · exact h.rs
  · exact bare_modify h.rs _ _ fun R => by split <;> rfl

theorem bare_exec {cfg : Cfg} (hsv : cfg.server = true) {s : St} (h : Bare s) (e : Env) (t : List Instr) (a : Stmt) :
    Bare (exec cfg s e t a) := by
  cases a with
  | state i => simp only [exec]; rw [addDep_rs]; exact ⟨bare_dep h _, h.deferred, h.legacy⟩
  | hook l k fn => simp only [exec, lifecycle, hsv, ite_true]; exact ⟨h.rs, h.deferred, h.legacy⟩
  | derived d fn =>
    refine ⟨?_, h.deferred, h.legacy⟩
    intro R hR
    rcases List.mem_append.mp hR with hR | hR
    · exact h.rs R hR
    · rw [List.mem_singleton.mp hR]
  | effect k fn => simp only [exec, hsv, ite_true]; exact ⟨h.rs, h.deferred, h.legacy⟩
  | guard i odd body => simp only [exec, hsv, ite_true]; exact ⟨h.rs, h.deferred, h.legacy⟩
  | mount opt runes script template => simp only [exec, hsv, ite_true]; exact ⟨h.rs, h.deferred, h.legacy⟩
  | teardown fn =>
    simp only [exec]
    split
    · exact ⟨h.rs, h.deferred, h.legacy⟩
    · exact ⟨bare_modify h.rs _ (fun R => { R with teardowns := _ }) fun R => rfl, h.deferred, h.legacy⟩
  | use d => simp only [exec]; split <;> exact ⟨h.rs, h.deferred, h.legacy⟩
  | render => simp only [exec]; split <;> exact ⟨h.rs, h.deferred, h.legacy⟩
  | read | set | say | inc | call | handler | await | comp => exact ⟨h.rs, h.deferred, h.legacy⟩

theorem bare_step {cfg : Cfg} (hsv : cfg.server = true) {s : St} (h : Bare s) : Bare (step cfg s) := by
  have hb : ∀ {t : St}, t.rs = s.rs → t.deferred = s.deferred → t.legacy = s.legacy → Bare t := fun h1 h2 h3 =>
    ⟨by rw [h1]; exact h.rs, h2.trans h.deferred, h3.trans h.legacy⟩
  have hcb : ∀ c k, callbacks s c k = [] := fun c k => by simp [callbacks, h.legacy]
  cases hs : s.code with
  | nil => simp only [step, hs]; exact h
  | cons i t =>
    cases i with
    | stmt a e => simp only [step, hs]; exact bare_exec hsv h e t a
    | script as e c => simp only [step, hs]; split <;> exact hb rfl rfl rfl
    | legacyInit c =>
      simp only [step, hs, legacyInit, hcb]
      exact ⟨h.rs, by simp [h.deferred], by simp [h.legacy]⟩
    | endInit c p q =>
      have hd : due s c = [] := by simp [due, h.deferred, hcb]
      simp only [step, hs, hd]
      exact ⟨by simpa using h.rs, by simp [h.deferred], by simp [h.legacy]⟩
    | endMount | endBranch | endTears | resume | endResume | passR | passU =>
      simp only [step, hs]; exact hb rfl rfl rfl
    | endRun r p q f =>
      simp only [step, hs]
      exact ⟨bare_modify h.rs _ (fun R => { R with ver := R.ver + 1 }) fun R => rfl, h.deferred, h.legacy⟩
    | refresh r =>
      simp only [step, hs]
      split
      · exact hb rfl rfl rfl
      · split
        · exact hb rfl rfl rfl
        · split <;> exact hb rfl rfl rfl
    | scan r ds => simp only [step, hs]; split <;> exact hb rfl rfl rfl
    | dep r => simp only [step, hs]; rw [addDep_rs]; exact ⟨bare_dep h _, h.deferred, h.legacy⟩
    | cmp r d v ds => simp only [step, hs]; split <;> exact hb rfl rfl rfl
    | tears r =>
      simp only [step, hs]
      split
      · exact hb rfl rfl rfl
      · refine ⟨?_, h.deferred, h.legacy⟩
        intro R hR
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
        have := bare_modify h.rs r (fun R => { R with teardowns := [] }) (fun R => rfl) Q hQ
        unfold detach; split <;> exact this
    | start r =>
      simp only [step, hs]
      split
      · exact hb rfl rfl rfl
      · exact ⟨bare_modify h.rs r (fun R => { R with deps := [], ran := true }) fun R => rfl, h.deferred, h.legacy⟩
    | kill r =>
      simp only [step, hs]
      split
      · exact ⟨bare_modify h.rs r (fun R => { R with alive := false }) fun R => rfl, h.deferred, h.legacy⟩
      · exact hb rfl rfl rfl
    | flush => simp only [step, hs]; split <;> exact hb rfl rfl rfl

/-- **During server rendering no lifecycle callback is ever stored or run** (lifecycle.legacy-only,
    lifecycle.onmount.server): in every state that a server render reaches there is no effect, no deferred
    effect and no registered callback, in runes mode and in legacy mode components. (The callbacks of
    `onDestroy`, which the server runs after the rendering, are not modelled.) -/
theorem server_no_effects {cfg : Cfg} (hsv : cfg.server = true) {s : St} (hs : Reach cfg s) : Bare s := by
  induction hs with
  | init => exact ⟨by simp, rfl, rfl⟩
  | step _ ih => exact bare_step hsv ih
  | event ev _ _ ih => cases ev <;> exact ⟨ih.rs, ih.deferred, ih.legacy⟩

end SvelteRender.Pkg15Components07
