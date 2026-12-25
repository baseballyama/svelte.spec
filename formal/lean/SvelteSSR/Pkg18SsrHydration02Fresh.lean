/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: a render does not see the instances of earlier
  renders (api.render.independent). `Rel J g m m'` says that `m'`, run after the variables `J` of
  instances that exist already, does what `m` does without them: the same completion, the same events up to
  the addresses of the variables, the same effects, and the variables `J` keep their values. Every template
  and component has the property (`rComp_rel`).
-/
import SvelteSSR.Pkg18SsrHydration02Results

namespace SvelteSSR.Pkg18SsrHydration02

set_option linter.unusedSimpArgs false

/-- The event with the addresses moved by `k`. -/
def Ev.shift (k : Nat) : Ev → Ev
  | .alloc a v => .alloc (a + k) v
  | .write a v => .write (a + k) v
  | .wb p a v => .wb p (a + k) v
  | e => e

/-- The callback with the addresses moved by `k`. -/
def Cb.shift (k : Nat) (c : Cb) : Cb := { c with vars := c.vars.map (· + k) }

/-- The environment with the addresses moved by `k`. -/
def Env.shift (k : Nat) (env : Env) : Env := { env with vars := env.vars.map (· + k) }

/-- The state with the variables `J` of earlier instances before the others. -/
def St.shift (J : List Val) (s : St) : St :=
  { s with
    cells := J ++ s.cells
    own := s.own.map (Cb.shift J.length)
    cbs := s.cbs.map (Cb.shift J.length)
    trace := s.trace.map (Ev.shift J.length) }

/-- `m'` with the variables `J` does what `m` does without them. -/
def Rel (J : List Val) {α β : Type} (g : α → β) (m : M α) (m' : M β) : Prop :=
  ∀ s, m' (s.shift J) = ((m s).1.map g, (m s).2.shift J)

section
variable {J : List Val}

theorem rel_pure {α β : Type} (g : α → β) (a : α) : Rel J g (M.pure a) (M.pure (g a)) := fun s => by
  simp only [pure_apply, Except.map]

theorem rel_bind {α β γ δ : Type} {g : α → β} {h : γ → δ} {m : M α} {m' : M β} {f : α → M γ} {f' : β → M δ}
    (hm : Rel J g m m') (hf : ∀ a, Rel J h (f a) (f' (g a))) : Rel J h (M.bind m f) (M.bind m' f') := fun s => by
  have h1 := hm s
  rcases hs : m s with ⟨_ | a, s1⟩
  · rw [hs] at h1; rw [bind_error hs, bind_error h1]; rfl
  · rw [hs] at h1; rw [bind_ok hs, bind_ok h1]; exact hf a s1

theorem shift_emit (s : St) (e : Ev) : (s.emit e).shift J = (s.shift J).emit (e.shift J.length) := by
  simp [St.emit, St.shift]

theorem rel_emit (e : Ev) (e' : Ev) (h : e' = e.shift J.length) : Rel J id (emit e) (emit e') := fun s => by
  subst h; simp only [emit, shift_emit]; rfl

theorem rel_raise {α β : Type} (g : α → β) (v : Val) : Rel J g (raise v : M α) (raise v) := fun s => by
  simp only [raise, shift_emit]; rfl

theorem rel_state {α β : Type} {g : α → β} {m : M α} {m' : M β} (a : St → α) (a' : St → β) (t : St → St)
    (h : ∀ s, m s = (.ok (a s), t s)) (h' : ∀ s, m' s = (.ok (a' s), t s))
    (ha : ∀ s, a' (s.shift J) = g (a s)) (ht : ∀ s, t (s.shift J) = (t s).shift J) : Rel J g m m' := fun s => by
  rw [h, h', ha, ht]; rfl

theorem getElem_shift (a : Nat) (l : List Val) : (J ++ l)[a + J.length]? = l[a]? := by
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem set_shift (a : Nat) (v : Val) (l : List Val) : (J ++ l).set (a + J.length) v = J ++ l.set a v := by
  rw [List.set_append_right _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem rel_readCell (a : Option Nat) : Rel J id (readCell a) (readCell (a.map (· + J.length))) := fun s => by
  cases a with
  | none => rfl
  | some a => simp only [readCell, Option.map_some, Option.bind_some, St.shift, getElem_shift]; rfl

theorem rel_writeCell (a : Option Nat) (v : Val) :
    Rel J id (writeCell a v) (writeCell (a.map (· + J.length)) v) := fun s => by
  cases a with
  | none => rfl
  | some a => simp only [writeCell, Option.map_some, St.shift, set_shift, St.emit, List.map_append]; rfl

theorem rel_alloc (v : Val) : Rel J (· + J.length) (alloc v) (alloc v) := fun s => by
  simp only [alloc, St.shift, St.emit, List.map_append, List.length_append, List.append_assoc, Except.map]
  rw [Nat.add_comm J.length]
  rfl

theorem rel_ctxRef : Rel J id ctxRef ctxRef := fun s => by
  unfold ctxRef
  rcases hc : s.cur with _ | ⟨_ | r, cs⟩
  · rw [show (s.shift J).cur = [] from hc]; exact rel_raise id _ s
  · rw [show (s.shift J).cur = none :: cs from hc]; rfl
  · rw [show (s.shift J).cur = some r :: cs from hc]; rfl

theorem rel_getCtx (p : IPath) (k : String) : Rel J id (getCtx p k) (getCtx p k) := by
  simp only [getCtx, bind_eq, pure_eq]
  exact rel_bind rel_ctxRef fun r => rel_bind (g := id) (fun s => rfl) fun m =>
    rel_bind (rel_emit _ _ rfl) fun _ => rel_pure id _

theorem rel_hasCtx (p : IPath) (k : String) : Rel J id (hasCtx p k) (hasCtx p k) := by
  simp only [hasCtx, bind_eq, pure_eq]
  exact rel_bind rel_ctxRef fun r => rel_bind (g := id) (fun s => rfl) fun m =>
    rel_bind (rel_emit _ _ rfl) fun _ => rel_pure id _

theorem rel_ctxKeys (p : IPath) : Rel J id (ctxKeys p) (ctxKeys p) := by
  simp only [ctxKeys, bind_eq, pure_eq]
  exact rel_bind rel_ctxRef fun r => rel_bind (g := id) (fun s => rfl) fun m =>
    rel_bind (rel_emit _ _ rfl) fun _ => rel_pure id _

theorem rel_setCtx (p : IPath) (k : String) (v : Val) : Rel J id (setCtx p k v) (setCtx p k v) := by
  simp only [setCtx, bind_eq, pure_eq]
  exact rel_bind rel_ctxRef fun r => rel_bind (g := id) (fun s => rfl) fun m => rel_emit _ _ rfl

theorem vars_shift (env : Env) (i : Nat) : (env.shift J.length).vars[i]? = env.vars[i]?.map (· + J.length) := by
  simp [Env.shift]

theorem add_shift (env : Env) (a : Nat) : (env.shift J.length).add (a + J.length) = (env.add a).shift J.length := by
  simp [Env.shift, Env.add]

theorem ev_rel (env : Env) (e : Expr) : Rel J id (ev env e) (ev (env.shift J.length) e) := by
  induction e with
  | lit v => exact rel_pure id v
  | var _ => simp only [ev, vars_shift]; exact rel_readCell _
  | mod _ => exact fun s => rfl
  | ctx _ => exact rel_getCtx _ _
  | hasCtx _ => exact rel_hasCtx _ _
  | ctxKeys => exact rel_ctxKeys _
  | aborted => exact fun s => rfl
  | log _ e ih =>
    simp only [ev, bind_eq, pure_eq]
    exact rel_bind ih fun _ => rel_bind (rel_emit _ _ rfl) fun _ => rel_pure id _
  | set _ e ih =>
    simp only [ev, bind_eq, pure_eq, vars_shift]
    exact rel_bind ih fun _ => rel_bind (rel_writeCell _ _) fun _ => rel_pure id _
  | setMod _ e ih =>
    simp only [ev, bind_eq, pure_eq]
    exact rel_bind ih fun _ => rel_bind (g := id) (fun s => rfl) fun _ => rel_pure id _
  | push _ e ih =>
    simp only [ev, bind_eq, pure_eq, vars_shift]
    exact rel_bind ih fun _ => rel_bind (rel_readCell _) fun _ => rel_bind (rel_writeCell _ _) fun _ => rel_pure id _
  | cat a b iha ihb =>
    simp only [ev, bind_eq, pure_eq]
    exact rel_bind iha fun _ => rel_bind ihb fun _ => rel_pure id _
  | fail e ih =>
    simp only [ev, bind_eq]
    exact rel_bind ih fun _ => rel_raise id _
  | seq a b iha ihb =>
    simp only [ev, bind_eq]
    exact rel_bind iha fun _ => ihb

theorem evAt_rel (env : Env) (q : Pos) (e : Expr) : Rel J id (evAt env q e) (evAt (env.shift J.length) q e) := by
  simp only [evAt, bind_eq, pure_eq]
  exact rel_bind (rel_emit _ _ rfl) fun _ => rel_bind (ev_rel env e) fun _ => rel_bind (rel_emit _ _ rfl) fun _ =>
    rel_pure id _

theorem rAttrs_rel (env : Env) (q : Pos) : ∀ (as : List Attr) (k : Nat) (acc : AAcc),
    Rel J id (rAttrs env q k as acc) (rAttrs (env.shift J.length) q k as acc)
  | [], _, _ => rel_pure id _
  | a :: as, k, _ => by
    simp only [rAttrs, bind_eq]
    exact rel_bind (evAt_rel env _ _) fun _ => rAttrs_rel env q as (k + 1) _

theorem rExprs_rel (env : Env) (q : Pos) : ∀ (as : List Expr) (k : Nat),
    Rel J id (rExprs env q k as) (rExprs (env.shift J.length) q k as)
  | [], _ => rel_pure id _
  | a :: as, k => by
    simp only [rExprs, bind_eq, pure_eq]
    exact rel_bind (evAt_rel env _ _) fun _ => rel_bind (rExprs_rel env q as (k + 1)) fun _ => rel_pure id _

theorem rArgs_rel (env : Env) (q : Pos) : ∀ (as : List Arg) (k : Nat),
    Rel J id (rArgs env q k as) (rArgs (env.shift J.length) q k as)
  | [], _ => rel_pure id _
  | .prop .. :: as, k => by
    simp only [rArgs, bind_eq, pure_eq]
    exact rel_bind (evAt_rel env _ _) fun _ => rel_bind (rArgs_rel env q as (k + 1)) fun _ => rel_pure id _
  | .spread .. :: as, k => by
    simp only [rArgs, bind_eq, pure_eq]
    exact rel_bind (evAt_rel env _ _) fun _ => rel_bind (rArgs_rel env q as (k + 1)) fun _ => rel_pure id _
  | .bind .. :: as, k => by simp only [rArgs]; exact rArgs_rel env q as (k + 1)

/-- The bindings with the addresses moved by `k`. -/
def bshift (k : Nat) (bs : List (String × Nat)) : List (String × Nat) := bs.map fun b => (b.1, b.2 + k)

theorem lookup_bshift (k : Nat) (n : String) : ∀ bs : List (String × Nat),
    (bshift k bs).lookup n = (bs.lookup n).map (· + k)
  | [] => rfl
  | (m, a) :: bs => by
    simp only [bshift, List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_bshift k n bs

theorem bindsOf_shift (env : Env) : ∀ as : List Arg,
    bindsOf (env.shift J.length) as = bshift J.length (bindsOf env as)
  | [] => rfl
  | .prop .. :: as => bindsOf_shift env as
  | .spread .. :: as => bindsOf_shift env as
  | .bind n i :: as => by
    simp only [bindsOf, vars_shift]
    cases env.vars[i]? with
    | none => exact bindsOf_shift env as
    | some a => simp only [Option.map_some, bindsOf_shift env as]; rfl

theorem allocs_rel : ∀ (vs : List Val) (env : Env),
    Rel J (Env.shift J.length) (allocs env vs) (allocs (env.shift J.length) vs)
  | [], env => rel_pure _ _
  | v :: vs, env => by
    simp only [allocs, bind_eq]
    exact rel_bind (rel_alloc v) fun a => by simp only [add_shift]; exact allocs_rel vs _

theorem propVal_rel (ps : List (String × Val)) (bs : List (String × Nat)) (n : String) :
    Rel J id (propVal ps bs n) (propVal ps (bshift J.length bs) n) := by
  unfold propVal
  rw [lookup_bshift]
  cases bs.lookup n with
  | none => exact rel_pure id _
  | some a => exact rel_readCell (some a)

theorem rParams_rel (ps : List (String × Val)) (bs : List (String × Nat)) : ∀ (ds : List Param) (env : Env),
    Rel J (Env.shift J.length) (rParams ps bs env ds) (rParams ps (bshift J.length bs) (env.shift J.length) ds)
  | [], env => rel_pure _ _
  | d :: ds, env => by
    have hr : ∀ v, Rel J (Env.shift J.length) (M.bind (alloc v) fun a => rParams ps bs (env.add a) ds)
        (M.bind (alloc v) fun a => rParams ps (bshift J.length bs) ((env.shift J.length).add a) ds) := fun v =>
      rel_bind (rel_alloc v) fun a => by simp only [add_shift]; exact rParams_rel ps bs ds _
    unfold rParams
    simp only [bind_eq, pure_eq]
    refine rel_bind (propVal_rel ps bs _) fun v => ?_
    simp only [id]
    generalize d.fallback = fb
    cases v <;> cases fb <;> simp only [pure_bind]
    all_goals first
      | exact hr _
      | exact rel_bind (ev_rel env _) hr

theorem rScript_rel (C : Cfg) : ∀ (ss : List Stmt) (env : Env),
    Rel J (Env.shift J.length) (rScript C env ss) (rScript C (env.shift J.length) ss)
  | [], env => rel_pure _ _
  | .letv e :: ss, env => by
    unfold rScript
    simp only [bind_eq, pure_eq]
    exact rel_bind (ev_rel env e) fun v => rel_bind (rel_alloc _) fun a => by
      simp only [add_shift]; exact rScript_rel C ss _
  | .expr e :: ss, env => by
    unfold rScript
    simp only [bind_eq, pure_eq]
    exact rel_bind (ev_rel env e) fun v => rScript_rel C ss _
  | .setCtx c e :: ss, env => by
    unfold rScript
    simp only [bind_eq, pure_eq]
    exact rel_bind (ev_rel env e) fun v => rel_bind (rel_setCtx _ _ _) fun _ => rScript_rel C ss _
  | .onDestroy e :: ss, env => by
    unfold rScript
    simp only [bind_eq, pure_eq]
    refine rel_bind (g := id) (fun s => ?_) fun _ => rScript_rel C ss _
    simp only [register, St.shift, St.emit, List.map_append]
    rfl
  | .hydr c e :: ss, env => by
    unfold rScript
    cases C.hydrErr with
    | some c => exact rel_raise _ _
    | none =>
      simp only [bind_eq, pure_eq]
      refine rel_bind (ev_rel env e) fun v => rel_bind (g := id) (fun s => ?_) fun _ => rScript_rel C ss _
      unfold hydrPut
      simp only [id, show (s.shift J).hydr = s.hydr from rfl]
      split
      · rfl
      · exact rel_raise id _ s

theorem writeBack_rel (p : IPath) (bs : List (String × Nat)) : ∀ fs,
    Rel J id (writeBack p bs fs) (writeBack p (bshift J.length bs) fs)
  | [] => rel_pure id _
  | (n, v) :: fs => by
    simp only [writeBack, bind_eq, pure_eq, lookup_bshift]
    cases bs.lookup n with
    | none => exact writeBack_rel p bs fs
    | some a =>
      refine rel_bind (g := id) (fun s => ?_) fun _ => writeBack_rel p bs fs
      simp only [writeBack1]
      rw [show (s.shift J).cells[a + J.length]? = s.cells[a]? from getElem_shift a _]
      split
      · simp only [St.shift, St.emit, set_shift, List.map_append]; rfl
      · rfl

theorem finals_shift (s : St) : ∀ (ds : List Param) (vs : List Nat),
    finals ds (vs.map (· + J.length)) (s.shift J) = finals ds vs s
  | [], _ => by simp only [finals]
  | _ :: _, [] => by simp only [List.map_nil, finals]
  | d :: ds, a :: vs => by
    simp only [List.map_cons, finals, finals_shift s ds vs,
      show (s.shift J).cells[a + J.length]? = s.cells[a]? from getElem_shift a _]

theorem settle_rel (p : IPath) (T : Frag) (b b' : Nat → M Out) (h : ∀ t, Rel J id (b t) (b' t)) :
    ∀ n, Rel J id (settle p T b n) (settle p T b' n)
  | 0 => fun _ => rfl
  | n + 1 => by
    simp only [settle, bind_eq, pure_eq]
    refine rel_bind (g := id) (fun s => ?_) fun t => rel_bind (h t) fun o => rel_bind (g := id) (fun s => rfl) fun d => ?_
    · simp only [startRender, St.shift, St.emit, List.map_append]; rfl
    · simp only [id]
      split
      · exact rel_pure id _
      · exact settle_rel p T b b' h n

theorem rItems_rel (f f' : Nat → String → M Out) (h : ∀ k x, Rel J id (f k x) (f' k x)) : ∀ xs k,
    Rel J id (rItems f k xs) (rItems f' k xs)
  | [], _ => rel_pure id _
  | x :: xs, k => by
    simp only [rItems, bind_eq, pure_eq]
    exact rel_bind (h k x) fun _ => rel_bind (rItems_rel f f' h xs (k + 1)) fun _ => rel_pure id _

theorem part_rel {α β : Type} (g : α → β) (t : Nat) (q : Pos) (T : Frag) (b : Nat → M α) (b' : Nat → M β)
    (h : ∀ t, Rel J g (b t) (b' t)) : Rel J g (M.bind (startPart t q T) b) (M.bind (startPart t q T) b') :=
  rel_bind (g := id) (fun s => by simp only [startPart, St.shift, St.emit, List.map_append]; rfl) h

theorem endHead_rel (b : Bool) (o : Out) : Rel J id (endHead b o) (endHead b o) := by
  unfold endHead
  split
  · exact rel_pure id _
  · exact rel_emit _ _ rfl

theorem inst_rel {α β : Type} (g : α → β) (p : IPath) (src : Option (Nat × Pos)) (css : Option (Nat × String)) (b : Nat → M α)
    (b' : Nat → M β) (h : ∀ t, Rel J g (b t) (b' t)) : Rel J g (withInst p src css b) (withInst p src css b') := fun s => by
  have h1 := h s.nInst ((s.enter css).emit (.inst (s.nInst :: p) css src))
  have e : ((s.shift J).enter css).emit (.inst (s.nInst :: p) css src) =
      ((s.enter css).emit (.inst (s.nInst :: p) css src)).shift J := by
    simp [St.enter, St.shift, St.emit, Ev.shift]
  unfold withInst
  simp only [show (s.shift J).nInst = s.nInst from rfl, e, h1]
  simp [St.shift]

theorem guard_rel {α β : Type} (g : α → β) (b : M α) (b' : M β) (h : Option (Val → M α)) (h' : Option (Val → M β))
    (hb : Rel J g b b') (hh : (h = none ∧ h' = none) ∨ ∃ f f', h = some f ∧ h' = some f' ∧ ∀ v, Rel J g (f v) (f' v)) :
    Rel J g (guard b h) (guard b' h') := fun s => by
  have h1 := hb s
  unfold guard
  rw [h1]
  rcases b s with ⟨(v | _) | a, s1⟩
  · rcases hh with ⟨rfl, rfl⟩ | ⟨f, f', rfl, rfl, hf⟩
    · rfl
    · have := hf v (s1.emit .caught)
      rw [shift_emit] at this
      exact this
  · rfl
  · rfl

theorem tid_shift (env : Env) (t : Nat) : ({ env.shift J.length with tid := t } : Env) =
    ({ env with tid := t } : Env).shift J.length := rfl

theorem head_shift (env : Env) : ({ env.shift J.length with inHead := true } : Env) =
    ({ env with inHead := true } : Env).shift J.length := rfl

mutual
theorem rNode_rel (C : Cfg) : ∀ (n : Node) (env : Env) (q : Pos),
    Rel J id (rNode C env q n) (rNode C (env.shift J.length) q n)
  | .text _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]; exact rel_bind (evAt_rel env _ _) fun _ => rel_pure id _
  | .lit _, env, q => by unfold rNode; exact rel_pure id _
  | .html _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]; exact rel_bind (evAt_rel env _ _) fun _ => rel_pure id _
  | .title _, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]; exact rel_bind (evAt_rel env _ _) fun _ => rel_pure id _
  | .el _ as kids, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact rel_bind (rAttrs_rel env _ as _ _) fun _ => rel_bind (rFrag_rel C kids env _ _) fun _ => rel_pure id _
  | .dyn _ as kids, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine rel_bind (evAt_rel env _ _) fun v => ?_
    simp only [id]
    split
    · exact rel_bind (rAttrs_rel env _ as _ _) fun _ => rel_bind (rFrag_rel C kids env _ _) fun _ => rel_pure id _
    · exact rel_pure id _
  | .ifc brs, env, q => by unfold rNode; exact rBrs_rel C brs env q 0
  | .each _ body els, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine rel_bind (evAt_rel env _ _) fun v => ?_
    simp only [id]
    split
    · exact rFrag_rel C els env _ _
    · exact rItems_rel _ _ (fun k x => part_rel id _ _ body _ _ fun t => rel_bind (rel_alloc _) fun a => by
        simp only [add_shift, tid_shift]; exact rFrag_rel C body { (env.add a) with tid := t } _ _) _ _
  | .key _ body, env, q => by unfold rNode; exact rFrag_rel C body env _ _
  | .aw _ pend body, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine rel_bind (evAt_rel env _ _) fun v => ?_
    simp only [id]
    split
    · exact rFrag_rel C pend env _ _
    · exact rel_bind (rel_alloc _) fun a => by simp only [add_shift]; exact rFrag_rel C body (env.add a) _ _
  | .render args body, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine rel_bind (rExprs_rel env _ args _) fun vs => part_rel id _ _ body _ _ fun t => ?_
    exact rel_bind (allocs_rel vs env) fun env' => by
      simp only [tid_shift]; exact rFrag_rel C body { env' with tid := t } _ _
  | .comp args c, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq, bindsOf_shift]
    exact rel_bind (rArgs_rel env _ args _) fun ps => rel_bind (rComp_rel C c _ _ _ _ _) fun x =>
      rel_bind (writeBack_rel _ _ _) fun _ => rel_pure id _
  | .boundary body, env, q => by
    unfold rNode; exact guard_rel id _ _ _ _ (rFrag_rel C body env _ _) (.inl ⟨rfl, rfl⟩)
  | .boundaryF body failed, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    refine guard_rel id _ _ _ _ (rFrag_rel C body env _ _) ?_
    cases C.tf with
    | none => exact .inl ⟨rfl, rfl⟩
    | some tf =>
      refine .inr ⟨_, _, rfl, rfl, fun v => ?_⟩
      simp only
      split
      · exact rel_raise id _
      · exact part_rel id _ _ failed _ _ fun t => rel_bind (rel_alloc _) fun a => by
          simp only [add_shift, tid_shift]; exact rFrag_rel C failed { (env.add a) with tid := t } _ _
  | .head f, env, q => by
    unfold rNode; simp only [bind_eq, pure_eq]
    exact rel_bind (rel_emit _ _ rfl) fun _ => rel_bind (by
      simp only [head_shift]; exact rFrag_rel C f { env with inHead := true } _ _) fun o => rel_bind (endHead_rel _ o) fun _ => rel_pure id _

theorem rFrag_rel (C : Cfg) : ∀ (f : Frag) (env : Env) (q : Pos) (i : Nat),
    Rel J id (rFrag C env q i f) (rFrag C (env.shift J.length) q i f)
  | .nil, env, q, i => by unfold rFrag; exact rel_pure id _
  | .cons n rest, env, q, i => by
    unfold rFrag; simp only [bind_eq, pure_eq]
    exact rel_bind (rNode_rel C n env _) fun _ => rel_bind (rFrag_rel C rest env q (i + 1)) fun _ => rel_pure id _
  | .const _ rest, env, q, i => by
    unfold rFrag; simp only [bind_eq, pure_eq]
    exact rel_bind (evAt_rel env _ _) fun _ => rel_bind (rel_alloc _) fun a => by
      simp only [add_shift]; exact rFrag_rel C rest (env.add a) q (i + 1)

theorem rBrs_rel (C : Cfg) : ∀ (b : Brs) (env : Env) (q : Pos) (j : Nat),
    Rel J id (rBrs C env q j b) (rBrs C (env.shift J.length) q j b)
  | .els f, env, q, j => by unfold rBrs; exact rFrag_rel C f env _ _
  | .br _ f rest, env, q, j => by
    unfold rBrs; simp only [bind_eq, pure_eq]
    refine rel_bind (evAt_rel env _ _) fun v => ?_
    simp only [id]
    split
    · exact rFrag_rel C f env _ _
    · exact rBrs_rel C rest env q (j + 1)

/-- **An instance does not see the variables of the instances that exist already**
    (api.render.independent). -/
theorem rComp_rel (C : Cfg) : ∀ (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)),
    Rel J id (rComp C path src inHead props binds c) (rComp C path src inHead props (bshift J.length binds) c)
  | .mk params script body css, path, src, inHead, props, binds => by
    rw [rComp_eq, rComp_eq]
    refine inst_rel id path src css _ _ fun id' => ?_
    unfold instBody
    simp only [bind_eq, pure_eq]
    refine rel_bind (rParams_rel props binds params { path := id' :: path, inHead := inHead }) fun env => ?_
    refine rel_bind (rScript_rel C script env) fun env => ?_
    refine rel_bind (settle_rel _ body _ _ (fun t => by
      simp only [tid_shift]; exact rFrag_rel C body { env with tid := t } _ _) _) fun o => ?_
    refine rel_bind (g := id) (fun s => ?_) fun _ => rel_pure id _
    simp only [readFinals, Env.shift, finals_shift]
    rfl
end

theorem runCbs_rel : ∀ (cbs : List Cb) (first : Option Val) (s : St),
    runCbs (cbs.map (Cb.shift J.length)) first (s.shift J) =
      ((runCbs cbs first s).1, (runCbs cbs first s).2.shift J)
  | [], _, _ => rfl
  | cb :: cbs, first, s => by
    have h := ev_rel (J := J) { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted))
    rw [shift_emit] at h
    simp only [List.map_cons, runCbs]
    have h' : ev { vars := (cb.shift J.length).vars } (cb.shift J.length).body
        ((s.shift J).emit (.call (cb.shift J.length).id (s.shift J).aborted)) = _ := h
    rw [h']
    rcases ev { vars := cb.vars } cb.body (s.emit (.call cb.id s.aborted)) with ⟨(v | _) | a, s1⟩
    · simp only [Except.map]
      have := runCbs_rel cbs (first <|> some v) (s1.emit (.threw cb.id v))
      rw [shift_emit] at this
      exact this
    · exact runCbs_rel cbs first s1
    · exact runCbs_rel cbs first s1

end

theorem abort_shift (J : List Val) (s : St) : s.abort.shift J = (s.shift J).abort := by
  unfold St.abort
  simp only [show (s.shift J).aborted = s.aborted from rfl]
  split
  · rfl
  · rw [shift_emit]; rfl

theorem outside_shift (J : List Val) (s : St) : s.outside.shift J = (s.shift J).outside := rfl

/-- **A render does not see the instances of earlier renders** (api.render.independent). In a world with
    the variables `w.cells` of the instances of earlier renders, a render does what it does in a world
    without them (`fresh`): the same result or exception, the same variables of the modules, the same events
    up to the addresses of its variables, and it does not change the variables of the earlier instances. -/
theorem render_independent (C : Cfg) (o : Opts) (c : Comp) (w : World) :
    let fresh := render C o c { w with cells := [] }
    (render C o c w).1 = fresh.1 ∧ (render C o c w).2.mods = fresh.2.mods ∧
      (render C o c w).2.trace = fresh.2.trace.map (Ev.shift w.cells.length) ∧
      (render C o c w).2.cells = w.cells ++ fresh.2.cells := by
  have h0 : St.init o w = (St.init o { w with cells := [] }).shift w.cells := by
    simp [St.init, St.shift]
  have hc : content C o c w = ((content C o c { w with cells := [] }).1,
      (content C o c { w with cells := [] }).2.shift w.cells) := by
    unfold content
    have h : rComp C [] none false o.props (bshift w.cells.length []) c _ = _ :=
      rComp_rel (J := w.cells) C c [] none false o.props [] (St.init o { w with cells := [] })
    rw [show bshift w.cells.length [] = [] from rfl, ← h0] at h
    rw [h]
    rcases rComp C [] none false o.props [] c (St.init o { w with cells := [] }) with ⟨_ | ⟨a, b⟩, s⟩ <;> rfl
  have hk : completion C o c w = ((completion C o c { w with cells := [] }).1,
      (completion C o c { w with cells := [] }).2.shift w.cells) := by
    unfold completion
    rw [hc]
    rcases content C o c { w with cells := [] } with ⟨_ | out, s⟩
    · rfl
    · rfl
  have hr : render C o c w = ((render C o c { w with cells := [] }).1,
      (render C o c { w with cells := [] }).2.shift w.cells) := by
    unfold render
    rw [hk]
    rcases completion C o c { w with cells := [] } with ⟨e | r, s⟩
    · simp only
      have := runCbs_rel (J := w.cells) s.cbs none (if C.abortFirst then s.outside.abort else s.outside)
      have e1 : (if C.abortFirst then s.outside.abort else s.outside).shift w.cells =
          (if C.abortFirst then (s.shift w.cells).outside.abort else (s.shift w.cells).outside) := by
        split
        · rw [abort_shift, outside_shift]
        · rfl
      rw [e1] at this
      rw [show (s.shift w.cells).cbs = s.cbs.map (Cb.shift w.cells.length) from rfl, this, abort_shift]
    · simp only
      have := runCbs_rel (J := w.cells) s.cbs none s.outside
      rw [outside_shift] at this
      rw [show (s.shift w.cells).cbs = s.cbs.map (Cb.shift w.cells.length) from rfl, this, abort_shift]
  intro fresh
  rw [hr]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Consequence for two renders one after the other (api.render.independent): a render after another one,
    of the same component or not, has the result of a render in which only the variables of the modules are
    those that the first one left. -/
theorem second_render (C C' : Cfg) (o o' : Opts) (c c' : Comp) (w : World) :
    (render C' o' c' (render C o c w).2.world).1 =
      (render C' o' c' { mods := (render C o c w).2.mods, context := w.context }).1 := by
  have h := (render_independent C' o' c' (render C o c w).2.world).1
  rw [h]
  have : ({ (render C o c w).2.world with cells := [] } : World) =
      { mods := (render C o c w).2.mods, context := w.context } := by
    have := context_option_unchanged C o c w
    simp only [St.world] at this ⊢
    rw [this]
  rw [this]

end SvelteSSR.Pkg18SsrHydration02
