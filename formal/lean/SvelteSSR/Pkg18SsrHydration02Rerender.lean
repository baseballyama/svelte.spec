/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-02: when the template of an instance is rendered again
  (ssr.bind.rerender, ssr.single-pass). `settle_spec` describes the renderings of one template, and
  `rComp_rerender` states the requirement for every instance.
-/
import SvelteSSR.Pkg18SsrHydration02Single

namespace SvelteSSR.Pkg18SsrHydration02

set_option linter.unusedSimpArgs false

theorem bind_ok_inv {α β : Type} {m : M α} {f : α → M β} {s s' : St} {b : β}
    (h : M.bind m f s = (.ok b, s')) : ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_apply] at h
  rcases hm : m s with ⟨_ | a, s1⟩
  · simp [hm] at h
  · rw [hm] at h; exact ⟨a, s1, rfl, h⟩

theorem bind_pure {α : Type} (m : M α) : M.bind m M.pure = m := by
  funext s
  rw [bind_apply]
  rcases m s with ⟨_ | _, _⟩
  · rfl
  · simp only [pure_apply]

theorem snoc_induction {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l e, P l → P (l ++ [e]))
    (l : List α) : P l := by
  have : ∀ r : List α, P r.reverse := fun r => by
    induction r with
    | nil => exact h0
    | cons e r ih => rw [List.reverse_cons]; exact h1 _ _ ih
  simpa using this l.reverse

/-! ## Variables after an assigned binding -/

/-- After a binding was assigned, its variable has the assigned value until an expression writes to it. -/
theorem wb_stable {c : List Val} {p : IPath} {a : Nat} {v : Val} : ∀ (l : List Ev) (pre : List Ev),
    WbOK c (pre ++ .wb p a v :: l) → (∀ w, .write a w ∉ l) →
    (replay c (pre ++ .wb p a v :: l))[a]? = some v := by
  refine snoc_induction (P := fun l => ∀ pre : List Ev, WbOK c (pre ++ .wb p a v :: l) →
    (∀ w, .write a w ∉ l) → (replay c (pre ++ .wb p a v :: l))[a]? = some v) ?_ ?_
  · intro pre h _
    obtain ⟨h1, h2⟩ := h pre p a v [] rfl
    simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil, Ev.cells]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h1).1
  · intro l e ih pre h hw
    have h' : WbOK c (pre ++ .wb p a v :: l) := by
      intro x q b u y hx
      exact h x q b u (y ++ [e]) (by
        rw [show pre ++ Ev.wb p a v :: (l ++ [e]) = (pre ++ Ev.wb p a v :: l) ++ [e] by simp, hx]; simp)
    have h1 := ih pre h' fun w hw' => hw w (List.mem_append_left _ hw')
    have e1 : replay c (pre ++ .wb p a v :: (l ++ [e])) = Ev.cells (replay c (pre ++ .wb p a v :: l)) e := by
      simp [replay, List.foldl_append]
    rw [e1]
    have hlt := (List.getElem?_eq_some_iff.mp h1).1
    cases e with
    | write b u =>
      have : b ≠ a := by rintro rfl; exact hw u (by simp)
      simp only [Ev.cells]; rw [List.getElem?_set_ne this]; exact h1
    | wb q b u =>
      have hv := (h pre p a v (l ++ [.wb q b u]) rfl).2
      have h2 := (h (pre ++ .wb p a v :: l) q b u [] (by simp)).1
      have : b ≠ a := by rintro rfl; rw [h1] at h2; exact hv (by simpa using h2)
      simp only [Ev.cells]; rw [List.getElem?_set_ne this]; exact h1
    | alloc b u => simp only [Ev.cells]; rw [List.getElem?_append_left hlt]; exact h1
    | _ => exact h1

/-! ## No other rendering during a rendering -/

/-- No rendering of the template of the instance starts. -/
def PNoRender : TProp := fun p _ Δ _ _ => .render p ∉ Δ

theorem noRender_closedT : TClosedT PNoRender where
  refl _ _ := by simp [PNoRender]
  comp _ _ _ _ _ _ _ _ h1 h2 := by simp only [PNoRender, List.mem_append, not_or]; exact ⟨h1, h2⟩
  plain _ _ e h := by simp only [PNoRender, List.mem_singleton]; rintro rfl; simp [Ev.plain] at h
  raise _ _ _ := by simp [PNoRender]
  fuel _ _ := by simp [PNoRender]
  mods _ _ _ := by simp [PNoRender]
  write _ _ _ _ := by simp [PNoRender]
  alloc _ _ _ := by simp [PNoRender]
  ref _ _ _ _ := by simp [PNoRender]
  get _ _ _ _ _ _ := by simp [PNoRender]
  has _ _ _ _ _ _ := by simp [PNoRender]
  keys _ _ _ _ _ := by simp [PNoRender]
  set _ _ _ _ _ _ _ := by simp [PNoRender]
  reg _ _ _ _ := by simp [PNoRender]
  hydr _ _ _ := by simp [PNoRender]
  wb _ _ _ _ _ _ := by simp [PNoRender]
  part _ _ _ _ _ := by simp [PNoRender]
  caught _ _ _ _ _ _ h := by simp only [PNoRender, List.mem_append, not_or]; exact ⟨h, by simp⟩

theorem noRender_rComp (C : Cfg) (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool) (props : List (String × Val))
    (binds : List (String × Nat)) : TQ PNoRender path (rComp C path src inHead props binds c) := fun s => by
  cases c with
  | mk params script body css =>
    rw [rComp_eq]
    obtain ⟨Δ, h1, h2⟩ := closed_instBody settled_closed.closed C path inHead props binds params script body
      (fun env => closed_rFrag settled_closed.closed C body env _ _) s.nInst
      ((s.enter css).emit (.inst (s.nInst :: path) css src))
    refine ⟨.inst (s.nInst :: path) css src :: Δ, ?_, ?_⟩
    · show (instBody C path inHead props binds params script body s.nInst _).2.trace = _
      rw [h1]; simp [St.emit, St.enter]
    · simp only [PNoRender, List.mem_cons, not_or]
      refine ⟨by simp, fun h => ?_⟩
      have := (h2.2 _ h path rfl).length_le
      simp at this
      omega

/-! ## The renderings of a template -/

/-- What `settle` renders: the nodes of the template, as the template rendering number `t`. -/
abbrev tmplOf (C : Cfg) (env : Env) (body : Frag) (t : Nat) : M Out :=
  rFrag C { env with tid := t } [] 0 body

theorem tmplOf_closed {Q : MProp} (h : Closed Q) (C : Cfg) (env : Env) (body : Frag) (t : Nat) :
    Q env.path (tmplOf C env body t) :=
  closed_rFrag h C body { env with tid := t } _ _

theorem tmplOf_noRender (C : Cfg) (env : Env) (body : Frag) (t : Nat) :
    TQ PNoRender env.path (tmplOf C env body t) :=
  closedT_rFrag C noRender_closedT.closedT (noRender_rComp C) body { env with tid := t } _ _

/-- No binding of the instance `p` is assigned. -/
def NoWb (p : IPath) (Δ : List Ev) : Prop := ∀ a v, .wb p a v ∉ Δ

theorem settledBy_true {p : IPath} : ∀ {Δ : List Ev}, .render p ∉ Δ → ∀ b, settledBy p b Δ = true →
    b = true ∧ NoWb p Δ
  | [], _, b, h => ⟨h, by simp [NoWb]⟩
  | e :: es, hr, b, h => by
    simp only [List.mem_cons, not_or] at hr
    have go : ∀ b', settledBy p b' es = true → b' = true ∧ NoWb p es := settledBy_true hr.2
    cases e
    case wb q a v =>
      simp only [settledBy] at h
      obtain ⟨h1, h2⟩ := go _ h
      split at h1
      · simp at h1
      · rename_i hq
        exact ⟨h1, fun a' v' hm => by
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm; exact hq rfl
          · exact h2 a' v' hm⟩
    case render q =>
      simp only [settledBy] at h
      obtain ⟨h1, h2⟩ := go _ h
      split at h1
      · rename_i hq; subst hq; exact absurd rfl hr.1
      · exact ⟨h1, fun a' v' hm => by
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
          · exact h2 a' v' hm⟩
    all_goals
      obtain ⟨h1, h2⟩ := go _ h
      exact ⟨h1, fun a' v' hm => by
        rcases List.mem_cons.mp hm with hm | hm
        · cases hm
        · exact h2 a' v' hm⟩

theorem settledBy_false {p : IPath} : ∀ (Δ : List Ev) (b : Bool), settledBy p true Δ = false →
    settledBy p b Δ = false
  | [], _, h => by simp [settledBy] at h
  | e :: es, b, h => by
    cases b
    · cases e <;> simp only [settledBy] at h ⊢ <;> try exact settledBy_false es _ h
      · split at h <;> simp_all [settledBy_false es]
      · split at h <;> simp_all [settledBy_false es]
    · exact h

/-- A new rendering of the template of `p` starts only when a binding of `p` was assigned since the
    last one started: every `render` event but the first follows such an assignment
    (sec-server-bind-rerender, ssr.single-pass). -/
def RenderOK (p : IPath) (Δ : List Ev) : Prop :=
  ∀ pre post, Δ = pre ++ .render p :: post → pre = [] ∨ settledBy p true pre = false

/-- **The renderings of a template** (ssr.bind.rerender). -/
theorem settle_spec {p : IPath} {T : Frag} {body : Nat → M Out} (h1 : ∀ t, TQ PSettled p (body t))
    (h2 : ∀ t, TQ PNoRender p (body t)) (h3 : ∀ t, TQ PCells p (body t)) : ∀ (n : Nat) (s : St),
    ∃ Δ, (settle p T body n s).2.trace = s.trace ++ Δ ∧
      RenderOK p Δ ∧ ∀ o s', settle p T body n s = (.ok o, s') →
        ∃ s0 Δ0 Δ1 t, Δ = Δ0 ++ .render p :: Δ1 ∧ s0.trace = s.trace ++ Δ0 ++ [.render p] ∧
          s0.cells = replay s.cells Δ0 ∧ body t s0 = (.ok o, s') ∧ NoWb p Δ1 ∧ s0.tmpls[t]? = some T
  | 0, s => ⟨[], by simp [settle, outOfFuel], by intro pre post h; simp at h,
      by intro o s' h; simp [settle, outOfFuel] at h⟩
  | n + 1, s => by
    let s1 : St := { s with settled := true, tmpls := s.tmpls ++ [T] }.emit (.render p)
    obtain ⟨Δb, b1, b2⟩ := h1 s.tmpls.length s1
    obtain ⟨Δb', b1', b3⟩ := h2 s.tmpls.length s1
    obtain ⟨Δb'', b1'', b4⟩ := h3 s.tmpls.length s1
    obtain rfl : Δb' = Δb := List.append_cancel_left (b1'.symm.trans b1)
    obtain rfl : Δb'' = Δb' := List.append_cancel_left (b1''.symm.trans b1')
    have b1 : _ = (s.trace ++ [.render p]) ++ Δb'' := b1
    have hr1 : RenderOK p (.render p :: Δb'') := by
      intro pre post h
      cases pre with
      | nil => exact .inl rfl
      | cons e pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd (h.2 ▸ List.mem_append_right _ (List.mem_cons_self ..)) b3
    simp only [settle, bind_eq, pure_eq]
    rw [bind_ok (show startRender p T s = (.ok s.tmpls.length, s1) from rfl)]
    rcases hb : body s.tmpls.length s1 with ⟨e | o, s2⟩
    · rw [bind_error hb]
      rw [hb] at b1
      have b1 : s2.trace = _ := b1
      exact ⟨.render p :: Δb'', by simp [b1], hr1, by simp⟩
    · rw [bind_ok hb, bind_ok (show readSettled s2 = (.ok s2.settled, s2) from rfl)]
      rw [hb] at b1 b2 b4
      have hset : s2.settled = settledBy p true Δb'' := b2.1
      cases hd : s2.settled
      · simp only [Bool.false_eq_true, ite_false]
        rw [hd] at hset
        obtain ⟨Δ, c1, c2, c3⟩ := settle_spec h1 h2 h3 n s2
        have b1 : s2.trace = _ := b1
        refine ⟨.render p :: Δb'' ++ Δ, by rw [c1, b1]; simp, ?_, ?_⟩
        · intro pre post h
          rcases List.append_eq_append_iff.mp h with ⟨l, e1, e2⟩ | ⟨l, e1, e2⟩
          · refine .inr ?_
            rw [e1, settledBy_append]
            have : settledBy p true (.render p :: Δb'') = false := by simp only [settledBy, ite_true]; exact hset.symm
            rw [this]
            rcases c2 l post e2 with rfl | hl
            · rfl
            · exact settledBy_false l _ hl
          · cases l with
            | nil =>
              simp only [List.append_nil] at e1
              subst e1
              refine .inr ?_
              simp only [settledBy, ite_true]; exact hset.symm
            | cons x l =>
              simp only [List.cons_append, List.cons.injEq] at e2
              obtain ⟨rfl, -⟩ := e2
              exact hr1 pre l e1
        · intro o' s' h
          obtain ⟨s0, Δ0, Δ1, t, d1, d2, d3, d4, d5, d6⟩ := c3 o' s' h
          refine ⟨s0, .render p :: Δb'' ++ Δ0, Δ1, t, by rw [d1]; simp, by rw [d2, b1]; simp, ?_, d4, d5, d6⟩
          rw [d3, show s2.cells = _ from b4.1]
          simp [replay, List.foldl_append, Ev.cells, s1, St.emit]
      · simp only [ite_true]
        rw [hd] at hset
        have b1 : s2.trace = _ := b1
        refine ⟨.render p :: Δb'', by rw [pure_apply]; simp [b1], hr1, ?_⟩
        intro o' s' h
        rw [pure_apply] at h
        cases h
        exact ⟨s1, [], Δb'', _, rfl, by simp [s1, St.emit], rfl, hb, (settledBy_true b3 _ hset.symm).2, by simp [s1, St.emit]⟩

/-! ## Instances -/

theorem ev_run {α : Type} {p : IPath} {m : M α} (h : TQ PCells p m) {s s' : St} {a : α}
    (hm : m s = (.ok a, s')) : ∃ Δ, s'.trace = s.trace ++ Δ ∧ s'.cells = replay s.cells Δ := by
  obtain ⟨Δ, h1, h2⟩ := h s
  rw [hm] at h1 h2
  exact ⟨Δ, h1, h2.1⟩

/-- What `rParams` and `rScript` return is an environment of the same instance, and the trace
    determines the variables. -/
theorem rParams_env (props : List (String × Val)) (binds : List (String × Nat)) :
    ∀ (ds : List Param) (env env' : Env) (s s' : St), rParams props binds env ds s = (.ok env', s') →
      env'.path = env.path ∧ env'.inHead = env.inHead
  | [], env, env', s, s', h => by
    simp only [rParams, pure_eq, pure_apply] at h
    cases h; exact ⟨rfl, rfl⟩
  | d :: ds, env, env', s, s', h => by
    unfold rParams at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
    generalize d.fallback = fb at h
    cases v <;> cases fb
    all_goals
      simp only [pure_bind] at h
      first
        | exact rParams_env props binds ds (env.add _) env' _ _ h
        | (obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
           exact rParams_env props binds ds (env.add _) env' _ _ h)
        | (obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
           obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
           exact rParams_env props binds ds (env.add _) env' _ _ h)

theorem rScript_env (C : Cfg) : ∀ (ss : List Stmt) (env env' : Env) (s s' : St),
    rScript C env ss s = (.ok env', s') → env'.path = env.path ∧ env'.inHead = env.inHead
  | [], env, env', s, s', h => by
    simp only [rScript, pure_eq, pure_apply] at h
    cases h; exact ⟨rfl, rfl⟩
  | .letv e :: ss, env, env', s, s', h => by
    unfold rScript at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
    obtain ⟨a, s1, _, h⟩ := bind_ok_inv h
    exact rScript_env C ss (env.add _) env' _ _ h
  | .expr e :: ss, env, env', s, s', h => by
    unfold rScript at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
    exact rScript_env C ss env env' _ _ h
  | .setCtx c e :: ss, env, env', s, s', h => by
    unfold rScript at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
    obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
    exact rScript_env C ss env env' _ _ h
  | .onDestroy e :: ss, env, env', s, s', h => by
    unfold rScript at h
    simp only [bind_eq, pure_eq] at h
    obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
    exact rScript_env C ss env env' _ _ h
  | .hydr c e :: ss, env, env', s, s', h => by
    unfold rScript at h
    cases hc : C.hydrErr with
    | some c => rw [hc] at h; simp [raise] at h
    | none =>
      rw [hc] at h
      simp only [bind_eq, pure_eq] at h
      obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
      obtain ⟨v, s1, _, h⟩ := bind_ok_inv h
      exact rScript_env C ss env env' _ _ h

/-- **The output of an instance is that of a rendering in which the assigned bindings already have
    their values** (ssr.bind.rerender). Let an instance `p` with the template `body` be rendered in any
    state `s`, and return the output `o`; `Δ` are the events. Then `o` is the output of one complete
    rendering of the template, from the state `s0` on, such that
    * no binding of the instance is assigned in this rendering (`Δ1`),
    * the variables in scope are those that the declared props and the instance script created (`env`), and
    * for every binding that a child assigned at any time (`wb p a v`), the variable `a` has the value `v`
      before the first node of this rendering is rendered, and at every later moment, until an expression
      writes to the variable. -/
theorem rComp_rerender (C : Cfg) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)) (params : List Param) (script : List Stmt) (body : Frag)
    (css : Option (Nat × String)) (s s' : St) (o : Out) (fs : List (String × Val))
    (h : rComp C path src inHead props binds (.mk params script body css) s = (.ok (o, fs), s')) :
    ∃ env s0 s1 Δ0 Δ1 t, env.path = s.nInst :: path ∧
      (∃ env0 sa sb, rParams props binds { path := s.nInst :: path, inHead := inHead } params
          ((s.enter css).emit (.inst (s.nInst :: path) css src)) = (.ok env0, sa) ∧
        rScript C env0 script sa = (.ok env, sb)) ∧ s0.tmpls[t]? = some body ∧
      s'.trace = s.trace ++ Δ0 ++ .render (s.nInst :: path) :: Δ1 ∧
      s0.trace = s.trace ++ Δ0 ++ [.render (s.nInst :: path)] ∧
      tmplOf C env body t s0 = (.ok o, s1) ∧ s1.trace = s'.trace ∧ NoWb (s.nInst :: path) Δ1 ∧
      s0.cells = replay s.cells Δ0 ∧ s'.cells = replay s0.cells Δ1 ∧
      ∀ l1 a v l2, Δ0 = l1 ++ .wb (s.nInst :: path) a v :: l2 → (∀ w, .write a w ∉ l2) →
        s0.cells[a]? = some v ∧
        ∀ k1 k2, Δ1 = k1 ++ k2 → (∀ w, .write a w ∉ k1) → (replay s0.cells k1)[a]? = some v := by
  rw [rComp_eq] at h
  unfold withInst at h
  rcases hi : instBody C path inHead props binds params script body s.nInst
      ((s.enter css).emit (.inst (s.nInst :: path) css src)) with ⟨r, s2⟩
  rw [hi] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  -- the whole instance
  have hq := cells_closed.closed
  obtain ⟨Δ, t1, t2, t3⟩ := closed_instBody hq C path inHead props binds params script body
      (fun env => closed_rFrag hq C body env _ _) s.nInst
      ((s.enter css).emit (.inst (s.nInst :: path) css src))
  rw [hi] at t1 t2
  -- its parts
  unfold instBody at hi
  simp only [bind_eq, pure_eq] at hi
  obtain ⟨env1, s3, h1, hi⟩ := bind_ok_inv hi
  obtain ⟨env, s4, h2, hi⟩ := bind_ok_inv hi
  obtain ⟨o', s5, h3, hi⟩ := bind_ok_inv hi
  obtain ⟨fs', s6, h4, hi⟩ := bind_ok_inv hi
  rw [pure_apply] at hi
  have h4 : ((Except.ok _ : Except Err _), s5) = _ := h4
  cases h4
  simp only [Prod.mk.injEq, Except.ok.injEq] at hi
  obtain ⟨⟨rfl, -⟩, rfl⟩ := hi
  have e1 := (rParams_env props binds params _ _ _ _ h1).1
  have e2 := (rScript_env C script _ _ _ _ h2).1
  have he : env.path = s.nInst :: path := e2.trans e1
  have q1 : TQ PCells (s.nInst :: path) (rParams props binds { path := s.nInst :: path, inHead := inHead } params) := by
    have := rParams_bind hq.toClosedS props binds M.pure (s.nInst :: path) (fun env _ => hq.pure _ _) params
      { path := s.nInst :: path, inHead := inHead } rfl
    rwa [bind_pure] at this
  have q2 : TQ PCells (s.nInst :: path) (rScript C env1 script) := by
    have := rScript_bind hq.toClosedS C M.pure (s.nInst :: path) (fun env _ => hq.pure _ _) script env1 e1
    rwa [bind_pure] at this
  obtain ⟨Δa, a1, a2⟩ := ev_run q1 h1
  obtain ⟨Δb, b1, b2⟩ := ev_run q2 h2
  obtain ⟨Δc, c1, _, c3⟩ := settle_spec (p := s.nInst :: path) (T := body) (body := tmplOf C env body)
    (he ▸ tmplOf_closed settled_closed.closed C env body) (he ▸ tmplOf_noRender C env body)
    (he ▸ tmplOf_closed hq C env body) C.fuel s4
  rw [h3] at c1
  obtain ⟨s0, Δ0, Δ1, t, d1, d2, d3, d4, d5, d6⟩ := c3 _ _ h3
  have hs : ((s.enter css).emit (.inst (s.nInst :: path) css src)).trace =
    s.trace ++ [.inst (s.nInst :: path) css src] := rfl
  rw [hs] at a1 t1
  have hΔ : Δ = Δa ++ Δb ++ Δ0 ++ .render (s.nInst :: path) :: Δ1 := by
    apply List.append_cancel_left (as := s.trace ++ [.inst (s.nInst :: path) css src])
    rw [← t1]
    show s5.trace = _
    rw [show s5.trace = _ from c1, b1, a1, d1]
    simp
  have hc0 : s0.cells = replay s.cells (.inst (s.nInst :: path) css src :: Δa ++ Δb ++ Δ0) := by
    rw [d3, b2, a2]
    simp [replay, List.foldl_append, Ev.cells, St.emit, St.enter]
  have hc1 : s5.cells = replay s0.cells Δ1 := by
    rw [show s5.cells = _ from t2, hΔ, hc0]
    simp [replay, List.foldl_append, Ev.cells, St.emit, St.enter]
  have hw : WbOK s.cells ((.inst (s.nInst :: path) css src :: Δa ++ Δb ++ Δ0) ++ .render (s.nInst :: path) :: Δ1) := by
    have : WbOK s.cells ([.inst (s.nInst :: path) css src] ++ Δ) := .append (.one nofun) t3
    rw [hΔ] at this
    simpa using this
  refine ⟨env, s0, s5, .inst (s.nInst :: path) css src :: Δa ++ Δb ++ Δ0, Δ1, t, he, ⟨env1, s3, s4, h1, h2⟩, d6, ?_, ?_, d4, rfl, d5, hc0, hc1, ?_⟩
  · show s5.trace = _
    rw [show s5.trace = _ from t1, hΔ]; simp
  · rw [d2, b1, a1]; simp
  · intro l1 a v l2 hl hn
    have key : ∀ k1 k2, Δ1 = k1 ++ k2 → (∀ w, .write a w ∉ k1) → (replay s0.cells k1)[a]? = some v := by
      intro k1 k2 hk hn'
      have hw' : WbOK s.cells (l1 ++ .wb (s.nInst :: path) a v :: (l2 ++ .render (s.nInst :: path) :: k1)) := by
        intro x q b u y hx
        refine hw x q b u (y ++ k2) ?_
        rw [hl, hk, show l1 ++ Ev.wb (s.nInst :: path) a v :: l2 ++ .render (s.nInst :: path) :: (k1 ++ k2) =
          (l1 ++ .wb (s.nInst :: path) a v :: (l2 ++ .render (s.nInst :: path) :: k1)) ++ k2 by simp, hx]
        simp
      have := wb_stable _ l1 hw' (by
        intro w hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hn w hm
        · rcases List.mem_cons.mp hm with hm | hm
          · cases hm
          · exact hn' w hm)
      rw [hc0, hl]
      simpa [replay, List.foldl_append, Ev.cells] using this
    exact ⟨by simpa [replay] using key [] Δ1 rfl (by simp), key⟩

/-- **A template is rendered again only after a binding was assigned** (ssr.single-pass, the last
    sentence; sec-server-bind-rerender), whether or not the rendering throws. -/
theorem settle_renders (C : Cfg) (env : Env) (body : Frag) (n : Nat) (s : St) :
    ∃ Δ, (settle env.path body (tmplOf C env body) n s).2.trace = s.trace ++ Δ ∧ RenderOK env.path Δ :=
  let ⟨Δ, h1, h2, _⟩ := settle_spec (tmplOf_closed settled_closed.closed C env body)
    (tmplOf_noRender C env body) (tmplOf_closed cells_closed.closed C env body) n s
  ⟨Δ, h1, h2⟩

/-- **The renderings of the template of an instance** (ssr.single-pass, the last sentence;
    sec-server-bind-rerender). For every instance `p` that is created in any state, whether or not its
    rendering throws: among all the events until it ends, each `render p` but the first comes after the
    assignment of a binding of `p` since the one before. -/
theorem instance_renders (C : Cfg) (c : Comp) (path : IPath) (src : Option (Nat × Pos)) (inHead : Bool)
    (props : List (String × Val)) (binds : List (String × Nat)) (s : St) :
    ∃ Δ, (rComp C path src inHead props binds c s).2.trace = s.trace ++ Δ ∧
      ∀ pre post, Δ = pre ++ .render (s.nInst :: path) :: post →
        .render (s.nInst :: path) ∉ pre ∨ settledBy (s.nInst :: path) true pre = false := by
  cases c with
  | mk params script body css =>
    rw [rComp_eq]
    -- the events of a prefix without a rendering, then those of `settle`
    have key : ∀ (env : Env), env.path = s.nInst :: path → ∀ s1 : St, ∃ Δ,
        (M.bind (settle (s.nInst :: path) body (tmplOf C env body) C.fuel) (fun o =>
          M.bind (readFinals params env.vars) fun fs => M.pure (o, fs)) s1).2.trace = s1.trace ++ Δ ∧
        RenderOK (s.nInst :: path) Δ := by
      intro env he s1
      obtain ⟨Δ, h1, h2, -⟩ := settle_spec (p := s.nInst :: path) (T := body) (body := tmplOf C env body)
        (he ▸ tmplOf_closed settled_closed.closed C env body) (he ▸ tmplOf_noRender C env body)
        (he ▸ tmplOf_closed cells_closed.closed C env body) C.fuel s1
      refine ⟨Δ, ?_, h2⟩
      rw [bind_apply]
      rcases hs : settle (s.nInst :: path) body (tmplOf C env body) C.fuel s1 with ⟨_ | o, s2⟩
      · rw [hs] at h1; exact h1
      · rw [hs] at h1
        simp only [bind_apply, readFinals, pure_apply]; exact h1
    -- a run whose events are a prefix without a rendering followed by those of a template
    let R : {α : Type} → M α → Prop := fun m => ∀ s1 : St, ∃ Δ1 Δ2, (m s1).2.trace = s1.trace ++ (Δ1 ++ Δ2) ∧
      .render (s.nInst :: path) ∉ Δ1 ∧ RenderOK (s.nInst :: path) Δ2
    have seq : ∀ {α β : Type} (m : M α) (f : α → M β), TQ PNoRender (s.nInst :: path) m →
        (∀ a s0 s1, m s0 = (.ok a, s1) → ∃ Δ1 Δ2, (f a s1).2.trace = s1.trace ++ (Δ1 ++ Δ2) ∧
          .render (s.nInst :: path) ∉ Δ1 ∧ RenderOK (s.nInst :: path) Δ2) → R (M.bind m f) := by
      intro α β m f hm hf s1
      obtain ⟨Δ, h1, h2⟩ := hm s1
      rcases hs : m s1 with ⟨_ | a, s2⟩
      · rw [bind_error hs]
        rw [hs] at h1
        exact ⟨Δ, [], by simpa using h1, h2, by intro pre post h; simp at h⟩
      · rw [bind_ok hs]
        rw [hs] at h1
        have h1 : s2.trace = _ := h1
        obtain ⟨Δ1, Δ2, a1, a2, a3⟩ := hf a s1 s2 hs
        refine ⟨Δ ++ Δ1, Δ2, by rw [a1, h1]; simp, ?_, a3⟩
        simp only [List.mem_append, not_or]; exact ⟨h2, a2⟩
    have hq := noRender_closedT.closedT.toClosedS
    have hb : R (instBody C path inHead props binds params script body s.nInst) := by
      unfold instBody
      simp only [bind_eq, pure_eq]
      have q1 : TQ PNoRender (s.nInst :: path)
          (rParams props binds { path := s.nInst :: path, inHead := inHead } params) := by
        have := rParams_bind hq props binds M.pure (s.nInst :: path) (fun env _ => hq.pure _ _) params
          { path := s.nInst :: path, inHead := inHead } rfl
        rwa [bind_pure] at this
      refine seq _ _ q1 fun env1 sa sb h1 => ?_
      have e1 := (rParams_env props binds params _ _ _ _ h1).1
      have q2 : TQ PNoRender (s.nInst :: path) (rScript C env1 script) := by
        have := rScript_bind hq C M.pure (s.nInst :: path) (fun env _ => hq.pure _ _) script env1 e1
        rwa [bind_pure] at this
      refine seq _ _ q2 (fun env sc sd h2 => ?_) sb
      have e2 := (rScript_env C script _ _ _ _ h2).1
      obtain ⟨Δ, k1, k2⟩ := key env (e2.trans e1) sd
      exact ⟨[], Δ, by simpa using k1, by simp, k2⟩
    obtain ⟨Δ1, Δ2, a1, a2, a3⟩ := hb ((s.enter css).emit (.inst (s.nInst :: path) css src))
    refine ⟨.inst (s.nInst :: path) css src :: Δ1 ++ Δ2, ?_, ?_⟩
    · show (instBody C path inHead props binds params script body s.nInst _).2.trace = _
      rw [a1]; simp [St.emit, St.enter]
    · intro pre post h
      have hn : Ev.render (s.nInst :: path) ∉ .inst (s.nInst :: path) css src :: Δ1 := by simp [a2]
      rcases List.append_eq_append_iff.mp h with ⟨l, e1, e2⟩ | ⟨l, e1, e2⟩
      · rcases a3 l post e2 with rfl | hl
        · exact .inl (by rw [e1]; simpa using hn)
        · refine .inr ?_
          rw [e1, settledBy_append]
          exact settledBy_false l _ hl
      · refine .inl fun hm => hn ?_
        rw [e1]; exact List.mem_append_left _ hm

end SvelteSSR.Pkg18SsrHydration02
