/-
  Annex D.7 (SvelteSSR), package 06-props-10: the props declaration during server rendering
  (props.server.fallback, sec-props-rune-server), for every props object, pattern and state.
-/
import SvelteSSR.Pkg06Props10Run

namespace SvelteSSR.Pkg06Props10

theorem emit_bind {α : Type} (e : Ev) (f : Unit → M α) (s : St) :
    M.bind (emit e) f s = f () { s with trace := s.trace ++ [e] } := bind_ok rfl

/-- The state after a new variable with the value `w`. -/
def St.push (s : St) (w : Val) : St := { s with cells := s.cells ++ [w], trace := s.trace ++ [.alloc w] }

theorem alloc_bind {α : Type} (v : Val) (f : Nat → M α) (s : St) : M.bind (alloc v) f s = f s.cells.length (s.push v) := bind_ok rfl

theorem newObj_bind {α : Type} (o : Obj) (f : Val → M α) (s : St) :
    M.bind (newObj o) f s = f (.ref s.heap.length) { s with heap := s.heap ++ [o] } := bind_ok rfl

theorem pure_bind' {α β : Type} (a : α) (f : α → M β) (s : St) : M.bind (M.pure a) f s = f a s := bind_ok (pure_apply _ _)

/-! ## An instance, phase by phase -/

/-- The phases of the instance `n :: path` with the props object `P`, which starts in the state `s` and
    completes in the state `s'` with the output `o` and the final values `fs`: its identifier, its props
    declaration, its script, its template, and the final values of its bindable props. -/
structure Phases (C : Cfg) (path : IPath) (P : PObj) (usesId : Bool) (decl : Decl) (script : List Stmt) (body : Frag)
    (s : St) (o : OT) (fs : List (String × Val)) (s' : St) where
  env0 : Env
  u : Option Str
  s1 : St
  env1 : Env
  locals : List Nat
  s2 : St
  env2 : Env
  s3 : St
  kids : List OT
  s4 : St
  id : rId C { path := s.nInst :: path, dev := C.dev } usesId { s with nInst := s.nInst + 1, settled := true } = (.ok (env0, u), s1)
  props : rDecl C P env0 decl s1 = (.ok (env1, locals), s2)
  script : rScript env1 script s2 = (.ok env2, s3)
  body : settle (s.nInst :: path) (rFrag C env2 body) C.fuel s3 = (.ok kids, s4)
  out : o = .inst u kids
  finals : (Pkg06Props10.readFinals decl locals s4).1 = .ok fs
  state : s' = { s4 with settled := s.settled }

/-- Every instance that completes goes through the phases, in this order (sec-component-instantiation-server). -/
theorem rComp_ok {C : Cfg} {path : IPath} {P : PObj} {usesId : Bool} {decl : Decl} {script : List Stmt} {body : Frag} {s s' : St}
    {o : OT} {fs : List (String × Val)} (h : rComp C path P (.mk usesId decl script body) s = (.ok (o, fs), s')) :
    Nonempty (Phases C path P usesId decl script body s o fs s') := by
  unfold rComp withInst at h
  simp only [bind_eq, pure_eq] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨⟨env0, u⟩, s1, h1, hr⟩ := bind_ok_inv (Prod.ext hf rfl)
  obtain ⟨⟨env1, locals⟩, s2, h2, hr⟩ := bind_ok_inv hr
  obtain ⟨env2, s3, h3, hr⟩ := bind_ok_inv hr
  obtain ⟨kids, s4, h4, hr⟩ := bind_ok_inv hr
  obtain ⟨fs', s5, h5, hr⟩ := bind_ok_inv hr
  rw [pure_apply] at hr
  simp only [Prod.mk.injEq, Except.ok.injEq] at hr
  obtain ⟨⟨rfl, rfl⟩, e6⟩ := hr
  have e5 : s5 = s4 := (congrArg Prod.snd h5).symm
  exact ⟨⟨env0, u, s1, env1, locals, s2, env2, s3, kids, s4, h1, h2, h3, h4, rfl, congrArg Prod.fst h5, by rw [← e5, e6]⟩⟩

/-! ## The props of the pattern -/

/-- What happens for one prop `d`, the `i`-th of the pattern, from the state `s` on: the props object is read
    (value `v`), and the local binding gets the value `w`. If `v` is not `undefined`, it is `w` and nothing is
    evaluated; otherwise `w` is the value of the fallback expression evaluated at this point, in the scope
    `env` of the bindings before it, or `undefined` without a fallback (props.server.fallback). -/
inductive Bound (P : PObj) (env : Env) (i : Nat) (d : Param) (s : St) (w : Val) (s' : St) : Prop
  | given {v : Val} (get : pget P d.name { s with trace := s.trace ++ [.get env.path d.name] } = (.ok v, s'))
      (hv : v ≠ .undef) (hw : w = v)
  | fallback {e : Expr} {s1 : St} (get : pget P d.name { s with trace := s.trace ++ [.get env.path d.name] } = (.ok .undef, s1))
      (he : d.fallback = some e) (hw : ev env e { s1 with trace := s1.trace ++ [.fb env.path i] } = (.ok w, s'))
  | missing (get : pget P d.name { s with trace := s.trace ++ [.get env.path d.name] } = (.ok .undef, s'))
      (he : d.fallback = none) (hw : w = .undef)

theorem rParams_nil (P : PObj) (env : Env) (i : Nat) (s : St) : rParams P env i [] s = (.ok env, s) := by
  unfold rParams; exact pure_apply _ _

/-- A pattern whose first prop is bound to `w`. -/
theorem rParams_step {P : PObj} {env : Env} {i : Nat} {d : Param} {s s1 : St} {w : Val} (h : Bound P env i d s w s1) (ds : List Param) :
    rParams P env i (d :: ds) s = rParams P (env.add s1.cells.length) (i + 1) ds (s1.push w) := by
  conv => lhs; unfold rParams
  simp only [bind_eq]
  rw [emit_bind]
  rcases h with ⟨hg, hv, rfl⟩ | ⟨hg, he, hw⟩ | ⟨hg, he, rfl⟩
  · rw [bind_ok hg]
    unfold orFallback
    rw [ite_eq_right hv, pure_eq, pure_bind', alloc_bind]
  · rw [bind_ok hg]
    unfold orFallback
    rw [ite_eq_left rfl, he]
    simp only [bind_eq]
    rw [bind_ok (by rw [emit_bind]; exact hw), alloc_bind]
  · rw [bind_ok hg]
    unfold orFallback
    rw [ite_eq_left rfl, he]
    dsimp only
    rw [pure_eq, pure_bind', alloc_bind]

/-- The first step of a pattern. -/
theorem rParams_cons {P : PObj} {env env' : Env} {i : Nat} {d : Param} {ds : List Param} {s s' : St}
    (h : rParams P env i (d :: ds) s = (.ok env', s')) :
    ∃ w s1, Bound P env i d s w s1 ∧ rParams P (env.add s1.cells.length) (i + 1) ds (s1.push w) = (.ok env', s') := by
  unfold rParams at h
  simp only [bind_eq] at h
  obtain ⟨_, sa, ha, h⟩ := bind_ok_inv h
  have ea : sa = { s with trace := s.trace ++ [.get env.path d.name] } := (congrArg Prod.snd ha).symm
  subst ea
  obtain ⟨v, sb, hb, h⟩ := bind_ok_inv h
  obtain ⟨w, sc, hc, h⟩ := bind_ok_inv h
  obtain ⟨a, sd, hd, h⟩ := bind_ok_inv h
  simp only [alloc, Prod.mk.injEq, Except.ok.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  refine ⟨w, sc, ?_, h⟩
  unfold orFallback at hc
  by_cases hv : v = .undef
  · subst hv
    rw [ite_eq_left rfl] at hc
    cases he : d.fallback with
    | some e =>
      rw [he] at hc
      simp only [bind_eq] at hc
      obtain ⟨_, se, h1, hc⟩ := bind_ok_inv hc
      have ee : se = { sb with trace := sb.trace ++ [.fb env.path i] } := (congrArg Prod.snd h1).symm
      subst ee
      exact .fallback hb he hc
    | none =>
      rw [he] at hc
      dsimp only at hc
      rw [pure_eq, pure_apply] at hc
      cases hc
      exact .missing hb he rfl
  · rw [ite_eq_right hv] at hc
    rw [pure_eq, pure_apply] at hc
    cases hc
    exact .given hb hv rfl

/-- **props.server.fallback, the props of the pattern**: for every props object `P`, pattern and position `j`
    in it, the props before `j` are evaluated first (`h1`), and then, in the state that they leave, the prop
    `d` at `j` gets its value (`Bound`): the value of the props object, or, only if that is `undefined`, the
    value of the fallback expression, evaluated at this point in the scope that has the bindings of the
    props before `j` and no later one. The value is that of the variable that the local name denotes in the
    whole component, and the props after `j` are evaluated from there. -/
theorem decl_prop {P : PObj} : ∀ (ds1 : List Param) {d : Param} {ds2 : List Param} {env env' : Env} {i : Nat} {s s' : St},
    rParams P env i (ds1 ++ d :: ds2) s = (.ok env', s') →
    ∃ envj s1 w s2, rParams P env i ds1 s = (.ok envj, s1) ∧ Bound P envj (i + ds1.length) d s1 w s2 ∧
      envj.vars.length = env.vars.length + ds1.length ∧ env.vars <+: envj.vars ∧
      env'.vars[env.vars.length + ds1.length]? = some s2.cells.length ∧ (s2.push w).cells[s2.cells.length]? = some w ∧
      rParams P (envj.add s2.cells.length) (i + ds1.length + 1) ds2 (s2.push w) = (.ok env', s')
  | [], d, ds2, env, env', i, s, s', h => by
    obtain ⟨w, s1, h1, h2⟩ := rParams_cons h
    refine ⟨env, s, w, s1, rParams_nil _ _ _ _, h1, by simp, List.prefix_refl _, ?_, by simp [St.push], h2⟩
    have key : ∀ (ds : List Param) (env env' : Env) (i : Nat) (s s' : St), rParams P env i ds s = (.ok env', s') →
        env.vars <+: env'.vars := by
      intro ds
      induction ds with
      | nil =>
        intro env env' i s s' h
        unfold rParams at h; rw [pure_eq, pure_apply] at h; cases h; exact List.prefix_refl _
      | cons d ds ih =>
        intro env env' i s s' h
        obtain ⟨w, s1, _, h2⟩ := rParams_cons h
        exact (List.prefix_append ..).trans (ih _ _ _ _ _ h2)
    obtain ⟨l, hl⟩ := key _ _ _ _ _ _ h2
    rw [← hl]
    simp [Env.add]
  | d0 :: ds1, d, ds2, env, env', i, s, s', h => by
    obtain ⟨w0, s0, h1, h2⟩ := rParams_cons h
    obtain ⟨envj, s1, w, s2, k1, k2, k3, k4, k5, k6, k7⟩ := decl_prop ds1 h2
    have e1 : i + 1 + ds1.length = i + (d0 :: ds1).length := by simp; omega
    have e2 : (env.add s0.cells.length).vars.length + ds1.length = env.vars.length + (d0 :: ds1).length := by simp [Env.add]; omega
    rw [e1] at k2 k7
    rw [e2] at k3 k5
    exact ⟨envj, s1, w, s2, by rw [rParams_step h1]; exact k1, k2, k3, (List.prefix_append ..).trans k4, k5, k6, k7⟩

/-- `null` is not `undefined`: the fallback of a prop with the value `null` is not used
    (props.server.fallback, props.fallback.undefined). -/
theorem Bound.null {P : PObj} {env : Env} {i : Nat} {d : Param} {s s' : St} {w : Val} (h : Bound P env i d s w s')
    (hs : slotOf P d.name = some (.val .null)) : w = .null ∧ s'.trace = s.trace ++ [.get env.path d.name] := by
  have hg : ∀ s, pget P d.name s = (.ok .null, s) := by intro s; unfold pget; rw [hs]; exact pure_apply _ _
  rcases h with ⟨h, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [hg] at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- A prop whose definition is a value: `w` is that value if it is not `undefined`, and then nothing is
    evaluated; if it is `undefined` or there is no definition, `w` is the value of the fallback expression
    (props.server.fallback). -/
theorem Bound.value {P : PObj} {env : Env} {i : Nat} {d : Param} {s s' : St} {w : Val} (h : Bound P env i d s w s') :
    (∀ v, slotOf P d.name = some (.val v) → v ≠ .undef → w = v ∧ s'.cells = s.cells ∧ s'.heap = s.heap) ∧
    (slotOf P d.name = none ∨ slotOf P d.name = some (.val .undef) →
      match d.fallback with
      | some e => ev env e { s with trace := s.trace ++ [.get env.path d.name] ++ [.fb env.path i] } = (.ok w, s')
      | none => w = .undef ∧ s'.cells = s.cells ∧ s'.heap = s.heap) := by
  constructor
  · intro v hs hv
    have hg : ∀ s, pget P d.name s = (.ok v, s) := by intro s; unfold pget; rw [hs]; exact pure_apply _ _
    rcases h with ⟨h, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> rw [hg] at h <;> cases h
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hv
    · exact absurd rfl hv
  · intro hs
    have hg : ∀ s, pget P d.name s = (.ok .undef, s) := by
      intro s; unfold pget; rcases hs with hs | hs <;> rw [hs] <;> exact pure_apply _ _
    rcases h with ⟨h, hv, rfl⟩ | ⟨h, he, hw⟩ | ⟨h, he, rfl⟩ <;> rw [hg] at h <;> cases h
    · exact absurd rfl hv
    · rw [he]; exact hw
    · rw [he]; exact ⟨rfl, rfl, rfl⟩

/-! ## The order of evaluation -/

/-- The reads of the props object and the evaluations of the fallbacks. -/
def Ev.isDecl : Ev → Bool
  | .get _ _ => true
  | .fb _ _ => true
  | _ => false

/-- An expression adds events at the end of the trace, and none of them is a read of a props object or a
    fallback of a declaration. -/
def NoDecl {α : Type} (m : M α) : Prop := ∀ s, ∃ Δ, (m s).2.trace = s.trace ++ Δ ∧ ∀ e ∈ Δ, e.isDecl = false

theorem NoDecl.pure {α : Type} (a : α) : NoDecl (M.pure a) := fun s => ⟨[], by rw [pure_apply]; simp, by simp⟩

theorem NoDecl.bind {α β : Type} {m : M α} {f : α → M β} (h1 : NoDecl m) (h2 : ∀ a, NoDecl (f a)) : NoDecl (M.bind m f) := by
  intro s
  obtain ⟨Δ, e1, k1⟩ := h1 s
  rw [bind_apply]
  rcases hm : m s with ⟨e | a, s1⟩ <;> rw [hm] at e1
  · exact ⟨Δ, e1, k1⟩
  · obtain ⟨Δ', e2, k2⟩ := h2 a s1
    refine ⟨Δ ++ Δ', by rw [← List.append_assoc, ← e1]; exact e2, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact k1 e he
    · exact k2 e he

theorem NoDecl.quiet {α : Type} {m : M α} (h : ∀ s, (m s).2.trace = s.trace) : NoDecl m := fun s => ⟨[], by simp [h s], by simp⟩

theorem NoDecl.emit {e : Ev} (h : e.isDecl = false) : NoDecl (emit e) := fun _ => ⟨[e], rfl, by simpa using h⟩

theorem NoDecl.alloc (v : Val) : NoDecl (alloc v) := fun _ => ⟨[.alloc v], rfl, by simp [Ev.isDecl]⟩

theorem NoDecl.write (p : IPath) (a : Option Nat) (v : Val) : NoDecl (writeCell p a v) := fun s => by
  cases a with
  | none => exact ⟨[], by simp [writeCell], by simp⟩
  | some a => exact ⟨[.write p a v], rfl, by simp [Ev.isDecl]⟩

theorem NoDecl.fields (v : Val) : NoDecl (fields v) := .quiet fun s => by unfold Pkg06Props10.fields; cases v <;> rfl

theorem NoDecl.putProp (v : Val) (k : String) (w : Val) : NoDecl (putProp v k w) := .quiet fun s => by
  unfold Pkg06Props10.putProp; cases v <;> rfl

theorem NoDecl.getProp (v : Val) (k : String) : NoDecl (getProp v k) := by
  unfold Pkg06Props10.getProp
  cases v
  case undef => exact .quiet fun _ => rfl
  case null => exact .quiet fun _ => rfl
  all_goals exact .bind (.fields _) fun _ => .pure _

theorem NoDecl.allocs : ∀ (vs : List Val) (env : Env), NoDecl (allocs env vs)
  | [], _ => .pure _
  | v :: vs, env => by unfold Pkg06Props10.allocs; exact .bind (.alloc v) fun _ => NoDecl.allocs vs _

mutual
theorem ev_noDecl : ∀ (e : Expr) (env : Env), NoDecl (ev env e)
  | .lit v, _ => by unfold ev; exact .pure _
  | .var i, _ => by unfold ev; exact .quiet fun _ => by unfold readCell; split <;> rfl
  | .set i e, env => by unfold ev; exact .bind (ev_noDecl e env) fun _ => .bind (.write _ _ _) fun _ => .pure _
  | .get e k, env => by unfold ev; exact .bind (ev_noDecl e env) fun _ => .getProp _ _
  | .put e k w, env => by
    unfold ev; exact .bind (ev_noDecl e env) fun _ => .bind (ev_noDecl w env) fun _ => .bind (.putProp _ _ _) fun _ => .pure _
  | .new, _ => by unfold ev; exact .quiet fun _ => rfl
  | .ext e k w, env => by
    unfold ev; exact .bind (ev_noDecl e env) fun _ => .bind (.fields _) fun _ => .bind (ev_noDecl w env) fun _ => .quiet fun _ => rfl
  | .keys e, env => by unfold ev; exact .bind (ev_noDecl e env) fun _ => .bind (.fields _) fun _ => .pure _
  | .typeof e, env => by unfold ev; exact .bind (ev_noDecl e env) fun _ => .pure _
  | .same a b, env => by unfold ev; exact .bind (ev_noDecl a env) fun _ => .bind (ev_noDecl b env) fun _ => .pure _
  | .log l e, env => by unfold ev; exact .bind (ev_noDecl e env) fun _ => .bind (.emit rfl) fun _ => .pure _
  | .seq a b, env => by unfold ev; exact .bind (ev_noDecl a env) fun _ => ev_noDecl b env
  | .cat a b, env => by unfold ev; exact .bind (ev_noDecl a env) fun _ => .bind (ev_noDecl b env) fun _ => .pure _
  | .fail l, _ => by unfold ev; exact .quiet fun _ => rfl
  | .inspect es, env => by
    unfold ev
    split
    · exact .bind (.emit rfl) fun _ => .bind (evs_noDecl es env) fun _ => .bind (.emit rfl) fun _ => .pure _
    · exact .pure _
  | .inspectW es pre body, env => by
    unfold ev
    split
    · exact .bind (.emit rfl) fun _ => .bind (ev_noDecl pre env) fun _ => .bind (.emit rfl) fun _ =>
        .bind (evs_noDecl es env) fun _ => .bind (.emit rfl) fun _ => .bind (.allocs _ _) fun _ =>
        .bind (ev_noDecl body _) fun _ => .pure _
    · exact .pure _
theorem evs_noDecl : ∀ (es : Exprs) (env : Env), NoDecl (evs env es)
  | .nil, _ => by unfold evs; exact .pure _
  | .cons e es, env => by unfold evs; exact .bind (ev_noDecl e env) fun _ => .bind (evs_noDecl es env) fun _ => .pure _
end

theorem pget_noDecl (P : PObj) (k : String) : NoDecl (pget P k) := by
  unfold pget
  split
  · exact .pure _
  · rename_i env b _
    cases b <;> unfold getB <;> exact ev_noDecl _ _
  · exact .pure _

/-- The reads and fallbacks that an evaluation of the pattern must do: one read for each prop, in source
    order, and right after the reads of the props for which `used` holds, their fallback. -/
def declEvents (p : IPath) (used : Nat → Bool) : Nat → List Param → List Ev
  | _, [] => []
  | i, d :: ds => .get p d.name :: ((if used i then [.fb p i] else []) ++ declEvents p used (i + 1) ds)

theorem declEvents_cons (p : IPath) (used : Nat → Bool) (i : Nat) (d : Param) (ds : List Param) : declEvents p used i (d :: ds) =
    .get p d.name :: ((if used i then [.fb p i] else []) ++ declEvents p used (i + 1) ds) := rfl

theorem filter_noDecl {Δ : List Ev} (h : ∀ e ∈ Δ, e.isDecl = false) : Δ.filter Ev.isDecl = [] :=
  List.filter_eq_nil_iff.mpr fun e he => by simp [h e he]

theorem declEvents_congr (p : IPath) {f g : Nat → Bool} : ∀ (ds : List Param) (i : Nat), (∀ j, i ≤ j → f j = g j) →
    declEvents p f i ds = declEvents p g i ds
  | [], _, _ => rfl
  | d :: ds, i, h => by
    unfold declEvents
    rw [h i (Nat.le_refl _), declEvents_congr p ds (i + 1) fun j hj => h j (by omega)]

/-- **props.server.fallback, the order**: during the evaluation of a pattern the props object is read exactly
    once for each prop, in source order, whatever the getters and fallbacks do; each fallback expression is
    evaluated at most once, right after the read of its prop and before the next read; and the fallback of
    the prop at the position `j` is evaluated only if the prop has one. -/
theorem decl_order {P : PObj} : ∀ (ds : List Param) {env env' : Env} {i : Nat} {s s' : St},
    rParams P env i ds s = (.ok env', s') →
    ∃ used Δ, s'.trace = s.trace ++ Δ ∧ Δ.filter Ev.isDecl = declEvents env.path used i ds ∧
      ∀ j d, ds[j]? = some d → used (i + j) = true → d.fallback.isSome = true
  | [], env, env', i, s, s', h => by
    unfold rParams at h; rw [pure_eq, pure_apply] at h; cases h
    exact ⟨fun _ => false, [], by simp, rfl, by simp⟩
  | d :: ds, env, env', i, s, s', h => by
    obtain ⟨w, s1, hb, h2⟩ := rParams_cons h
    obtain ⟨used, Δ, e1, e2, e3⟩ := decl_order ds h2
    rw [show (env.add s1.cells.length).path = env.path from rfl] at e2
    have key : ∃ b Δ1, s1.trace = s.trace ++ Δ1 ∧ Δ1.filter Ev.isDecl = .get env.path d.name :: (if b then [.fb env.path i] else []) ∧
        (b = true → d.fallback.isSome = true) := by
      have hr := fun s => pget_noDecl P d.name s
      rcases hb with ⟨hg, _, _⟩ | ⟨hg, he, hw⟩ | ⟨hg, _, _⟩
      · obtain ⟨Δ1, k1, k2⟩ := hr { s with trace := s.trace ++ [.get env.path d.name] }
        rw [hg] at k1
        exact ⟨false, .get env.path d.name :: Δ1, by simpa using k1, by rw [List.filter_cons_of_pos rfl, filter_noDecl k2]; rfl, by simp⟩
      · rename_i e sx
        obtain ⟨Δ1, k1, k2⟩ := hr { s with trace := s.trace ++ [.get env.path d.name] }
        rw [hg] at k1
        obtain ⟨Δ2, k3, k4⟩ := ev_noDecl e env { sx with trace := sx.trace ++ [.fb env.path i] }
        rw [hw] at k3
        refine ⟨true, .get env.path d.name :: Δ1 ++ .fb env.path i :: Δ2, ?_, ?_, by simp [he]⟩
        · have k1 : sx.trace = s.trace ++ [.get env.path d.name] ++ Δ1 := k1
          rw [k3]; simp [k1]
        · rw [List.cons_append, List.filter_cons_of_pos rfl, List.filter_append, filter_noDecl k2, List.nil_append,
            List.filter_cons_of_pos rfl, filter_noDecl k4]; rfl
      · obtain ⟨Δ1, k1, k2⟩ := hr { s with trace := s.trace ++ [.get env.path d.name] }
        rw [hg] at k1
        exact ⟨false, .get env.path d.name :: Δ1, by simpa using k1, by rw [List.filter_cons_of_pos rfl, filter_noDecl k2]; rfl, by simp⟩
    obtain ⟨b, Δ1, k1, k2, k3⟩ := key
    refine ⟨fun j => if j = i then b else used j, Δ1 ++ .alloc w :: Δ, ?_, ?_, ?_⟩
    · rw [e1]; simp [St.push, k1]
    · rw [List.filter_append, k2, List.filter_cons_of_neg (by simp [Ev.isDecl]), e2, declEvents_cons]
      simp only [ite_true, List.cons_append]
      rw [declEvents_congr env.path (f := fun j => if j = i then b else used j) (g := used) ds (i + 1) fun j hj => by
        have : j ≠ i := by omega
        simp [this]]
    · intro j d' hd hu
      cases j with
      | zero => simp at hd hu; subst hd; exact k3 hu
      | succ j =>
        have : i + (j + 1) ≠ i := by omega
        simp only [this, ite_false] at hu
        exact e3 j d' (by simpa using hd) (by rw [← hu]; congr 1; omega)

/-- **A declaration that throws** (props.server.fallback: each fallback is evaluated at its point): if the
    evaluation of a pattern ends with an exception, it is that of the read or of the fallback of one prop
    `d`; the props before `d` were evaluated, and nothing of the props after it, whose places do not matter. -/
theorem decl_throws {P : PObj} : ∀ (ds : List Param) {env : Env} {i : Nat} {s s' : St} {x : Err},
    rParams P env i ds s = (.error x, s') →
    ∃ ds1 d ds2 envj s1, ds = ds1 ++ d :: ds2 ∧ rParams P env i ds1 s = (.ok envj, s1) ∧
      ∀ ds3, rParams P env i (ds1 ++ d :: ds3) s = (.error x, s')
  | [], env, i, s, s', x, h => by unfold rParams at h; rw [pure_eq, pure_apply] at h; cases h
  | d :: ds, env, i, s, s', x, h => by
    unfold rParams at h
    simp only [bind_eq] at h
    rw [emit_bind] at h
    rcases hg : pget P d.name { s with trace := s.trace ++ [.get env.path d.name] } with ⟨e | v, s1⟩
    · rw [bind_error hg] at h
      refine ⟨[], d, ds, env, s, rfl, rParams_nil _ _ _ _, fun ds3 => ?_⟩
      unfold rParams
      simp only [List.nil_append, bind_eq]
      rw [emit_bind, bind_error hg]; exact h
    · rw [bind_ok hg] at h
      rcases hf : orFallback env i v d.fallback s1 with ⟨e | w, s2⟩
      · rw [bind_error hf] at h
        refine ⟨[], d, ds, env, s, rfl, rParams_nil _ _ _ _, fun ds3 => ?_⟩
        unfold rParams
        simp only [List.nil_append, bind_eq]
        rw [emit_bind, bind_ok hg, bind_error hf]; exact h
      · rw [bind_ok hf, alloc_bind] at h
        obtain ⟨ds1, d', ds2, envj, s3, rfl, k1, k2⟩ := decl_throws ds h
        have step : ∀ r, rParams P env i (d :: r) s = rParams P (env.add s2.cells.length) (i + 1) r (s2.push w) := by
          intro r
          conv => lhs; unfold rParams
          simp only [bind_eq]
          rw [emit_bind, bind_ok hg, bind_ok hf, alloc_bind]
        exact ⟨d :: ds1, d', ds2, envj, s3, rfl, by rw [step]; exact k1, fun ds3 => by rw [List.cons_append, step]; exact k2 ds3⟩

/-! ## The rest binding and the identifier-form binding -/

theorem firsts_aux : ∀ (l acc : List String), acc.Nodup →
    let r := l.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) acc
    r.Nodup ∧ ∀ k, k ∈ r ↔ k ∈ acc ∨ k ∈ l
  | [], acc, h => ⟨h, by simp⟩
  | x :: l, acc, h => by
    simp only [List.foldl_cons]
    by_cases hx : acc.contains x = true
    · rw [ite_eq_left hx]
      obtain ⟨h1, h2⟩ := firsts_aux l acc h
      have hx' : x ∈ acc := by simpa using hx
      refine ⟨h1, fun k => ?_⟩
      rw [h2 k, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hx'
        · exact .inr h
    · rw [ite_eq_right hx]
      have hx' : x ∉ acc := by simpa using hx
      obtain ⟨h1, h2⟩ := firsts_aux l (acc ++ [x]) (by
        rw [List.nodup_append]
        exact ⟨h, by simp, by intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hx' ha⟩)
      refine ⟨h1, fun k => ?_⟩
      rw [h2 k]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- The keys that a rest property receives: each key of the props object once, without the `hidden` ones. -/
theorem mem_restKeys (P : PObj) (hidden : List String) :
    (restKeys P hidden).Nodup ∧ ∀ k, k ∈ restKeys P hidden ↔ k ∈ P.map (·.1) ∧ k ∉ hidden := by
  obtain ⟨h1, h2⟩ := firsts_aux (P.map (·.1)) [] List.nodup_nil
  refine ⟨h1.filter _, fun k => ?_⟩
  unfold restKeys pkeys firsts
  rw [List.mem_filter, h2 k]
  simp

/-- The properties of the new object: the keys `ks`, in order, each with the value that the props object has
    for it when it is read, one read after another. -/
inductive Copied (p : IPath) (P : PObj) : List String → St → Obj → St → Prop
  | nil (s : St) : Copied p P [] s [] s
  | cons {k : String} {ks : List String} {s s1 s2 : St} {v : Val} {o : Obj}
      (get : pget P k { s with trace := s.trace ++ [.get p k] } = (.ok v, s1)) (rest : Copied p P ks s1 o s2) :
      Copied p P (k :: ks) s ((k, v) :: o) s2

theorem Copied.keys {p : IPath} {P : PObj} {ks : List String} {s s' : St} {o : Obj} (h : Copied p P ks s o s') : o.map (·.1) = ks := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- If every definition of the props object is a value, the copy has the values of the props object. -/
theorem Copied.values {p : IPath} {P : PObj} {ks : List String} {s s' : St} {o : Obj} (h : Copied p P ks s o s') {k : String} {v : Val}
    (hk : k ∈ ks) (hv : slotOf P k = some (.val v)) (hn : ks.Nodup) : o.lookup k = some v := by
  induction h with
  | nil => cases hk
  | @cons k0 ks s s1 s2 v0 o get rest ih =>
    by_cases e : k = k0
    · subst e
      have : pget P k { s with trace := s.trace ++ [.get p k] } = (.ok v, { s with trace := s.trace ++ [.get p k] }) := by
        unfold pget; rw [hv]; exact pure_apply _ _
      rw [this] at get
      cases get
      simp [List.lookup]
    · have hk' : k ∈ ks := by simpa [e] using hk
      have : (k == k0) = false := by simpa using e
      simp only [List.lookup, this]
      exact ih hk' (List.nodup_cons.mp hn).2

theorem rGets_ok {p : IPath} {P : PObj} : ∀ (ks : List String) {s s' : St} {o : Obj}, rGets p P ks s = (.ok o, s') → Copied p P ks s o s'
  | [], s, s', o, h => by unfold rGets at h; rw [pure_eq, pure_apply] at h; cases h; exact .nil _
  | k :: ks, s, s', o, h => by
    unfold rGets at h
    simp only [bind_eq, pure_eq] at h
    rw [emit_bind] at h
    obtain ⟨v, s1, h1, h⟩ := bind_ok_inv h
    obtain ⟨r, s2, h2, h⟩ := bind_ok_inv h
    rw [pure_apply] at h
    cases h
    exact .cons h1 (rGets_ok ks h2)

/-- What a rest property does. -/
theorem rRest_ok {env env' : Env} {P : PObj} {hidden : List String} {s s' : St} (h : rRest env P hidden s = (.ok env', s')) :
    ∃ o s1, Copied env.path P (restKeys P hidden) s o s1 ∧ env' = env.add s1.cells.length ∧
      s' = ({ s1 with heap := s1.heap ++ [o] } : St).push (.ref s1.heap.length) := by
  unfold rRest at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨o, s1, h1, h⟩ := bind_ok_inv h
  rw [newObj_bind, alloc_bind, pure_apply] at h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h
  exact ⟨o, s1, rGets_ok _ h1, h.1.symm, h.2.symm⟩

/-- **props.server.fallback**: the declaration of a pattern evaluates its props with `rParams`, in the scope of the
    instance, before the rest property and the script; so `decl_prop`, `decl_order` and `decl_throws` hold for every
    instance (`Phases.props`), and the variables of the props are those that its script and template see. -/
theorem decl_pattern {C : Cfg} {P : PObj} {env env' : Env} {ps : List Param} {rest : Bool} {locals : List Nat} {s s' : St}
    (h : rDecl C P env (.pattern ps rest) s = (.ok (env', locals), s')) :
    ∃ env1 s1, rParams P env 0 ps s = (.ok env1, s1) ∧ env1.vars <+: env'.vars ∧ (rest = false → env' = env1 ∧ s' = s1) := by
  unfold rDecl at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨env1, s1, h1, h⟩ := bind_ok_inv h
  refine ⟨env1, s1, h1, ?_⟩
  cases rest
  · simp only [Bool.false_eq_true, ite_false, pure_apply] at h
    cases h; exact ⟨List.prefix_refl _, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [ite_true] at h
    obtain ⟨env2, s2, h2, h⟩ := bind_ok_inv h
    rw [pure_apply] at h; cases h
    obtain ⟨o, s3, _, rfl, _⟩ := rRest_ok h2
    exact ⟨List.prefix_append .., by intro h; cases h⟩

/-- **props.server.fallback, the rest binding**: a rest property is evaluated after the props of the pattern
    (`h1`). Its variable, the one after theirs, holds a reference to a new object: its address is not that of
    an object that existed. The object has, once each, exactly the keys of the props object that are neither
    the name of a prop of the pattern nor reserved, with the values that the props object gives. -/
theorem decl_rest {C : Cfg} {P : PObj} {env env' : Env} {ps : List Param} {locals : List Nat} {s s' : St}
    (h : rDecl C P env (.pattern ps true) s = (.ok (env', locals), s')) :
    ∃ env1 s1 o s2, rParams P env 0 ps s = (.ok env1, s1) ∧ Copied env.path P (restKeys P (ps.map Param.name ++ C.reserved)) s1 o s2 ∧
      env' = env1.add s2.cells.length ∧ s'.cells[s2.cells.length]? = some (.ref s2.heap.length) ∧
      s'.heap = s2.heap ++ [o] ∧ (o.map (·.1)).Nodup ∧
      ∀ k, k ∈ o.map (·.1) ↔ k ∈ P.map (·.1) ∧ k ∉ ps.map Param.name ∧ k ∉ C.reserved := by
  unfold rDecl at h
  simp only [bind_eq, pure_eq, ite_true] at h
  obtain ⟨env1, s1, h1, h⟩ := bind_ok_inv h
  obtain ⟨env2, s2, h2, h⟩ := bind_ok_inv h
  rw [pure_apply] at h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  obtain ⟨o, s3, k1, rfl, rfl⟩ := rRest_ok h2
  have hp : env1.path = env.path := by
    have : ∀ (ds : List Param) (env env' : Env) (i : Nat) (s s' : St), rParams P env i ds s = (.ok env', s') → env'.path = env.path := by
      intro ds
      induction ds with
      | nil => intro env env' i s s' h; unfold rParams at h; rw [pure_eq, pure_apply] at h; cases h; rfl
      | cons d ds ih => intro env env' i s s' h; obtain ⟨w, s1, _, h2⟩ := rParams_cons h; have := ih _ _ _ _ _ h2; exact this
    exact this _ _ _ _ _ _ h1
  rw [hp] at k1
  refine ⟨env1, s1, o, s3, h1, k1, rfl, by simp [St.push], rfl, ?_, fun k => ?_⟩
  · rw [k1.keys]; exact (mem_restKeys _ _).1
  · rw [k1.keys, (mem_restKeys _ _).2, List.mem_append, not_or]

/-- **props.server.fallback, the identifier form**: `let props = $props()` binds a reference to a new object
    with, once each, exactly the keys of the props object that are not reserved, and its values. -/
theorem decl_ident {C : Cfg} {P : PObj} {env env' : Env} {locals : List Nat} {s s' : St}
    (h : rDecl C P env .ident s = (.ok (env', locals), s')) :
    ∃ o s1, Copied env.path P (restKeys P C.reserved) s o s1 ∧ env' = env.add s1.cells.length ∧
      s'.cells[s1.cells.length]? = some (.ref s1.heap.length) ∧ s'.heap = s1.heap ++ [o] ∧ (o.map (·.1)).Nodup ∧
      ∀ k, k ∈ o.map (·.1) ↔ k ∈ P.map (·.1) ∧ k ∉ C.reserved := by
  unfold rDecl at h
  simp only [bind_eq, pure_eq] at h
  obtain ⟨env1, s1, h1, h⟩ := bind_ok_inv h
  rw [pure_apply] at h
  simp only [Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  obtain ⟨o, s3, k1, rfl, rfl⟩ := rRest_ok h1
  refine ⟨o, s3, k1, rfl, by simp [St.push], rfl, ?_, fun k => ?_⟩
  · rw [k1.keys]; exact (mem_restKeys _ _).1
  · rw [k1.keys, (mem_restKeys _ _).2]

theorem lookup_map_put (k j : String) (v : Val) : ∀ (o : Obj),
    (o.map (fun p => if p.1 == k then (k, v) else p)).lookup j = if j = k then (if o.any (·.1 == k) then some v else none) else o.lookup j
  | [] => by simp
  | (x, w) :: o => by
    have ih := lookup_map_put k j v o
    simp only [List.map_cons, List.any_cons]
    by_cases hx : x = k
    · subst hx
      simp only [beq_self_eq_true, ite_true, Bool.true_or]
      by_cases hj : j = x
      · subst hj; simp [List.lookup]
      · have : (j == x) = false := by simpa using hj
        simp only [List.lookup, this, ih, hj, ite_false]
    · have hx' : (x == k) = false := by simpa using hx
      simp only [hx', Bool.false_eq_true, ite_false, Bool.false_or]
      by_cases hj : j = x
      · subst hj; simp [List.lookup, hx]
      · have : (j == x) = false := by simpa using hj
        simp only [List.lookup, this, ih]

/-- A property of an ordinary object after an assignment (ECMA-262, OrdinarySet). -/
theorem put_lookup (o : Obj) (k j : String) (v : Val) : (o.put k v).lookup j = if j = k then some v else o.lookup j := by
  unfold Obj.put
  split
  · rename_i h; rw [lookup_map_put, h]; simp
  · rename_i h
    rw [List.lookup_append]
    by_cases hj : j = k
    · subst hj
      have : o.lookup j = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        simp only [List.any_eq_true, not_exists, not_and] at h
        have h3 : p.1 ≠ j := by simpa using h p hp
        exact bne_iff_ne.mpr (Ne.symm h3)
      simp [this, List.lookup]
    · have : (j == k) = false := by simpa using hj
      simp [hj, List.lookup, this]

/-- **The binding is an ordinary object (props.server.fallback)**: an assignment to any property of the object
    at an address `a` (a rest or identifier-form binding, `decl_rest`, `decl_ident`) succeeds, also for a key
    that the props object has; the property then has the assigned value and the others keep theirs. No other
    object changes, nor a variable, so neither the parent nor the props object sees the assignment. -/
theorem rest_ordinary {a : Nat} {s : St} {o : Obj} (ho : s.heap[a]? = some o) (k : String) (v : Val) :
    ∃ s', putProp (.ref a) k v s = (.ok (), s') ∧ s'.cells = s.cells ∧ (∀ b, b ≠ a → s'.heap[b]? = s.heap[b]?) ∧
      ∀ j, getProp (.ref a) j s' = (.ok (if j = k then v else (o.lookup j).getD .undef), s') := by
  refine ⟨_, rfl, rfl, fun b hb => List.getElem?_set_ne (Ne.symm hb), fun j => ?_⟩
  obtain ⟨hl, ho⟩ := List.getElem?_eq_some_iff.mp ho
  unfold getProp
  simp only [bind_eq, pure_eq]
  rw [bind_ok (a := o.put k v) (s' := { s with heap := s.heap.set a (((s.heap[a]?).getD []).put k v) })
    (by simp [fields, ho, hl]), pure_apply, put_lookup]
  split <;> rfl

/-! ## Names that are not initialized yet -/

/-- **A fallback cannot use a later binding (props.server.fallback: a destructuring)**: the prop `d` after the
    props `ds1` is `undefined` in the props object, and its fallback expression is a name `j` that is not one of
    the bindings before `d`: the prop itself, a later prop, the rest binding or a variable of the script. The
    evaluation ends there with a ReferenceError, whatever follows; the value of the props object for the
    later prop is not used. -/
theorem decl_later {P : PObj} : ∀ (ds1 : List Param) {d : Param} (ds2 : List Param) {env envj : Env} {i j : Nat} {s s1 s2 : St},
    rParams P env i ds1 s = (.ok envj, s1) →
    pget P d.name { s1 with trace := s1.trace ++ [.get env.path d.name] } = (.ok .undef, s2) →
    d.fallback = some (.var j) → env.vars.length + ds1.length ≤ j →
    rParams P env i (ds1 ++ d :: ds2) s = (.error .refErr, { s2 with trace := s2.trace ++ [.fb env.path (i + ds1.length)] })
  | [], d, ds2, env, envj, i, j, s, s1, s2, h, hg, hf, hj => by
    rw [rParams_nil] at h; cases h
    have hn : env.vars[j]? = none := List.getElem?_eq_none (by simpa using hj)
    rw [List.nil_append]
    unfold rParams
    simp only [bind_eq]
    rw [emit_bind, bind_ok hg]
    refine bind_error ?_
    unfold orFallback
    rw [ite_eq_left rfl, hf]
    simp only [bind_eq]
    rw [emit_bind]
    unfold ev
    rw [hn]; rfl
  | d0 :: ds1, d, ds2, env, envj, i, j, s, s1, s2, h, hg, hf, hj => by
    obtain ⟨w0, s0, h1, h2⟩ := rParams_cons h
    rw [List.cons_append, rParams_step h1]
    have := decl_later ds1 (d := d) ds2 h2 hg hf (by simp [Env.add] at hj ⊢; omega)
    rw [this]
    simp [Env.add]; omega

/-- If the evaluation of a pattern throws (`decl_throws`, `decl_later`), the whole declaration does, with the
    same exception and in the same state: there is no rest object. -/
theorem decl_error {C : Cfg} {P : PObj} {env : Env} {ps : List Param} (rest : Bool) {s s' : St} {x : Err}
    (h : rParams P env 0 ps s = (.error x, s')) : rDecl C P env (.pattern ps rest) s = (.error x, s') := by
  unfold rDecl
  simp only [bind_eq]
  exact bind_error h

end SvelteSSR.Pkg06Props10
